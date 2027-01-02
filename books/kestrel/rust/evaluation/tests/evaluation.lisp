; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../evaluation")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the relation of evaluation on derivations written by hand:
; the relation accepts those of an evaluation,
; and rejects those with another outcome, another state, or other parts.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tail of the body of the function f of a crate, and its environment.

(defun expr-of-string (string edition checks)
  (b* ((parsed (rust$::parse-utf-8-string
                (str::cat "fn f() -> u8 { " string " } fn main() {}")
                edition
                (version-1.87.0)
                "test"))
       ((unless (rust$::parsed-unitp parsed)) (mv nil nil))
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) (mv nil nil))
       (item (car (rust$::crate->items crate)))
       (block (rust$::block-expression-option-some->val
               (rust$::function->body item)))
       ((mv okp env) (crate-eval-env crate (version-1.87.0) edition checks))
       ((unless okp) (mv nil nil)))
    (mv (block-tail block) env)))

; The state before the expression has a scope, for its temporaries.

(defconst *st0*
  (mv-let (scope st)
      (eval-state-enter-scope (eval-state-initial))
    (declare (ignore scope))
    st))

(defun derives-in-p (string edition checks deriv)
  (b* (((mv expr env) (expr-of-string string edition checks)))
    (if expr
        (expression-evaluation-p expr nil env *st0* deriv)
      (er hard? 'derives-in-p "No expression: ~x0." string))))

(defun derives-p (string deriv)
  (and (derives-in-p string (edition-2021) t deriv)
       (derives-in-p string (edition-2024) t deriv)))

; Values, outcomes, and derivations.

(defun u8 (n) (make-val-int :type (integer-type-u8) :value n))
(defun usize (n) (make-val-int :type (integer-type-usize) :value n))

(defun value (val) (expression-outcome-value val))
(defun stop (stop) (expression-outcome-stop stop))

(defun derivation (outcome st rule)
  (make-expression-derivation :outcome outcome :state-after st :rule rule))

(defun literal (val st)
  (derivation (value val) st (expression-rule-literal)))

(defun place-of (allocation steps)
  (place-outcome-place (make-deferred-place :start (pointer allocation nil)
                                            :steps steps)))

(defun place-derivation-of (outcome st rule)
  (make-place-derivation :outcome outcome :state-after st :rule rule))

(defun tail-block (tail st)
  (make-block-derivation :outcome (expression-derivation->outcome tail)
                         :state-after st
                         :statements nil
                         :tail tail))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals and operators.

(defun sum (outcome left right)
  (derivation outcome
              *st0*
              (make-expression-rule-arithmetic-or-logical :left left
                                                          :right right)))

(defconst *one* (literal (u8 1) *st0*))
(defconst *two* (literal (u8 2) *st0*))

(assert! (derives-p "1u8" *one*))
(assert! (not (derives-p "1u8" *two*)))
(assert! (not (derives-p "1u8" (literal (u8 1) (eval-state-initial)))))
(assert! (not (derives-p "1u8" (literal (usize 1) *st0*))))

(assert! (derives-p "1u8 + 2u8" (sum (value (u8 3)) *one* *two*)))
(assert! (not (derives-p "1u8 + 2u8" (sum (value (u8 4)) *one* *two*))))
(assert! (not (derives-p "1u8 + 2u8" (sum (value (u8 3)) *two* *one*))))
(assert! (not (derives-p "1u8 + 2u8" (sum (value (u8 3)) *one* nil))))

; An overflow panics or wraps, by the parameter.

(defconst *overflow*
  (stop (stop-panic (panic-reason-overflow (overflow-operation-add)))))

(defun overflow-derivation (outcome)
  (sum outcome (literal (u8 200) *st0*) (literal (u8 100) *st0*)))

(assert! (derives-in-p "200u8 + 100u8"
                       (edition-2021)
                       t
                       (overflow-derivation *overflow*)))
(assert! (derives-in-p "200u8 + 100u8"
                       (edition-2021)
                       nil
                       (overflow-derivation (value (u8 44)))))
(assert! (not (derives-in-p "200u8 + 100u8"
                            (edition-2021)
                            nil
                            (overflow-derivation *overflow*))))

; A stuck evaluation has no derivation.

(assert! (not (derives-p
               "1u8 + true"
               (b* (((mv stop? &)
                     (eval-arithmetic-or-logical
                      (rust$::arithmetic-or-logical-operator-add)
                      (u8 1)
                      (val-bool t)
                      t)))
                 (sum (stop stop?) *one* (literal (val-bool t) *st0*))))))

; An operand that stops: the next one is not evaluated.

(defconst *return*
  (derivation (stop (stop-return (val-unit)))
              *st0*
              (expression-rule-return nil)))

(defconst *grouped-return*
  (derivation (stop (stop-return (val-unit)))
              *st0*
              (expression-rule-grouped *return*)))

(assert! (derives-p "(return) + 1u8"
                    (sum (stop (stop-return (val-unit)))
                         *grouped-return*
                         nil)))
(assert! (not (derives-p "(return) + 1u8"
                         (sum (stop (stop-return (val-unit)))
                              *grouped-return*
                              *one*))))

; Lazy operators. An operand is in a scope of its own,
; so its derivation starts from a state with one more scope.

(defconst *st1*
  (mv-let (scope st)
      (eval-state-enter-scope *st0*)
    (declare (ignore scope))
    st))

(defun lazy (outcome left right)
  (derivation outcome
              *st0*
              (make-expression-rule-lazy-boolean :left left :right right)))

(defconst *true* (literal (val-bool t) *st1*))
(defconst *false* (literal (val-bool nil) *st1*))

(assert! (derives-p "false && true" (lazy (value (val-bool nil)) *false* nil)))
(assert! (not (derives-p "false && true"
                         (lazy (value (val-bool nil)) *false* *true*))))
(assert! (derives-p "true && false"
                    (lazy (value (val-bool nil)) *true* *false*)))
(assert! (derives-p "true || false" (lazy (value (val-bool t)) *true* nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An index out of bounds. The array is in a temporary.

(defconst *array* (val-array (list (u8 7))))

(defconst *st-array*
  (mv-let (allocation st)
      (eval-state-allocate *array* 0 *st0*)
    (declare (ignore allocation))
    st))

(defun element (outcome place-outcome index)
  (derivation
   outcome
   *st-array*
   (expression-rule-read
    (place-derivation-of
     place-outcome
     *st-array*
     (make-place-rule-index
      :operand (place-derivation-of
                (place-of 0 nil)
                *st-array*
                (place-rule-temporary
                 (derivation (value *array*)
                             *st0*
                             (expression-rule-array
                              (list (literal (u8 7) *st0*))))))
      :index (literal (usize index) *st-array*))))))

(defconst *oob*
  (stop-panic (make-panic-reason-index-out-of-bounds :length 1 :index 5)))

(assert! (derives-p "[7u8][0usize]"
                    (element (value (u8 7))
                             (place-of 0
                                       (list (place-step-part
                                              (pointer-step-element 0))))
                             0)))
(assert! (derives-p "[7u8][5usize]"
                    (element (stop *oob*) (place-outcome-stop *oob*) 5)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A block with a let, in the edition 2021.
; The initializer is in a temporary of the statement, the allocation 0;
; the local is the allocation 1, and is freed at the end of the block.

(defconst *let-states*
  (b* (((mv block-scope st1) (eval-state-enter-scope *st0*))
       ((mv statement-scope st2) (eval-state-enter-scope st1))
       ((mv & st3) (eval-state-allocate (u8 1) statement-scope st2))
       ((mv local st4) (eval-state-allocate (u8 1) block-scope st3))
       (st5 (eval-state-exit-scope st4))
       (st6 (eval-state-exit-scope st5)))
    (list local st2 st3 st5 st6)))

(assert! (equal (first *let-states*) 1))

(defun let-derivation (locals-after)
  (b* (((list & st2 st3 st5 st6) *let-states*))
    (derivation
     (value (u8 1))
     st6
     (expression-rule-block
      (make-block-derivation
       :outcome (value (u8 1))
       :state-after st6
       :statements
       (list (make-statement-derivation
              :outcome (statement-outcome-locals locals-after)
              :state-after st5
              :rule (statement-rule-let
                     (place-derivation-of
                      (place-of 0 nil)
                      st3
                      (place-rule-temporary (literal (u8 1) st2))))))
       :tail
       (derivation (value (u8 1))
                   st5
                   (expression-rule-read
                    (place-derivation-of (place-of 1 nil)
                                         st5
                                         (place-rule-local)))))))))

(assert! (derives-in-p "{ let x = 1u8; x }"
                       (edition-2021)
                       t
                       (let-derivation
                        (omap::update "x" (pointer 1 nil) nil))))
(assert! (not (derives-in-p "{ let x = 1u8; x }"
                            (edition-2021)
                            t
                            (let-derivation
                             (omap::update "x" (pointer 0 nil) nil)))))

; Both allocations have been freed after the block.

(assert! (b* ((mem (eval-state->memory (fifth *let-states*))))
           (and (equal (memory->allocations mem) nil)
                (equal (memory->next mem) 2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An if, in the edition 2021. The state in the branch has the scope of the if,
; and that of the locals of the block.

(defconst *st2*
  (mv-let (scope st)
      (eval-state-enter-scope *st1*)
    (declare (ignore scope))
    st))

(defun if-derivation (n block else)
  (derivation (value (u8 n))
              *st0*
              (make-expression-rule-if
               :condition (make-condition-derivation
                           :outcome (condition-outcome-holds nil)
                           :state-after *st1*
                           :rule (condition-rule-expression
                                  (literal (val-bool t) *st2*)))
               :block block
               :else else)))

(defun branch-block (n)
  (tail-block (literal (u8 n) *st2*) *st1*))

(assert! (derives-in-p "if true { 1u8 } else { 2u8 }"
                       (edition-2021)
                       t
                       (if-derivation 1 (branch-block 1) nil)))
(assert! (not (derives-in-p
               "if true { 1u8 } else { 2u8 }"
               (edition-2021)
               t
               (if-derivation 2
                              nil
                              (derivation
                               (value (u8 2))
                               *st1*
                               (expression-rule-block (branch-block 2)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A loop, in the edition 2021: one iteration, which ends with a break.

(defun loop-derivation (iterations)
  (derivation (value (u8 3))
              *st0*
              (expression-rule-infinite-loop iterations)))

(defconst *break-iteration*
  (b* ((stop (stop (make-stop-break :label "" :value (u8 3)))))
    (tail-block (derivation stop
                            *st2*
                            (expression-rule-break (literal (u8 3) *st2*)))
                *st1*)))

(assert! (derives-in-p "loop { break 3u8 }"
                       (edition-2021)
                       t
                       (loop-derivation (list *break-iteration*))))
(assert! (not (derives-in-p "loop { break 3u8 }"
                            (edition-2021)
                            t
                            (loop-derivation nil))))
(assert! (not (derives-in-p "loop { break 3u8 }"
                            (edition-2021)
                            t
                            (loop-derivation (list *break-iteration*
                                                   *break-iteration*)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A match: the first candidate has a guard that gives false.
; The arm has a scope, and the guard has one in it.

(defconst *match-states*
  (b* (((mv & st1) (eval-state-allocate (u8 1) 0 *st0*))
       ((mv & st2) (eval-state-enter-scope st1))
       ((mv & st3) (eval-state-enter-scope st2)))
    (list st1 st2 st3)))

(defun match-derivation (n candidates)
  (b* (((list st1 & &) *match-states*))
    (derivation (value (u8 n))
                st1
                (make-expression-rule-match
                 :scrutinee (place-derivation-of
                             (place-of 0 nil)
                             st1
                             (place-rule-temporary *one*))
                 :candidates candidates))))

(defun candidate (guard? body?)
  (b* (((list & st2 st3) *match-states*))
    (make-match-candidate-derivation
     :guard (and guard? (literal (val-bool nil) st3))
     :body (and body? (literal (u8 body?) st2)))))

(defconst *match* "match 1u8 { 1u8 if false => 5u8, _ => 6u8 }")

(assert! (derives-p *match*
                    (match-derivation 6 (list (candidate t nil)
                                              (candidate nil 6)))))
(assert! (not (derives-p *match*
                         (match-derivation 6 (list (candidate nil 6))))))
(assert! (not (derives-p *match*
                         (match-derivation 5 (list (candidate t 5))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A crate.

(defconst *main*
  (b* ((parsed (rust$::parse-utf-8-string "fn main() {}"
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test")))
    (rust$::parsed-unit->crate parsed)))

(defun main-derivation (outcome)
  (make-function-derivation :outcome outcome
                            :state-after (eval-state-initial)
                            :body (make-block-derivation
                                   :outcome (value (val-unit))
                                   :state-after *st1*
                                   :statements nil
                                   :tail nil)))

(defun main-derivation-without-body (outcome)
  (make-function-derivation :outcome outcome
                            :state-after (eval-state-initial)
                            :body nil))

(assert! (crate-evaluation-p *main*
                             (version-1.87.0)
                             (edition-2021)
                             t
                             (main-derivation (value (val-unit)))))
(assert! (not (crate-evaluation-p *main*
                                  (version-1.87.0)
                                  (edition-2021)
                                  t
                                  (main-derivation (value (u8 0))))))
(assert! (not (crate-evaluation-p *main*
                                  (version-1.87.0)
                                  (edition-2021)
                                  t
                                  (main-derivation-without-body
                                   (value (val-unit))))))
