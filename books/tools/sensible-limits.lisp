; Copyright (C) 2026, Google LLC
; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.
;
; books/tools/sensible-limits.lisp
;
; Acknowledgement: written with the help of Gemini.
;
; Set some sensible prover limits (local to the current book or form only).
; Macros only, no tables, no include-book dependencies, no trust tags.
; See sensible-limits-doc.lisp for the XDOC documentation (:doc
; sensible-limits).
;
; Including this book alone does not modify any limits or hints.  Using
; (set-sensible-limits), (set-large-limits), (with-sensible-limits ...), or
; (with-large-limits ...) affects only the current book/form and never poisons
; any book that includes it.
;
; Sensible limits:
;   - 500000 prover steps
;   - at most five levels of goal, 4 dots in a goal (e.g. Subgoal 1.2.3.4.5)
;   - induction level 1
;   - backchain limit (50 100)
;   - rewrite stack limit 500
;   - subgoal loop limits (50 . 2)
;
; Large (still finite) limits:
;   - 20000000 prover steps
;   - at most 21 levels of goal, 20 dots in a goal
;   - induction level 3
;   - backchain limit (500 1000)
;   - rewrite stack limit 2000
;   - subgoal loop limits (500 . 2)

(in-package "ACL2")

(defmacro sl-subgoal-depth-hint (max-dots)
  `(and (clause-id-p id)
        (> (len (access clause-id id :case-lst)) ,(1+ max-dots))
        (list :error
              (msg "Subgoal depth limit exceeded at ~s0 (max dots: ~x1)."
                   (string-for-tilde-@-clause-id-phrase id)
                   ,max-dots))))

(defmacro sl-step-limited-forms (&rest forms)
  (cond ((endp forms)
         '(value-triple :invisible))
        ((endp (cdr forms))
         `(with-prover-step-limit
            (step-limit-from-table (w state)) t
            ,(car forms)))
        (t
         `(progn
            (with-prover-step-limit
              (step-limit-from-table (w state)) t
              ,(car forms))
            (sl-step-limited-forms ,@(cdr forms))))))

(defmacro set-sensible-limits ()
  '(with-output
     :off (event summary)
     (progn
       (set-prover-step-limit 500000)
       (set-backchain-limit '(50 100))
       (set-induction-depth-limit 1)
       (set-rewrite-stack-limit 500)
       (set-subgoal-loop-limits '(50 . 2))
       (remove-default-hints
         '((sl-subgoal-depth-hint 4)
           (sl-subgoal-depth-hint 20)))
       (add-default-hints
         '((sl-subgoal-depth-hint 4))))))

(defmacro set-large-limits ()
  '(with-output
     :off (event summary)
     (progn
       (set-prover-step-limit 20000000)
       (set-backchain-limit '(500 1000))
       (set-induction-depth-limit 3)
       (set-rewrite-stack-limit 2000)
       (set-subgoal-loop-limits '(500 . 2))
       (remove-default-hints
         '((sl-subgoal-depth-hint 4)
           (sl-subgoal-depth-hint 20)))
       (add-default-hints
         '((sl-subgoal-depth-hint 20))))))

(defmacro with-sensible-limits (&rest forms)
  `(with-prover-step-limit
     nil t
     (encapsulate
       ()
       (set-sensible-limits)
       (sl-step-limited-forms ,@forms))))

(defmacro with-large-limits (&rest forms)
  `(with-prover-step-limit
     nil t
     (encapsulate
       ()
       (set-large-limits)
       (sl-step-limited-forms ,@forms))))
