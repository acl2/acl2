; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "syntax")

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ logic-substitutions
  :parents (logic)
  :short "Substitutions in the logic syntax."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define operations to replace variables with terms in terms and formulas.
     These are quite simple, because the logic syntax has no binders."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defomap lsubst
  :short "Fixtype of substitutions of logical variables with logical terms."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are defined in [PDL:4] as
     finite sets of pairs with unique first components.
     So we use omaps here."))
  :key-type lsym
  :val-type lterm
  :pred lsubstp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist lsubst-list
  :short "Fixtype of lists of substitutions."
  :elt-type lsubst
  :true-listp t
  :elementp-of-nil t
  :pred lsubst-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist lsubst-list-list
  :short "Fixtype of lists of lists of substitutions."
  :elt-type lsubst-list
  :true-listp t
  :elementp-of-nil t
  :pred lsubst-list-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines lterms-subst
  :short "Apply a substitution to logical terms and lists of logical terms
          [PDL:4]."

  (define lterm-subst ((subst lsubstp) (term ltermp))
    :returns (new-term ltermp)
    :parents (logic-substitutions lterms-subst)
    :short "Apply a substitution to a logical term."
    (lterm-case
     term
     :var (b* ((var+term (omap::assoc term.name (lsubst-fix subst))))
            (if var+term
                (cdr var+term)
              (lterm-var term.name)))
     :const (lterm-const term.const)
     :call (make-lterm-call :func term.func
                            :args (lterm-list-subst subst term.args)))
    :measure (lterm-count term))

  (define lterm-list-subst ((subst lsubstp) (terms lterm-listp))
    :returns (new-terms lterm-listp)
    :parents (logic-substitutions lterms-subst)
    :short "Apply a substitution to a list of logical terms."
    (cond ((endp terms) nil)
          (t (cons (lterm-subst subst (car terms))
                   (lterm-list-subst subst (cdr terms)))))
    :measure (lterm-list-count terms))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual lterms-subst))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection lterm-subst-list ((x lsubst-listp) (term ltermp))
  :returns (terms lterm-listp)
  :short "Lift @(tsee lterm-subst) to lists of substitutions."
  (lterm-subst x term))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-subst ((subst lsubstp) (form formp))
  :returns (new-form formp)
  :short "Apply a substitution to a formula [PDL:5]."
  (form-case
   form
   :eq (form-eq (lterm-subst subst form.lhs)
                (lterm-subst subst form.rhs))
   :not (form-not (form-subst subst form.arg))
   :or (form-or (form-subst subst form.arg1)
                (form-subst subst form.arg2)))
  :measure (form-count form)
  :verify-guards :after-returns)
