; More utilities supporting the lifter(s)
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
; Copyright (C) 2016-2020 Kestrel Technology, LLC
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

;; This book will contain lifter utilities that are only used by the compositional lifters.

(include-book "lifter-utilities")
(local (include-book "kestrel/lists-light/len" :dir :system))

(defconst *invoke-opcodes*
  '(:invokevirtual
    :invokestatic
    :invokespecial
    :invokeinterface))

;; todo: consider memberp here (and then replace not-member-equal-of-nil below).
(defun make-step-opener-for-non-already-lifted-methods (all-lifted-methods)
  (declare (xargs :guard (all-method-designator-stringp all-lifted-methods)))
  ;; we'll avoid exporting this since many versions of this will be generated
  `(defthmd step-opener-for-non-already-lifted-methods
     (implies (and (member-equal (jvm::instruction-opcode (jvm::current-inst th s)) *invoke-opcodes*)
                   (not (member-equal (string-append (farg1 (jvm::current-inst th s)) ;the class name
                                                     (string-append "."
                                                                    (string-append (farg2 (jvm::current-inst th s)) ;the method name
                                                                                   (farg3 (jvm::current-inst th s))))) ;the method descriptor
                                      ',all-lifted-methods)))
              (equal (jvm::step th s)
                     (let ((inst (jvm::current-inst th s)))
                       (jvm::do-inst (jvm::instruction-opcode inst)
                                     inst th s))))
     :hints (("Goal" :in-theory (enable jvm::step)))))

;; Rules for handling subroutine calls when doing compositional lifting
;;todo: use these in unroll-java-code2
(defun compositional-lifter-rules ()
  '(step-opener-for-non-already-lifted-methods ;note that this one is defined on the fly
    not-member-equal-of-nil
    jvm::step-always-open ; jvm::step is replaced by JVM::STEP-ALWAYS-OPEN when we decide to open it
    step-opener-for-non-invokes ;open step, but only for non-invoke instructions
    natp-of-call-stack-size))

;; We open STEP for everything except invoke instructions, which are handled
;; specially depending on whether the method being invoked has already been
;; lifted.
;; todo: just go to step-always-open?
(defthm step-opener-for-non-invokes
  (implies (not (member-equal (jvm::instruction-opcode (jvm::current-inst th s)) *invoke-opcodes*))
           (equal (jvm::step th s)
                  (let ((inst (jvm::current-inst th s)))
                    (jvm::do-inst (jvm::instruction-opcode inst)
                                  inst th s))))
  :hints (("Goal" :in-theory (enable jvm::step))))


;; Desugar things like (param "foo") to an appropriate term about the stack items of STATE-VAR.
(mutual-recursion
 (defun desugar-params-in-assumption-term-to-stack-items (term ;state-var
                                                          param-name-to-slot-alist param-slot-to-stack-item-alist)
   (declare (xargs :guard (and (pseudo-termp term)
                               (symbol-alistp param-name-to-slot-alist)
                               (alistp param-slot-to-stack-item-alist))))
   (if (atom term)
       term
     (if (quotep term)
         term
       (let ((new-args (desugar-params-in-assumption-terms-to-stack-items (fargs term) ;state-var
                                                                          param-name-to-slot-alist param-slot-to-stack-item-alist))
             (fn (ffn-symb term)))
         (if (consp fn)
             ;;lambda:
             (let ((formals (farg1 (ffn-symb term)))
                   (body (farg2 (ffn-symb term))))
               `((lambda ,formals ,(desugar-params-in-assumption-term-to-stack-items body ;state-var
                                                                                     param-name-to-slot-alist param-slot-to-stack-item-alist)) ,@new-args))
           (if (eq 'param fn)
               (if (and (eql 1 (len (fargs term)))
                        (myquotep (farg1 term))
                        (stringp (unquote (farg1 term)))
                        (standard-char-listp (coerce (unquote (farg1 term)) 'list)) ;gross: justifies calling string-upcase
                        )
                   ;; Special treatment for a call of PARAM:
                   (b* ((string (unquote (first new-args)))
                        (param-name (pack$ (string-upcase string)))
                        (match (assoc-equal param-name param-name-to-slot-alist))
                        ((when (not match))
                         (er hard? 'desugar-params-in-assumption-term-to-stack-items "No match in local variable table for ~x0.~%" string))
                        (slot (cdr match))
                        (match (assoc-equal slot param-slot-to-stack-item-alist))
                        ((when (not match))
                         (er hard? 'desugar-params-in-assumption-term-to-stack-items "No match in param-slot-to-stack-item-alist for ~x0.~%" slot))
                        (stack-item (cdr match)))
                     stack-item)
                 (er hard? 'desugar-params-in-assumption-term-to-stack-items "Ill-formed call of param: ~x0." term))
             ;; (if (eq 'field fn)
             ;;     ;; If it's a call of FIELD, we put in the heap assumption and make
             ;;     ;; it into a call of GET-FIELD. TODO: Consider adding support
             ;;     ;; for just a field name, instead of a pair, when that is
             ;;     ;; unambiguous (but how will we know the class?)?
             ;;     `(get-field ,(nth 0 new-args) ,(nth 1 new-args) (jvm::heap ,))
             ;;   (if (eq 'static-field fn)
             ;;       ;; If it's a call of STATIC-FIELD, we put in the
             ;;       ;; static-field-map assumption and make it into a call of
             ;;       ;; JVM::GET-STATIC-FIELD.
             ;;       `(jvm::get-static-field ,(nth 0 new-args) ,(nth 1 new-args) (jvm::static-field-map ,))
             ;;     ;; normal case:
             (cons fn new-args)))))))
 (defun desugar-params-in-assumption-terms-to-stack-items (terms ;state-var
                                                           param-name-to-slot-alist param-slot-to-stack-item-alist)
   (declare (xargs :guard (and (pseudo-term-listp terms)
                               (symbol-alistp param-name-to-slot-alist)
                               (alistp param-slot-to-stack-item-alist))))
   (if (endp terms)
       nil
     (cons (desugar-params-in-assumption-term-to-stack-items (first terms) ;state-var
                                                             param-name-to-slot-alist param-slot-to-stack-item-alist)
           (desugar-params-in-assumption-terms-to-stack-items (rest terms) ;state-var
                                                              param-name-to-slot-alist param-slot-to-stack-item-alist)))))

(make-flag desugar-params-in-assumption-term-to-stack-items)

(defthm-flag-desugar-params-in-assumption-term-to-stack-items
  (defthm len-of-desugar-params-in-assumption-terms-to-stack-items
    (equal (len (desugar-params-in-assumption-terms-to-stack-items terms param-name-to-slot-alist param-slot-to-stack-item-alist))
           (len terms))
    :flag desugar-params-in-assumption-terms-to-stack-items)
  :skip-others t)

(defthm-flag-desugar-params-in-assumption-term-to-stack-items
  (defthm pseudo-termp-of-desugar-params-in-assumption-term-to-stack-items
    (implies (and (pseudo-termp term)
                  (symbol-alistp param-name-to-slot-alist)
                  (alistp param-slot-to-stack-item-alist)
                  (pseudo-term-listp (strip-cdrs param-slot-to-stack-item-alist)))
             (pseudo-termp (desugar-params-in-assumption-term-to-stack-items term param-name-to-slot-alist param-slot-to-stack-item-alist)))
    :flag desugar-params-in-assumption-term-to-stack-items)
  (defthm pseudo-term-listp-of-desugar-params-in-assumption-terms-to-stack-items
    (implies (and (pseudo-term-listp terms)
                  (symbol-alistp param-name-to-slot-alist)
                  (alistp param-slot-to-stack-item-alist)
                  (pseudo-term-listp (strip-cdrs param-slot-to-stack-item-alist)))
             (pseudo-term-listp (desugar-params-in-assumption-terms-to-stack-items terms param-name-to-slot-alist param-slot-to-stack-item-alist)))
    :flag desugar-params-in-assumption-terms-to-stack-items))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;these are little alists
(defund get-all-lifted-methods-from-table (wrld)
  (declare (xargs :guard (plist-worldp wrld)))
  (let ((table-alist (table-alist 'compositional-lifter-table wrld)))
    (if (not (symbol-alistp table-alist)) ;for guards
        (er hard? 'get-all-lifted-methods-from-table "Ill-formed compositional lifter table")
      (let ((all-lifted-methods (lookup-eq :all-lifted-methods table-alist)))
        (if (not (all-alistp all-lifted-methods))
            (er hard? 'get-all-lifted-methods-from-table "Ill-formed items in compositional lifter table")
          all-lifted-methods)))))

(defthm all-alistp-of-get-all-lifted-methods-from-table
  (all-alistp (get-all-lifted-methods-from-table wrld))
  :hints (("Goal" :in-theory (enable get-all-lifted-methods-from-table))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund add-stack-pops-for-parameters-above (parameter-types-above ;; these are in parameter order (early ones correspond to deeper stack items)
                                            stack-term)
  (declare (xargs :guard (and (jvm::all-typep parameter-types-above)
                              (true-listp parameter-types-above))))
  (if (endp parameter-types-above)
      stack-term
    (let* ((parameter-type-just-above (first parameter-types-above))
           (stack-term (if (member-eq parameter-type-just-above jvm::*two-slot-types*)
                           `(jvm::pop-long ,stack-term)
                         `(jvm::pop-operand ,stack-term))))
      (add-stack-pops-for-parameters-above (rest parameter-types-above) stack-term))))

;;(add-stack-pops-for-parameters-above '(:long :int :int) 'foo) = (JVM::POP-OPERAND (JVM::POP-OPERAND (JVM::POP-LONG FOO)))

(defthm pseudo-termp-of-add-stack-pops-for-parameters-above
  (implies (and (jvm::all-typep parameter-types-above)
                (true-listp parameter-types-above)
                (pseudo-termp stack-term))
           (pseudo-termp (add-stack-pops-for-parameters-above parameter-types-above stack-term)))
  :hints (("Goal" :in-theory (enable add-stack-pops-for-parameters-above))))

(defund stack-item-term (type ;the type of this stack item
                        parameter-types-above ;; these are in parameter order (early ones correspond to deeper stack items)
                        stack-term)
  (declare (xargs :guard (and (jvm::all-typep parameter-types-above)
                              (true-listp parameter-types-above)
                              (jvm::typep type))))
  (if (member-eq type jvm::*two-slot-types*)
      `(jvm::top-long ,(add-stack-pops-for-parameters-above parameter-types-above stack-term))
    `(jvm::top-operand ,(add-stack-pops-for-parameters-above parameter-types-above stack-term))))

(defthm pseudo-termp-of-stack-item-term
  (implies (and (jvm::all-typep parameter-types-above)
                (true-listp parameter-types-above)
                (jvm::typep type)
                (pseudo-termp stack-term))
           (pseudo-termp (stack-item-term type parameter-types-above stack-term)))
  :hints (("Goal" :in-theory (enable stack-item-term))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund param-slot-to-stack-item-alist (parameter-types slot th state-var)
  (if (endp parameter-types)
      nil
    (let* ((type (first parameter-types))
           (parameter-types-above (rest parameter-types))
           (stack-term `(jvm::stack (jvm::thread-top-frame ,th ,state-var))) ;todo: don't repeatedly make this?
           (stack-item-term (stack-item-term type parameter-types-above stack-term)))
      (acons slot stack-item-term
             (param-slot-to-stack-item-alist (rest parameter-types)
                                             (+ slot (jvm::type-slot-count type))
                                             th
                                             state-var)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;only used by compositional lifters
(defun make-poised-assumptions (staticp method-class method-name method-descriptor parameter-types state-var)
  (let* ((specialp (equal "<init>" method-name) ;;todo: what about super calls that use invokespecial? always make 2 theorems, one for invokespecial and one for invokevirtual
                   )
         (invoke-opcode (if staticp
                            :invokestatic
                          (if specialp
                              :invokespecial
                            :invokevirtual)))
         (interface-args (if (or staticp specialp)
                             (list nil) ;fixme: this assumes all static and special methods are from classes, not interfaces!
                           nil)))
    ;;TODO add 1 for "this" if it's an instance method? or not?  I think not..
    `((equal (lookup-equal (jvm::pc (jvm::thread-top-frame (th) ,state-var))
                           ;; what's the normal form here?
                           (jvm::method-program (jvm::method-info (jvm::thread-top-frame (th) ,state-var))))
             '(,invoke-opcode
               ,method-class ,method-name ,method-descriptor ,parameter-types ,@interface-args))
      ,@(if (not staticp)
            `((addressp (jvm::top-operand ,(jvm::pop-items-off-stack  ; todo: test this with a non-empty list of params!  may need to unroll this (now or when assumptions are simplified)
                                            parameter-types
                                            '(jvm::stack (jvm::thread-top-frame (th) s0))))))
          nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; TODO: Compare to parameter-assumptions-aux, but note that this does not generate equalities that introduce vars for the params
;; TODO: Flesh out the missing cases
(defund assumptions-about-parameters-on-stack (parameter-types
                                               slot
                                               param-slot-to-name-alist array-length-alist th state-var)
  (declare (xargs :guard (and (true-listp parameter-types)
                              (jvm::all-typep parameter-types)
                              (natp slot)
                              (param-slot-to-name-alistp param-slot-to-name-alist)
                              (array-length-alistp array-length-alist)
                              (pseudo-termp th)
                              (symbolp state-var))))
  (if (endp parameter-types)
      nil
    (let* ((type (first parameter-types))
           (parameter-types-above (rest parameter-types))
           (stack-term `(jvm::stack (jvm::thread-top-frame ,th ,state-var))) ;todo: don't repeatedly make this?
           (stack-item-term (stack-item-term type parameter-types-above stack-term))
           (parameter-name (lookup slot param-slot-to-name-alist))
           (assumptions (if (jvm::primitive-typep type)
                            (type-assumptions-for-param type stack-item-term
                                                        nil ; assume-java-type-ranges ; todo: consider t here, or pass through
                                                        ) ;todo: may want to expand things like java-short-as-intp
                          (if (jvm::class-or-interface-namep type)
                              (cw  "(Note: Unhandled parameter type (generating no assumptions): ~x0.)~%" type)
                            ;; Must be an array-type:
                            (if (jvm::is-one-dim-array-typep type)
                                (if (member-eq (jvm::get-array-component-type type) jvm::*bv-types*)
                                    ;;todo: handle other types
                                    ;; but first add support for more types
                                    ;; in array-refp If it's an 1-d array
                                    ;; type of a handled type (and we
                                    ;; know the length), we generate an
                                    ;; array-refp hyp for the local
                                    (let* ((len (lookup-eq parameter-name array-length-alist))
                                           (array-dims (if len
                                                           `',(list len) ;need a constant here, not something like (cons '55 'nil)
                                                         (prog2$ (cw "(Note: Array parameter with unknown length: ~x0.)~%" parameter-name)
                                                                 ;;todo: I had a call of array-contents here and it didn't get expanded (does the simplifier assume terms coming from assumptions are already simplified?!)
                                                                 `(cons (len (get-field ,stack-item-term '("ARRAY" "contents" . "dummy-descriptor") (jvm::heap ,state-var)))
                                                                        'nil))))
                                           (component-type (farg1 type)))
                                      `((array-refp ,stack-item-term
                                                    ,array-dims
                                                    ',component-type
                                                    (jvm::heap ,state-var))))
                                  (cw  "(Note: Unhandled parameter type (generating no assumptions): ~x0.)~%" type))
                              (cw  "(Note: Unhandled parameter type (generating no assumptions): ~x0.)~%" type))))))
      (append assumptions
              (assumptions-about-parameters-on-stack (rest parameter-types)
                                                     (+ slot (jvm::type-slot-count type))
                                                     param-slot-to-name-alist array-length-alist th state-var)))))
