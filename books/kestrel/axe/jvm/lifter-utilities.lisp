; Utilities supporting the JVM lifter(s)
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

(include-book "kestrel/utilities/defmergesort" :dir :system)
(include-book "../make-axe-rules") ; for make-axe-rules-from-theorem
(include-book "../priorities")
(include-book "../dags")
;(include-book "../jvm/heap0")
(include-book "kestrel/jvm/jvm" :dir :system) ; for jvm::current-inst
(include-book "kestrel/jvm/call-stacks" :dir :system)
(include-book "kestrel/jvm/method-designator-strings" :dir :system)
(include-book "kestrel/utilities/quote" :dir :system)
(include-book "kestrel/sequences/defforall" :dir :system)
(local (include-book "kestrel/lists-light/len" :dir :system))
;(local (include-book "kestrel/lists-light/member-equal" :dir :system)) ; needed without kestrel/jvm/jvm

;;These rules just get rid of all branches with exception/error states (totally
;;unsound, but helpful to guess an invariant to be checked later). ffffffixme:
;;get rid of all uses of this that affect soundness (some uses might be okay,
;;e.g., for guessing invariants)

(defconst *ignore-exception-pseudo-rule-1*
  '(equal (myif test (jvm::obtain-and-throw-exception exception-class-name debug-info th s1) s2)
          s2))

(defconst *ignore-exception-pseudo-rule-2*
  '(equal (myif test s1 (jvm::obtain-and-throw-exception exception-class-name debug-info th s2))
          s1))

;; Note that these rules do not correspond to true theorems!  So we cannot make
;; them from theorems in the usual way.  TODO: Arrange to have a message
;; printed when these fire?
(make-event
 `(defconst *ignore-exception-axe-rule-set*
    ',(append (make-axe-rules-from-theorem! *ignore-exception-pseudo-rule-1* 'ignore-exceptions-1 nil nil t (w state))
              (make-axe-rules-from-theorem! *ignore-exception-pseudo-rule-2* 'ignore-exceptions-2 nil nil t (w state)))))

;want these to fire before we lift the if
(set-axe-rule-priority ignore-exceptions-1 -1)
(set-axe-rule-priority ignore-exceptions-2 -1)

;; TODO: Pull these out as above.  We need a way to refer to named terms that are not actually theorems.
;; Note that these rules do not correspond to true theorems!  So we cannot make
;; them from theorems in the usual way.  TODO: Arrange to have a message
;; printed when these fire?
(make-event
 `(defconst *ignore-error-state-axe-rule-set*
    ',(append (make-axe-rules-from-theorem! '(equal (myif test (jvm::error-state msg s) s2)
                                                    s2)
                                            'ignore-error-state-1 nil nil t (w state))
              (make-axe-rules-from-theorem! '(equal (myif test s1 (jvm::error-state msg s))
                                                    s1)
                                            'ignore-error-state-2 nil nil t (w state))
              (make-axe-rules-from-theorem! '(equal (run-until-exit-segment-or-hit-loop-header segment-stack-height segment-pcs loop-headers (jvm::error-state msg state))
                                                    (jvm::error-state msg state))
                                            'run-until-exit-segment-or-hit-loop-header-of-error-state nil nil t (w state))
              (make-axe-rules-from-theorem! '(equal (run-until-exit-segment SEGMENT-STACK-HEIGHT SEGMENT-PCS (jvm::error-state msg state))
                                                    (jvm::error-state msg state))
                                            'run-until-exit-segment-of-error-state nil nil t (w state)))))

;want these to fire before we lift the if
(set-axe-rule-priority ignore-error-state-1 -1)
(set-axe-rule-priority ignore-error-state-2 -1)

;; (defun ignore-exceptions-and-errors-runes ()
;;   (prog2$ (cw "(WARNING: Ignoring exceptions and errors!)~%")
;;           (append (ignore-error-state-runes)
;;                   (ignore-exceptions-runes))))

(defun standard-hyps-basic0 (state-term)
  `((equal (alistp (jvm::thread-table ,state-term))
           't)
    ;;new:
    (equal (jvm::method-synchronizedp (jvm::method-info (jvm::thread-top-frame (th) ,state-term)))
           'nil)))

;todo: why not say statep?  maybe it needs to be expanded?
;these are for the state *after* the invoke instruction
(defun standard-hyps-basic (state-term)
  (append (standard-hyps-basic0 state-term)
          `(;; the call stack has at least one frame (redundant?): drop this?:
            (equal (equal '0 (jvm::call-stack-size (jvm::binding (th) (jvm::thread-table ,state-term))) ;(len (jvm::call-stack (th) ,state-term))
                          )
                   'nil)
            ;;actually we need a caller frame for the driver too
            (equal (< '1 (jvm::call-stack-size (jvm::binding (th) (jvm::thread-table ,state-term)) ;(jvm::call-stack (th) ,state-term)
                                               ))
                   't))))

(defun standard-hyps-basic-before-invoke (state-term)
  (append (standard-hyps-basic0 state-term)
          `((equal (equal '0 (jvm::call-stack-size (jvm::binding (th) (jvm::thread-table ,state-term))) ;(len (jvm::call-stack (th) ,state-term))
                          )
                   'nil))))

;TODO: switch to just using alists
(defun class-table-hyps (state-var class-table-map)
  (if (endp class-table-map)
      nil
    (append (let* ((entry (car class-table-map))
                   (class-name (car entry))
                   (class-info (cdr entry)))
              `((jvm::bound-in-class-tablep ',class-name (jvm::class-table ,state-var))
                (equal (jvm::get-class-info ',class-name (jvm::class-table ,state-var))
                       ',class-info)))
            (class-table-hyps state-var (cdr class-table-map)))))

;TODO: Switch to just using this version everywhere?  The result contains untranslated terms!
(defun class-table-hyps2 (state-var class-alist)
  (if (endp class-alist)
      nil
    (append (let* ((entry (car class-alist))
                   (class-name (car entry))
                   ;;(class-info (cdr entry))
                   )
              `((equal (jvm::get-class-info ',class-name (jvm::class-table ,state-var))
                       ,(pack$ "*" class-name "-CLASS-INFO*"))
                (jvm::bound-in-class-tablep ',class-name (jvm::class-table ,state-var))))
            (class-table-hyps2 state-var (cdr class-alist)))))

;; (defthmd alistp-when-class-infop
;;   (implies (jvm::class-infop class-info class-name)
;;            (alistp class-info))
;;   :hints (("Goal" :in-theory (enable jvm::class-infop alistp)))))

;; (thm
;;  (IMPLIES (CLASS-ALISTP CLASS-ALIST)
;;           (ALISTP (LOOKUP-EQUAL class-name CLASS-ALIST)))
;;  :hints (("Goal" :in-theory (enable LOOKUP-EQUAL assoc-equal))))

;; A dummy function that has special meaning when used in invariants (it gets
; replaced by a term representing the array contents of the given expression in
; the heap of the given overarching state).
(defstub contents (x) x)

;replace things like (contents <blah>) with (GET-FIELD <blah> '("ARRAY" "contents" . "dummy-descriptor") (JVM::HEAP <state-var>))
(mutual-recursion
 (defund desugar-calls-of-contents-in-term (term heap-term)
   (declare (xargs :guard (and (pseudo-termp term)
                               (pseudo-termp heap-term))))
   (if (atom term)
       term
     (if (quotep term)
         term
       (let ((new-args (desugar-calls-of-contents-in-terms (fargs term) heap-term))
             (fn (ffn-symb term)))
         (if (consp fn)
             ;;lambda:
             (let ((formals (farg1 (ffn-symb term)))
                   (body (farg2 (ffn-symb term))))
               `((lambda ,formals ,(desugar-calls-of-contents-in-term body heap-term)) ,@new-args))
           (if (eq 'contents fn)
               ;; Special treatment for contents:
               (let* ((arg (first new-args)))
                 `(get-field ,arg '("ARRAY" "contents" . "dummy-descriptor") ,heap-term))
             ;;normal case:
             (cons fn new-args)))))))
 (defund desugar-calls-of-contents-in-terms (terms heap-term)
   (declare (xargs :guard (and (pseudo-term-listp terms)
                               (pseudo-termp heap-term))))
   (if (endp terms)
       nil
     (cons (desugar-calls-of-contents-in-term (first terms) heap-term)
           (desugar-calls-of-contents-in-terms (rest terms) heap-term)))))

(make-flag desugar-calls-of-contents-in-term)

(defthm-flag-desugar-calls-of-contents-in-term
  (defthm len-of-desugar-calls-of-contents-in-terms
    (equal (len (desugar-calls-of-contents-in-terms terms heap-term))
           (len terms))
    :flag desugar-calls-of-contents-in-terms)
  :skip-others t
  :hints (("Goal" :in-theory (enable desugar-calls-of-contents-in-terms))))

(defthm-flag-desugar-calls-of-contents-in-term
  (defthm pseudo-termp-of-desugar-calls-of-contents-in-term
    (implies (and (pseudo-termp term)
                  (pseudo-termp heap-term))
             (pseudo-termp (desugar-calls-of-contents-in-term term heap-term)))
    :flag desugar-calls-of-contents-in-term)
  (defthm pseudo-term-listp-of-desugar-calls-of-contents-in-terms
    (implies (and (pseudo-term-listp terms)
                  (pseudo-termp heap-term))
             (pseudo-term-listp (desugar-calls-of-contents-in-terms terms heap-term)))
    :flag desugar-calls-of-contents-in-terms)
  :hints (("Goal" :in-theory (enable desugar-calls-of-contents-in-term desugar-calls-of-contents-in-terms))))

; A dummy function that has special meaning when used in invariants (it gets
; replaced by a term representing the local var with the given name in the
; given over-arching state).
(defstub var (x) x)

; A dummy function that has special meaning when used in invariants (it gets
; replaced by a term representing the field of the given object with the given
; class-name-field-name pair in the heap of the over-arching state).
(defstub field (address pair) t)

;; ; A dummy function that has special meaning when used in invariants (it gets
;; ; replaced by a term representing the static field of the given object with the given
;; ; class-name-field-name pair in the over-arching state).
(defstub static-field (class-name field-id) t)

;todo: rename
;replace things like (var "i") with things like (JVM::NTH-LOCAL '4 (JVM::LOCALS (JVM::thread-top-frame (th) <state-var>)))
;todo: what is the form of the input (an untranslated term with no fancy macros?)?
(mutual-recursion
 (defun desugar-invars (terms state-var local-vars-for-pc)
   ;; (declare (xargs :guard (and (pseudo-term-listp terms)
   ;;                             (alistp local-vars-for-pc))))
   (if (endp terms)
       nil
     (cons (desugar-invar (first terms) state-var local-vars-for-pc)
           (desugar-invars (rest terms) state-var local-vars-for-pc))))
 (defun desugar-invar (term state-var local-vars-for-pc)
   ;; (declare (xargs :guard (and (pseudo-termp term)
   ;;                             (alistp local-vars-for-pc))))
   (if (atom term)
       term
     (if (quotep term)
         term
       (let ((new-args (desugar-invars (fargs term) state-var local-vars-for-pc))
             (fn (ffn-symb term)))
         (if (consp fn)
             ;;lambda:
             (let ((formals (farg1 (ffn-symb term)))
                   (body (farg2 (ffn-symb term))))
               `((lambda ,formals ,(desugar-invar body state-var local-vars-for-pc)) ,@new-args))
           (if (eq 'var fn)
               ;; Special treatment for var:
               (let* ((string (unquote (first new-args)))
                      (match (assoc-equal string local-vars-for-pc)))
                 (if (not match)
                     (er hard? 'desugar-invar "No match in local variable table for ~x0.~%" string)
                   (let ((local-num (second match)))
                     `(jvm::NTH-local ',local-num (JVM::LOCALS (JVM::thread-top-frame (th) ,state-var))))))
             (if (eq 'field fn)
                 ;; If it's a call of FIELD, we put in the heap term and make
                 ;; it into a call of GET-FIELD.  TODO: Consider adding support
                 ;; for just a field name, instead of a pair, when that is
                 ;; unambiguous (but how will we know the class?)?
                 `(get-field ,(nth 0 new-args) ,(nth 1 new-args) (jvm::heap ,state-var))
               (if (eq 'static-field fn)
                   ;; If it's a call of STATIC-FIELD, we put in the
                   ;; static-field-map term and make it into a call of
                   ;; JVM::GET-STATIC-FIELD.
                   `(jvm::get-static-field ,(nth 0 new-args) ,(nth 1 new-args) (jvm::static-field-map ,state-var))
                 ;; normal case:
                 (cons fn new-args))))))))))

;; For making things more human readable.  Replaces make-states with :good and
;; run-until... with :bad.
(defun clarify-lifter-branches (term)
  (if (not (consp term))
      term
    (let ((fn (ffn-symb term)))
      (if (eq 'quote fn)
          term
        (if (eq 'myif fn)
            `(myif ,(clarify-lifter-branches (farg1 term))
                   ,(clarify-lifter-branches (farg2 term))
                   ,(clarify-lifter-branches (farg3 term)))
          (if (eq 'JVM::MAKE-STATE fn)
              :good
            (if (member-eq fn '(RUN-UNTIL-EXIT-SEGMENT-OR-HIT-LOOP-HEADER ;for the non-unrolling lifter
                                RUN-UNTIL-RETURN-FROM-STACK-HEIGHT ;for the unrolling lifter
                                ))
                :bad
              term)))))))

(defun check-quotep (obj)
  (if (quotep obj)
      obj
    (er hard? 'check-quotep "expected the object to be a quotep: ~x0." obj)))

(encapsulate ()
  (local (include-book "kestrel/bv/logext" :dir :system))
  (local (include-book "kestrel/bv/bvsx" :dir :system))
  (local (include-book "kestrel/bv/rules" :dir :system))

  ;; Justifies using (equal (bvsx 32 8 x) x) to check for the valid range of bytes
  (thm
   (implies (unsigned-byte-p 32 x)
            (equal (equal (bvsx 32 8 x) x)
                   (and (<= (jvm::decode-signed x) 127)
                        (<= -128 (jvm::decode-signed x)))))
   :hints (("Goal" ; :cases ((equal 0 (getbit 7 x)))
            :use ((:instance equal-of-bvsx-and-constant
                             (k x)
                             (x x)
                             (old-size 8)
                             (new-size 32))
                  (:instance acl2::split-bv
                             (x x)
                             (n 32)
                             (m 7)))
            :in-theory (e/d ( ;bvsx
                             <-of-logext-and-constant-arg1
                             <-of-logext-and-constant-arg2
                             bvcat logapp
                             )
                            (loghead$inline ; we don't have the macro alias?
                             logext expt mod equal-of-bvsx-and-constant))))))

;;  Makes a list of assumptions about TERM. This is for values stored in stack slots,
;; local vars, instance fields, and static fields.  Not for arrays.
;; ;TODO: Think about inputs that are fields of objects, including "this"
;; TODO: Rename, as this only supports scalar types
;; See also books/kestrel/jvm/int-subtypes.lisp
(defund type-assumptions-for-param (type term assume-java-type-ranges)
  (declare (xargs :guard (and (jvm::primitive-typep type) ;todo: gen? perhaps use addressp.
                              (pseudo-termp term)
                              (booleanp assume-java-type-ranges))))
  (case type
    (:int `((unsigned-byte-p '32 ,term))) ;use java-intp, but we need to expose this to the smt solver
    ;; Types smaller than int are represented as ints (32 bits) with optional
    ;; range constraints.
    (:byte `((unsigned-byte-p '32 ,term)
             ,@(and assume-java-type-ranges
                    ;; We could try using an equivalent claim using 2 inequalities:
                    `((equal (bvsx '32 '8 ,term) ,term)))))
    (:short `((unsigned-byte-p '32 ,term)
              ,@(and assume-java-type-ranges
                     ;; We could try using an equivalent claim using 2 inequalities:
                     `((equal (bvsx '32 '16 ,term) ,term)))))
    (:boolean `((unsigned-byte-p '32 ,term)
                ,@(and assume-java-type-ranges
                       ;; must be 0 or 1:
                       `((bvlt '32 ,term '2)))))
    (:char `(,@(and assume-java-type-ranges
                    `((bvlt '32 ,term '65536)))
             (unsigned-byte-p '32 ,term)))
    (:long `((unsigned-byte-p '64 ,term))) ;use java-longp, but we need to expose this to the smt solver
    (:float `((jvm::java-floatp ,term)))
    (:double `((jvm::java-doublep ,term)))
    ;; unreachable:
    (acl2::otherwise (er hard 'type-assumptions-for-param "Unrecognized type: ~x0." type))))

(defthm pseudo-term-listp-of-type-assumptions-for-param
  (implies (pseudo-termp term)
           (pseudo-term-listp (type-assumptions-for-param type term assume-java-type-ranges)))
  :hints (("Goal" :in-theory (enable type-assumptions-for-param))))

;; Sort vars by putting all vars that are also in guide-vars first (in
;; the same order as in guide-vars), then the order used by symbol<.
(defun sort-vars-with-guidance (vars guide-vars)
  (declare (xargs :guard (and (symbol-listp guide-vars)
                              (symbol-listp vars))))
  (if (endp guide-vars)
      (merge-sort-symbol< vars)
    (let ((guide-var (first guide-vars)))
      (if (member-eq guide-var vars)
          (cons guide-var (sort-vars-with-guidance (remove-eq guide-var vars) (rest guide-vars)))
        (sort-vars-with-guidance vars (rest guide-vars))))))

;; Stub to be used in :assumptions passed to the lifter, to wrap a string naming a parameter.
(defstub param (x) t)

(in-theory (disable string-upcase to-string))

;; Desugar things like (param "foo") to an appropriate term about the locals of STATE-VAR.
(mutual-recursion
 (defun desugar-params-in-assumption-terms (terms state-var param-name-to-slot-alist)
   (declare (xargs :guard (and (pseudo-term-listp terms)
                               (symbol-alistp param-name-to-slot-alist))))
   (if (endp terms)
       nil
     (cons (desugar-params-in-assumption-term (first terms) state-var param-name-to-slot-alist)
           (desugar-params-in-assumption-terms (rest terms) state-var param-name-to-slot-alist))))
 (defun desugar-params-in-assumption-term (term state-var param-name-to-slot-alist)
   (declare (xargs :guard (and (pseudo-termp term)
                               (symbol-alistp param-name-to-slot-alist))))
   (if (atom term)
       term
     (if (quotep term)
         term
       (let ((new-args (desugar-params-in-assumption-terms (fargs term) state-var param-name-to-slot-alist))
             (fn (ffn-symb term)))
         (if (consp fn)
             ;;lambda:
             (let ((formals (farg1 (ffn-symb term)))
                   (body (farg2 (ffn-symb term))))
               `((lambda ,formals ,(desugar-params-in-assumption-term body state-var param-name-to-slot-alist)) ,@new-args))
           (if (eq 'param fn)
               (if (and (eql 1 (len (fargs term)))
                        (myquotep (farg1 term))
                        (stringp (unquote (farg1 term)))
                        (standard-char-listp (coerce (unquote (farg1 term)) 'list)) ;gross: justifies calling string-upcase
                        )
                   ;; Special treatment for a call of PARAM:
                   (let* ((string (unquote (first new-args)))
                          (param-name (pack$ (string-upcase string)))
                          (match (assoc-equal param-name param-name-to-slot-alist)))
                     (if (not match)
                         (er hard? 'desugar-params-in-assumption-term "No match in local variable table for ~x0.~%" string)
                       (let ((local-num (cdr match)))
                         `(jvm::nth-local ',local-num (jvm::locals (jvm::thread-top-frame (th) ,state-var))))))
                 (er hard? 'desugar-params-in-assumption-term "Ill-formed call of param: ~x0." term))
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
             (cons fn new-args))))))))

(in-theory (disable JVM::PRIMITIVE-TYPEP
                    JVM::REFERENCE-TYPEP
                    JVM::LOCAL-VARIABLE-TABLEP))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund param-slot-to-name-alistp (alist)
  (declare (xargs :guard t))
  (and (alistp alist)
       (nat-listp (strip-cars alist))
       (symbol-listp (strip-cdrs alist))))

(defthm param-slot-to-name-alistp-forward-to-alistp
  (implies (param-slot-to-name-alistp alist)
           (alistp alist))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable param-slot-to-name-alistp))))

(defthmd alistp-when-param-slot-to-name-alistp
  (implies (param-slot-to-name-alistp alist)
           (alistp alist))
  :hints (("Goal" :in-theory (enable param-slot-to-name-alistp))))

(defthmd symbolp-of-lookup-equal-when-param-slot-to-name-alistp
  (implies (param-slot-to-name-alistp alist)
           (symbolp (lookup-equal slot alist)))
  :hints (("Goal" :in-theory (enable param-slot-to-name-alistp lookup-equal assoc-equal))))

(defthmd symbol-listp-of-strip-cdrs-when-param-slot-to-name-alistp
  (implies (param-slot-to-name-alistp alist)
           (symbol-listp (strip-cdrs alist)))
  :hints (("Goal" :in-theory (enable param-slot-to-name-alistp))))

;; Disabled since hung on natp
(defthmd natp-of-car-of-rassoc-equal-when-param-slot-to-name-alistp
  (implies (and (param-slot-to-name-alistp param-slot-to-name-alist)
                (rassoc-equal x param-slot-to-name-alist) ; it is present
                )
           (natp (car (rassoc-equal x param-slot-to-name-alist))))
  :hints (("Goal" :in-theory (enable rassoc-equal param-slot-to-name-alistp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The alist returned is ordered by slot.
(defund make-param-slot-to-name-alist-aux (parameter-types slot local-variable-table param-names)
  (declare (xargs :guard (and (true-listp parameter-types)
                              (jvm::all-typep parameter-types)
                              (natp slot)
                              (jvm::local-variable-tablep local-variable-table)
                              (or (eq :auto param-names)
                                  (and (symbol-listp param-names)
                                       (equal (len param-names)
                                              (len parameter-types)))))
                  :verify-guards nil ;;done below
                  ))
  (if (endp parameter-types)
      nil
    (b* ((type (first parameter-types))
         (slot-count (jvm::type-slot-count type))
         ((mv erp name) (if (not (eq :auto param-names)) ;use user-supplied param-names, if given
                            (mv (erp-nil) (first param-names))
                          (if local-variable-table
                              (let ((name-and-type
                                     (jvm::lookup-in-local-variable-table slot 0 ;PC 0 means the start of the method
                                                                     local-variable-table)))
                                (if (not name-and-type)
                                    (prog2$ (er hard? 'make-param-slot-to-name-alist-aux "No binding found in the local var table for param ~x0." slot)
                                            (mv (erp-t) nil))
                                  (if (not (standard-char-listp (coerce (car name-and-type) 'list)))
                                      (prog2$ (er hard? 'make-param-slot-to-name-alist-aux "Name contains non-standard characters: ~x0." (car name-and-type))
                                              (mv (erp-t) nil))
                                    (mv (erp-nil)
                                        (pack$ (string-upcase (car name-and-type)))))))
                            ;; There is no local variable table, so just call it PARAM<N>:
                            ;;todo: should param numbering start at 1 here?
                            ;; TODO: Should param numbering not increase by 2 for doubles/longs (that is, not follow the slots)?
                            (mv (erp-nil) (pack$ 'param slot)))))
         ((when erp) nil) ;could return the error...
         (res (make-param-slot-to-name-alist-aux (rest parameter-types) (+ slot-count slot) local-variable-table
                                                 (if (eq :auto param-names)
                                                     param-names
                                                   (rest param-names)))))
      (if (member-eq name (strip-cdrs res))
          ;; Can happen if two param names differ only in case:
          (er hard? 'make-param-slot-to-name-alist-aux "Parameter name clash on ~x0." name)
        (acons slot name res)))))

(local
  (defthm alistp-of-make-param-slot-to-name-alist-aux
    (alistp (make-param-slot-to-name-alist-aux parameter-types slot local-variable-table param-names))
    :hints (("Goal" :in-theory (enable make-param-slot-to-name-alist-aux)))))

(verify-guards make-param-slot-to-name-alist-aux)

(local
  (defthm param-slot-to-name-alistp-of-make-param-slot-to-name-alist-aux
    (implies (and (true-listp parameter-types)
                  (jvm::all-typep parameter-types)
                  (natp slot)
                  (jvm::local-variable-tablep local-variable-table)
                  (or (eq :auto param-names)
                      (symbol-listp param-names)))
             (param-slot-to-name-alistp (make-param-slot-to-name-alist-aux parameter-types slot local-variable-table param-names)))
    :hints (("Goal" :induct (make-param-slot-to-name-alist-aux parameter-types slot local-variable-table param-names)
             :in-theory (enable make-param-slot-to-name-alist-aux param-slot-to-name-alistp strip-cars)))))

;; Make an alist from param/local slots to names.  Use the user-supplied
;; param-names if given, else use the local-variable-table if present,
;; otherwise, call them param0, param1, etc.  If this is an instance method, we
;; skip param0 because it would represent "this".
;; Some similar code is in parameter-assumptions.
;; The alist returned is ordered by slot.
(defund make-param-slot-to-name-alist (method-info
                                      param-names ;often nil
                                      )
  (declare (xargs :guard (and (jvm::method-infop method-info)
                              (or (eq :auto param-names)
                                  (symbol-listp param-names)))))
  (b* ((parameter-types (lookup-eq :parameter-types method-info)) ;does not include "this"
       ((when (and (not (eq :auto param-names))
                   (not (eql (len param-names) (len parameter-types)))))
        (er hard? 'parameter-names "Wrong number of parameter names given.  Names: ~x0.  Types: ~x1." param-names parameter-types))
       (local-variable-table (lookup-eq :local-variable-table method-info)) ;may be nil
       (staticp (jvm::method-staticp method-info))
       (first-param-slot (if staticp 0 1)) ;skip a slot for "this" if it's an instance method
       )
    (make-param-slot-to-name-alist-aux parameter-types first-param-slot local-variable-table param-names))) ;todo: refactor to not call make-param-slot-to-name-alist twice?

(defthm param-slot-to-name-alistp-of-make-param-slot-to-name-alist
  (implies (and (jvm::method-infop method-info)
                (or (eq :auto param-names)
                    (symbol-listp param-names)))
           (param-slot-to-name-alistp (make-param-slot-to-name-alist method-info param-names)))
  :hints (("Goal" :in-theory (enable make-param-slot-to-name-alist))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A triple of name, index, and type, e.g., ("i" 4 :INT).
(defund local-var-for-pcp (x)
  (declare (xargs :guard t))
  (and (true-listp x)
       (eql 3 (len x))
       (stringp (first x))
       (natp (second x))
       (jvm::typep (third x))))

(defun <-local-vars-for-pc (x y)
  (declare (xargs :guard (and (local-var-for-pcp x)
                              (local-var-for-pcp y))
                  :guard-hints (("Goal" :in-theory (enable local-var-for-pcp)))))
  (< (second x) (second y)))

;; Introduces all-local-var-for-pcp:
(defforall-simple local-var-for-pcp)

;todo: defmergesort should do this:
(defthm all-local-var-for-pcp-of-rev
  (equal (all-local-var-for-pcp (rev acc))
         (all-local-var-for-pcp acc))
  :hints (("Goal" :in-theory (enable all-local-var-for-pcp rev))))
(defmergesort merge-sort-local-vars-for-pc merge-local-vars-for-pc <-local-vars-for-pc local-var-for-pcp)

;show the local vars in scope for this PC:
(defun local-vars-for-pc (pc local-variable-table)
  (if (endp local-variable-table)
      nil
    (let* ((entry (first local-variable-table))
           (start-pc (nth 1 entry))
           (end-pc (nth 2 entry)))
      (if (and
           ;; the spec seems unclear as to whether start and length indicate the interval:
           ;; [start,start+length], which would have actually be length+1 elements (!)
           ;; or the interval [start,start+length-1].  this code assumes the latter:
           (<= start-pc pc)
           (<= pc end-pc))
          (let ((index (nth 0 entry))
                (name (nth 3 entry))
                (type (nth 4 entry)))
            (cons (list name index type)
                  (local-vars-for-pc pc (rest local-variable-table))))
        (local-vars-for-pc pc (rest local-variable-table))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund assumptions-that-classes-are-initialized (class-names state-var)
  (if (endp class-names)
      nil
    (cons `(memberp ',(first class-names) (jvm::initialized-classes ,state-var))
          (assumptions-that-classes-are-initialized (rest class-names) state-var))))

(defthm pseudo-term-listp-of-assumptions-that-classes-are-initialized
  (implies (symbolp state-var)
           (pseudo-term-listp (assumptions-that-classes-are-initialized class-names state-var)))
  :hints (("Goal" :in-theory (enable assumptions-that-classes-are-initialized))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund assumptions-that-classes-are-uninitialized (class-names state-var)
  (if (endp class-names)
      nil
    (cons `(not (memberp ',(first class-names) (jvm::initialized-classes ,state-var)))
          (assumptions-that-classes-are-uninitialized (rest class-names) state-var))))

(defthm pseudo-term-listp-of-assumptions-that-classes-are-uninitialized
  (implies (symbolp state-var)
           (pseudo-term-listp (assumptions-that-classes-are-uninitialized class-names state-var)))
  :hints (("Goal" :in-theory (enable assumptions-that-classes-are-uninitialized))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defforall-simple method-designator-stringp)
(verify-guards all-method-designator-stringp)

(defforall-simple alistp)
(verify-guards all-alistp)

(defun lookup-eq-in-all (key alists)
  (declare (xargs :guard (and (symbolp key)
                              (all-alistp alists))))
  (if (atom alists)
      nil
    (cons (lookup-eq key (first alists))
          (lookup-eq-in-all key (rest alists)))))

;; Used by Axe
(defthm natp-of-call-stack-size
  (natp (jvm::call-stack-size jvm::stack)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;a variant of step that we always open
(defun jvm::step-always-open (jvm::th s)
  (declare (xargs :guard (and (jvm::thread-designatorp jvm::th)
                              (jvm::jvm-statep s))
                  :verify-guards nil ; because of do-inst
                  ))
  (let ((jvm::inst (jvm::current-inst jvm::th s)))
    (jvm::do-inst (jvm::instruction-opcode jvm::inst)
                  jvm::inst jvm::th s)))

(defthmd step-always-open-correct
  (equal (jvm::step-always-open th s)
         (jvm::step th s))
  :hints (("Goal" :in-theory (enable jvm::step))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; For these functions, we suppress warning about ground terms
;; todo: add to this?
(defconst *no-warn-ground-functions-jvm*
  '(th
    jvm::update-nth-local
    jvm::no-locked-object
    jvm::empty-operand-stack
    jvm::push-operand ; for (jvm::push-operand '0 'nil) -- might not be needed if we always keep empty-operand-stack
    jvm::push-long
    acl2::null-ref ; todo: package
    ))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Works for terms or dag-exprs
(defun elide-make-frame-args (args)
  (declare (xargs :guard (true-listp args)))
  (list (first args)
        (second args)
        (third args)
        (fourth args)
        '':method-info-elided ;; (fifth args)
        (sixth args)))

(defun elide-dag-expr (expr)
  (declare (xargs :guard (dag-exprp expr)))
  (if (not (consp expr))
      expr ; variable
    (if (eq 'quote (car expr))
        expr ; quoted constant
      (let ((fn (ffn-symb expr))
            (dargs (dargs expr)))
        (case fn
          (jvm::make-frame `(,fn ,@(elide-make-frame-args dargs)))
          (jvm::set-classes `(,fn :elided (farg2 expr))) ; should really use darg2 here
          (jvm::initialize-one-dim-array `(,fn ,(farg1 expr) ,(farg2 expr) :elided ,(farg4 expr)))
          (t expr))))))

(defund print-dag-with-elided-method-info-aux (dag first-elementp indent)
  (declare (xargs :guard (and (weak-dagp-aux dag)
                              (booleanp first-elementp)
                              (stringp indent))))
  (if (endp dag)
      nil
    (let* ((entry (first dag))
           (nodenum (car entry))
           (expr (cdr entry))
           (elided-entry (cons nodenum (elide-dag-expr expr))))
      (progn$ (if first-elementp nil (cw "~% ~s0" indent)) ; indents one space more than the open paren
              (cw "~F0" elided-entry)
              (print-dag-with-elided-method-info-aux (rest dag) nil indent)))))

;; Prints the entire dag, including any irrelevant nodes, but elides large method-infos in make-frame calls.
;; TODO: Generalize to use the elision-spec machinery.
;; Indent is usually a string consisting of only spaces.
(defund print-dag-with-elided-method-info (dag indent)
  (declare (xargs :guard (and (weak-dagp-aux dag)
                              (stringp indent))))
  (if (quotep dag) ; todo: reflect this possibility in the name
      (cw "~x0" dag)
    (progn$ (cw "~s0(" indent)
            (print-dag-with-elided-method-info-aux dag t indent)
            (cw ")") ; recently removed a newline here
            )))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;todo: this must already exist somewhere
(defun reflect-alist (alist)
  (declare (xargs :guard (alistp alist)))
  (if (endp alist)
      nil
    (let ((entry (first alist)))
      (acons (cdr entry) (car entry) (reflect-alist (rest alist))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; An array-length-alist maps arrays (indicated by symbol names) to their types.
;; TODO: Should the keys in array-length-alist be strings?
;; TODO: Also, throw an error if an invalid key is given (the set of valid names depends on whether we have debugging info?)
(defund array-length-alistp (alist)
  (declare (xargs :guard t))
  (and (symbol-alistp alist)
       (all-natp (strip-cdrs alist))))

(defthm array-length-alistp-forward-to-alistp
  (implies (array-length-alistp alist)
           (alistp alist))
  :hints (("Goal" :in-theory (enable array-length-alistp))))

;; (defthm natp-of-cdr-of-assoc-equal-when-array-length-alistp
;;   (implies (array-length-alistp alist)
;;            (iff (natp (cdr (assoc-equal name alist)))
;;                 (assoc-equal name alist)))
;;   :hints (("Goal" :in-theory (enable array-length-alistp strip-cdrs all-natp lookup-equal assoc-equal symbol-alistp))))

(defthm natp-of-lookup-equal-when-array-length-alistp
  (implies (array-length-alistp alist)
           (iff (natp (lookup-equal name alist))
                (lookup-equal name alist)))
  :hints (("Goal" :induct (assoc-equal name alist)
           :in-theory (enable assoc-equal lookup-equal ARRAY-LENGTH-ALISTP))))

(defthmd symbol-listp-of-strip-cars-when-array-length-alistp
  (implies (array-length-alistp alist)
           (symbol-listp (strip-cars alist)))
  :hints (("Goal" :in-theory (enable array-length-alistp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Works for terms or dag-exprs
(defund maybe-elide-make-frame-args (fn args)
  (declare (xargs :guard (true-listp args)))
  (if (and (eq fn 'jvm::make-frame)
           (= 6 (len args))
           ;; for termination:
           (myquotep (fifth args))
           (consp (unquote (fifth args)))
           )
      (elide-make-frame-args args)
    args))

(local
  (defthm pseudo-term-listp-of-maybe-elide-make-frame-args
    (implies (pseudo-term-listp args)
             (pseudo-term-listp (maybe-elide-make-frame-args fn args)))
    :hints (("Goal" :in-theory (enable maybe-elide-make-frame-args)))))

(local
  (defthm len-of-maybe-elide-make-frame-args
    (equal (len (maybe-elide-make-frame-args fn args))
           (len args))
    :hints (("Goal" :in-theory (enable maybe-elide-make-frame-args)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(mutual-recursion

 (defund elide-in-jvm-term (term)
   (declare (xargs :guard (pseudo-termp term)
                   :hints (("Goal" :in-theory (enable maybe-elide-make-frame-args)))))
   (if (or (not (consp term)) ; var
           (eq 'quote (ffn-symb term)))
       term
     (let ((fn (ffn-symb term)))
       (case fn
         (jvm::make-frame
          (let* ((args (maybe-elide-make-frame-args fn (fargs term)))
                 (new-args (elide-in-jvm-terms args)))
            (cons fn new-args)))
         (jvm::set-classes
          `(jvm::set-classes :classes-elided ,(farg2 term))) ;could recur here
         (t (cons fn (elide-in-jvm-terms (fargs term))))))))

 (defund elide-in-jvm-terms (terms)
   (declare (xargs :guard (pseudo-term-listp terms)))
   (if (not (consp terms))
       nil
     (cons (elide-in-jvm-term (first terms))
           (elide-in-jvm-terms (rest terms))))))

(local (make-flag elide-in-jvm-term :hints (("Goal" :in-theory (enable maybe-elide-make-frame-args)))))

(local (defthm-flag-elide-in-jvm-term))

(local
  (defthm len-of-elide-in-jvm-terms
    (equal (len (elide-in-jvm-terms terms))
           (len terms))
    :hints (("Goal" :in-theory (enable (:i len) elide-in-jvm-terms)))))

(defthm-flag-elide-in-jvm-term
    (defthm pseudo-termp-of-elide-in-jvm-term
      (implies (pseudo-termp term)
               (pseudo-termp (elide-in-jvm-term term)))
      :flag elide-in-jvm-term)
    (defthm pseudo-term-listp-of-elide-in-jvm-terms
      (implies (pseudo-term-listp terms)
               (pseudo-term-listp (elide-in-jvm-terms terms)))
      :flag elide-in-jvm-terms)
  :hints (("Goal" :in-theory (enable elide-in-jvm-term elide-in-jvm-terms))))
