; A tool to unroll Java code
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
; Copyright (C) 2016-2020 Kestrel Technology, LLC
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2") ; todo: use JVM package

;; TODO: The JVM lifters use debugging information (which may or may not be
;; present) in the .class file, to choose names for parameters of generated
;; functions (using default names param0, param1, etc. if no debugging
;; information is present).  To prevent confusion, we could require an explicit
;; user option to allow lifting files without debugging information.  This
;; would serve as a clear reminder to users to compile with the -g flag. (But
;; then is such a check all-or-nothing, or might some methods have the
;; information and others not have it?).

(include-book "unroller-common")
(include-book "nice-output-indicators")
(include-book "kestrel/utilities/redundancy" :dir :system)
(include-book "kestrel/utilities/defmacrodoc" :dir :system)
(include-book "kestrel/utilities/check-boolean" :dir :system)
(include-book "kestrel/utilities/rational-printing" :dir :system)
(include-book "kestrel/lists-light/contains-anyp-eq" :dir :system)
(include-book "std/system/untranslate-dollar" :dir :system)
(include-book "../make-term-into-dag-basic")
(include-book "rewriter")
(include-book "../make-evaluator") ; for make-acons-nest, todo
(include-book "../supporting-functions")
;(include-book "../rewriter") ; for simp-dag
(include-book "../evaluator-support")
(include-book "../prune-dag-approximately") ;brings in rewriter-basic
(include-book "../prune-dag-precisely") ;brings in rewriter-basic
(include-book "../dag-info")
(include-book "kestrel/strings-light/strings-starting-with" :dir :system)
(include-book "kestrel/terms-light/termp-simple" :dir :system)
(local (include-book "kestrel/utilities/acl2-count" :dir :system))
(local (include-book "kestrel/typed-lists-light/pseudo-term-listp" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))

(local (in-theory (enable symbolp-of-lookup-equal-when-param-slot-to-name-alistp)))

(local (in-theory (disable min acl2-count ;for speed
                           w
                           state-p1-forward
                           state-p-implies-and-forward-to-state-p1
                           pseudo-term-listp)))

(defttag invariant-risk)
(set-register-invariant-risk nil) ;potentially dangerous but needed for execution speed

(defconst *incomplete-run-fns*
  '(run-until-return-from-stack-height
    jvm::run-n-steps
    jvm::do-inst))

;; Returns a boolean
(defund dag-ok-after-symbolic-executionp (dag assumptions error-on-incomplete-runsp state)
  (declare (xargs :guard (and (pseudo-dagp dag)
                              (true-listp assumptions)
                              (booleanp error-on-incomplete-runsp))
                  :stobjs state))
  (let ((dag-fns (dag-fns dag)))
    (if (or (acl2::contains-anyp-eq *incomplete-run-fns* dag-fns) ;todo: pass in a set of functions to look for?
            (member-eq 'jvm::error-state dag-fns))
        (progn$ (if (dag-or-quotep-size-less-thanp! dag 10000)
                    (progn$ (cw "(Result Term:~%")
                            (cw "~X01" (untranslate$ (dag2term dag) nil state) nil)
                            (cw ")~%"))
                  (cw "(Result DAG: ~x0)~%" dag))
                (cw "(Assumptions were: ~x0)~%" assumptions)
                (and error-on-incomplete-runsp
                     ;; todo: pass in ctx:
                     (er hard? 'unroll-java-code-fn "ERROR: Symbolic simulation did not seem to finish (see DAG and assumptions above).")))
      t)))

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
 (defund elide-method-info-in-term (term)
   (declare (xargs :guard (pseudo-termp term)
                   :hints (("Goal" :in-theory (enable maybe-elide-make-frame-args)))))
   (if (or (not (consp term)) ; var
           (eq 'quote (ffn-symb term)))
       term
     (let* ((fn (ffn-symb term))
            (args (maybe-elide-make-frame-args fn (fargs term)))
            (new-args (elide-method-info-in-terms args)))
       (cons fn new-args))))
 (defund elide-method-info-in-terms (terms)
   (declare (xargs :guard (pseudo-term-listp terms)))
   (if (not (consp terms))
       nil
     (cons (elide-method-info-in-term (first terms))
           (elide-method-info-in-terms (rest terms))))))

(local (make-flag elide-method-info-in-term :hints (("Goal" :in-theory (enable maybe-elide-make-frame-args)))))

(local (defthm-flag-elide-method-info-in-term))

(local
  (defthm len-of-elide-method-info-in-terms
    (equal (len (elide-method-info-in-terms terms))
           (len terms))
    :hints (("Goal" :in-theory (enable (:i len) elide-method-info-in-terms)))))

(local
  (defthm-flag-elide-method-info-in-term
    (defthm pseudo-termp-of-elide-method-info-in-term
      (implies (pseudo-termp term)
               (pseudo-termp (elide-method-info-in-term term)))
      :flag elide-method-info-in-term)
    (defthm pseudo-term-listp-of-elide-method-info-in-terms
      (implies (pseudo-term-listp terms)
               (pseudo-term-listp (elide-method-info-in-terms terms)))
      :flag elide-method-info-in-terms)
    :hints (("Goal" :in-theory (enable elide-method-info-in-term elide-method-info-in-terms)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; (defund print-dag-array-with-elided-method-info-aux (nodenum dag-array-name dag-array first-elementp)
;;   (declare (xargs :guard (and (integerp nodenum)
;;                               (<= -1 nodenum)
;;                               (pseudo-dag-arrayp dag-array-name dag-array (+ 1 nodenum)))
;;                   :measure (+ 1 (nfix (+ 1 nodenum)))
;; ;                  :guard-hints (("Goal" :in-theory (enable array1p-rewrite)))
;;                   :split-types t)
;;            (type integer nodenum))
;;   (if (or (< nodenum 0)
;;           (not (mbt (integerp nodenum))))
;;       nil
;;     (let* ((expr (aref1 dag-array-name dag-array nodenum))
;;            (expr (or (not (consp expr))
;;                      (eq 'quote (ffn-symb expr)))
;;                  expr
;;                  (let ((fn (ffn-symb expr)))
;;                    (cons fn (maybe-elide-make-frame-args fn (cdr expr))))))
;;       (progn$ (if (not first-elementp) (cw "~% ") nil)
;;               (cw "~F0" (cons nodenum expr)) ;; TODO: Avoid this cons?
;;               (print-dag-array-with-elided-method-info-aux (+ -1 nodenum)
;;                                        dag-array-name
;;                                        dag-array
;;                                        nil)))))

;; ;; Print the entire dag, from NODENUM down to 0, including nodes not supporting NODENUM, if any.
;; (defund print-dag-array-with-elided-method-info (nodenum dag-array-name dag-array)
;;   (declare (xargs :guard (and (integerp nodenum)
;;                               (<= -1 nodenum)
;;                               (pseudo-dag-arrayp dag-array-name dag-array (+ 1 nodenum)))))
;;   (progn$ (cw "(")
;;           (print-dag-array-with-elided-method-info-aux nodenum dag-array-name dag-array t)
;;           (cw ")~%")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defthm count-hits-argp-when-booleanp
  (implies (booleanp x)
           (count-hits-argp x))
  :hints (("Goal" :in-theory (enable count-hits-argp booleanp))))

(defthm not-quotep-forward-to-not-myquotep
  (implies (not (quotep x))
           (not (myquotep x)))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable myquotep))))

(local (include-book "kestrel/typed-lists-light/symbol-listp" :dir :system))

(local
  (defthm min-helper
    (<= (min x y) x)
    :hints (("Goal" :in-theory (enable min)))))

;; Repeatedly rewrite DAG to perform symbolic execution.  Perform
;; STEP-INCREMENT steps at a time, until the run finishes, STEPS-LEFT is
;; reduced to 0, or a loop or unsupported instruction is detected.  Returns (mv
;; erp result-dag-or-quotep hits state).
;; See also the similar function in books/kestrel/axe/x86/unroll-x86-code.
(defund repeatedly-run (dag
                        steps-left
                        step-increment
                        rule-alists
                        assumptions
                        normalize-xors
                        rules-to-monitor
                        ;;use-internal-contextsp
                        count-hits
                        hits
                        print
                        print-interval
                        memoizep
                        prune-precise
                        prune-approx ; currently pruning is too slow for proofs like DES
                        total-steps
                        state)
  (declare (xargs :guard (and (pseudo-dagp dag)
                              (natp steps-left)
                              (step-incrementp step-increment)
                              (rule-alistsp rule-alists)
                              (pseudo-term-listp assumptions)
                              (booleanp normalize-xors)
                              (symbol-listp rules-to-monitor)
                              (count-hits-argp count-hits)
                              (hitsp hits)
;                              (booleanp use-internal-contextsp)
                              (print-levelp print)
                              (booleanp memoizep)
                              (prune-precise-optionp prune-precise)
                              (prune-approx-optionp prune-approx)
                              (natp total-steps))
                  :measure (nfix steps-left)
                  :stobjs state
                  :guard-hints (("Goal" :in-theory (e/d (true-listp-when-symbol-listp-rewrite-unlimited)
                                                        (myquotep ;looped
                                                         quotep
                                                         ;min
                                                         )))))
           (irrelevant print-interval) ; todo
           )
  (if (or (zp steps-left)
          (not (mbt (and (step-incrementp step-increment)
                         (natp total-steps)))))
      (mv (erp-nil) dag hits state)
    (b* ((this-step-increment (this-step-increment step-increment total-steps))
         (steps-for-this-iteration (min steps-left this-step-increment))
         (limits `((step-state-with-pc-and-call-stack-height-becomes-step-axe . ,steps-for-this-iteration)
                   (run-until-return-from-stack-height-opener-fast-axe . ,steps-for-this-iteration)))
         ;; Remember the old DAG, so we can see if anything changed:
         (old-dag dag)
         ;; ((mv erp dag-or-quotep state)
         ;;  (simp-dag dag
         ;;            :assumptions assumptions
         ;;            :rule-alists rule-alists
         ;;            :use-internal-contextsp t ;new!
         ;;            :print (reduce-print-level print)         ;(if monitored-rules t nil)
         ;;            :print-interval print-interval
         ;;            :monitor rules-to-monitor
         ;;            :normalize-xors normalize-xors
         ;;            :memoizep memoizep
         ;;            ;;:exhaustivep (if chunkedp t nil)
         ;;            ;; todo: do we need both of these?:
         ;;            :limits limits
         ;;            :check-inputs nil))
         ((mv erp dag-or-quotep
              & ;limits
              hits-this-time)
          (acl2::simplify-dag-with-rule-alists-jvm dag
                                                   assumptions
                                                   rule-alists
                                                   nil ; interpreted-function-alist
                                                   (acl2::known-booleans (w state))
                                                   normalize-xors
                                                   limits
                                                   (empty-hits) ; todo: put this after count-hits?
                                                   memoizep
                                                   count-hits
                                                   (reduce-print-level print)
                                                   rules-to-monitor
                                                   *no-warn-ground-functions-jvm*
                                                   ;; fns-to-elide:
                                                   '(program-at
                                                     ;; jvm::make-frame ; todo uncomment but just elide the method-info part?
                                                     ;; jvm::set-classes ; would this help?
                                                     )))
         ((when erp) (mv erp dag hits state))
         (hits (combine-hits hits hits-this-time))
         ((when (quotep dag-or-quotep))
          (cw "Note: The run produced the constant ~x0.~%" dag-or-quotep)
          (mv (erp-nil) dag-or-quotep hits state))
         (dag dag-or-quotep) ; renames it, since we know it's not a quotep
         (dag-before-pruning dag) ; remember this for comparison below
         ;; todo: which kind(s) of pruning should we use?  this is our chance to apply STP to prune away impossible branches.
         ((mv erp dag-or-quotep state)
          (maybe-prune-dag-approximately prune-approx dag assumptions *no-warn-ground-functions-jvm* print
                                         60000 ; todo: pass in
                                         state))
         ((when erp) (mv erp dag hits state))
         ((when (quotep dag-or-quotep))
          (cw "Note: The run produced the constant ~x0.~%" dag-or-quotep)
          (mv (erp-nil) dag-or-quotep hits state))
         (dag dag-or-quotep) ; renames it, since we know it's not a quotep
         ((mv erp dag-or-quotep state) (maybe-prune-dag-precisely prune-precise
                                                                  dag
                                                                  assumptions
                                                                  nil ; todo: use some rules?
                                                                  :none ; todo: pass a rule-alist here?
                                                                  nil ; todo?
                                                                  nil
                                                                  t ; call-stp
                                                                  *no-warn-ground-functions-jvm*
                                                                  print
                                                                  state))
         ((when erp) (mv erp dag hits state))
         ((when (quotep dag-or-quotep))
          (cw "Note: The run produced the constant ~x0.~%" dag-or-quotep)
          (mv (erp-nil) dag-or-quotep hits state))
         (dag dag-or-quotep) ; renames it, since we know it's not a quotep
         (dag-fns (dag-fns dag)) ; todo: optimize to not create the whole list
         (run-completedp (not (acl2::contains-anyp-eq *incomplete-run-fns* dag-fns))))
      (if run-completedp
          (if (equal dag dag-before-pruning)
              ;; Pruning did nothing, so we don't need to simplify again:
              (prog2$ (cw "Note: The run has completed.~%")
                      (mv (erp-nil) dag hits state))
            ;; Pruning did something, so we might be able to simplify more (e.g., if a myif branch got pruned away and now a remaining myif can become a bvif):
            ;; We could make this final simplification optional.
            (b* ((- (cw "Note: The run has completed. Doing final simplification.~%"))
                 ((mv erp dag-or-quotep
                      & ;limits
                      hits-this-time)
                  (acl2::simplify-dag-with-rule-alists-jvm dag
                                                           assumptions
                                                           rule-alists ; todo exclude the symbolic execution rules since the run is done?
                                                           nil ; interpreted-function-alist
                                                           (acl2::known-booleans (w state))
                                                           normalize-xors
                                                           limits
                                                           (empty-hits)
                                                           memoizep
                                                           count-hits
                                                           (reduce-print-level print)
                                                           rules-to-monitor
                                                           *no-warn-ground-functions-jvm*
                                                           '(program-at) ; fns-to-elide
                                                           ))
                 ((when erp) (mv erp dag hits state))
                 (hits (combine-hits hits hits-this-time)))
              (mv (erp-nil) dag-or-quotep hits state)))
        (if nil ;todo: (member-eq 'x86isa::x86-step-unimplemented dag-fns) ;; stop if we hit an unimplemented instruction (todo: update this for JVM)
            (prog2$ (cw "WARNING: UNIMPLEMENTED INSTRUCTION.~%")
                    (mv (erp-nil) dag hits state))
          (b* (((mv erp equivalentp)
                (equivalent-dagsp2 dag old-dag))
               ((when erp) (mv erp dag hits state))
               ((when equivalentp)
                (cw "Note: Stopping the run because nothing changed.~%")
                (and print
                     (prog2$ (cw "(DAG:~%")
                             (cw "~X01)" dag nil)))
                (mv (erp-nil) dag hits state))
               (total-steps (+ steps-for-this-iteration total-steps))
               (- (and print
                       (if (eq :brief print)
                           (cw "(~x0 steps done.):~%" total-steps)
                         ;; Print as a term unless it would be huge:
                         (if (dag-or-quotep-size-less-thanp! dag 1000)
                             (progn$ (cw "(Term after ~x0 steps:~%" total-steps)
                                     (cw "~X01" (untranslate$ (elide-method-info-in-term (dag2term dag)) nil state) nil)
                                     (cw ")~%"))
                           (progn$ (cw "(DAG after ~x0 steps:~%" total-steps)
                                   (print-dag-with-elided-method-info dag "") ; todo: use the indent?
                                   (cw ")~%")))))))
            (repeatedly-run dag
                            (- steps-left steps-for-this-iteration)
                            step-increment rule-alists assumptions normalize-xors rules-to-monitor ; use-internal-contextsp
                            count-hits
                            hits
                            print
                            print-interval
                            memoizep
                            prune-precise
                            prune-approx
                            total-steps
                            state)))))))

(local
  (defthm pseudo-dagp-of-mv-nth-1-of-repeatedly-run
    (implies (and (pseudo-dagp dag)
                  (natp steps-left)
                  (step-incrementp step-increment)
                  (rule-alistsp rule-alists)
                  (pseudo-term-listp assumptions)
                  (booleanp normalize-xors)
                  (symbol-listp rules-to-monitor)
;                              (booleanp use-internal-contextsp)
                  (print-levelp print)
                  (booleanp memoizep)
                  ;; (prune-precise-optionp prune-precise)
                  ;; (prune-approx-optionp prune-approx)
                  (natp total-steps))
             (equal (pseudo-dagp (mv-nth 1 (repeatedly-run dag steps-left step-increment rule-alists assumptions normalize-xors rules-to-monitor count-hits hits print print-interval memoizep prune-precise prune-approx total-steps state)))
                    (not (quotep (mv-nth 1 (repeatedly-run dag steps-left step-increment rule-alists assumptions normalize-xors rules-to-monitor count-hits hits print print-interval memoizep prune-precise prune-approx total-steps state))))))
    :hints (("Goal" :induct t
             :in-theory (e/d (repeatedly-run)
                             (myquotep ; todo: loop with SIMPLIFY-DAG-WITH-RULE-ALISTS-JVM-RETURN-TYPE1-COROLLARY2
                              quotep
                              min))))))

(local
  (defthm w-of-mv-nth-3-of-repeatedly-run
    (equal (w (mv-nth 3 (repeatedly-run dag steps-left step-increment rule-alists assumptions normalize-xors rules-to-monitor count-hits hits print print-interval memoizep prune-precise prune-approx total-steps state)))
           (w state))
    :hints (("Goal" :in-theory (enable repeatedly-run)))))

(local
  (defthm hitsp-of-mv-nth-2-of-repeatedly-run
    (implies (and (pseudo-dagp dag)
                  (natp steps-left)
                  (step-incrementp step-increment)
                  (rule-alistsp rule-alists)
                  (pseudo-term-listp assumptions)
                  (booleanp normalize-xors)
                  (symbol-listp rules-to-monitor)
                  (count-hits-argp count-hits)
                  (hitsp hits)
;                              (booleanp use-internal-contextsp)
                  (print-levelp print)
                  (booleanp memoizep)
                  (prune-precise-optionp prune-precise)
                  (prune-approx-optionp prune-approx)
                  (natp total-steps))
             (hitsp (mv-nth 2 (repeatedly-run dag steps-left step-increment rule-alists assumptions normalize-xors rules-to-monitor count-hits hits print print-interval memoizep prune-precise prune-approx total-steps state))))
    :hints (("Goal" :in-theory (e/d (repeatedly-run) (simplify-dag-with-rule-alists-jvm-return-type-corollary-2 ; todo: loop
                                                      ))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;


(local
  (in-theory (disable unroll-java-code-rules (:e unroll-java-code-rules)
                      natp
                      nat-listp
                      alistp
                      strip-cars
                      symbol-alistp
                      make-param-slot-to-name-alist
                      make-param-slot-to-name-alist-aux
                      jvm::all-keys-bound-to-method-infosp
                      build-run-term-for-method2
                      build-make-state-for-method
                      jvm::method-staticp
                      jvm::method-namep
                      method-designator-stringp
                      no-duplicatesp-equal ; why?
                      strip-cars-when-not-consp
                      assoc-equal-when-member-equal-of-strip-cars
                      subsetp-equal
                      ;; ilks-plist-worldp-forward-to-plist-worldp
                      default-car
                      default-cdr
                      ;; pseudo-term-listp
                      state-p
                      )))

(local (in-theory (enable symbol-listp-of-strip-cars-when-array-length-alistp
                          lookup-equal-when-class-table-alistp-iff
                          symbol-listp-of-strip-cdrs-when-param-slot-to-name-alistp
                          alistp-when-param-slot-to-name-alistp)))

(local
  (defthm eqlable-listp-when-symbol-listp
    (implies (symbol-listp x)
             (eqlable-listp x))))

;; This is separate to avoid causing case splits in the slow guard proof for unroll-java-code-core.
(defund classes-to-assume-initialized-optionp (classes-to-assume-initialized)
  (declare (xargs :guard t))
  (or (eq :basic classes-to-assume-initialized)
      (eq :system classes-to-assume-initialized)
      (eq :all classes-to-assume-initialized)
      (jvm::class-name-listp classes-to-assume-initialized)))

(local
  (defthm string-listp-when-class-name-listp
    (implies (jvm::class-name-listp names)
             (string-listp names))
    :hints (("Goal" :in-theory (enable jvm::class-name-listp)))))

(local
  (defthmd class-name-listp-becomes-string-listp
    (equal (jvm::class-name-listp names)
           (string-listp names))
    :hints (("Goal" :in-theory (enable jvm::class-name-listp string-listp)))))

;; This is separate to avoid causing case splits in the slow guard proof for unroll-java-code-core.
(defund choose-classes-to-assume-initialized (classes-to-assume-initialized class-alist)
  (declare (xargs :guard (and (classes-to-assume-initialized-optionp classes-to-assume-initialized)
                              (class-table-alistp class-alist))))
  (if (eq :basic classes-to-assume-initialized)
      '("java.lang.Object" "java.lang.System"  "java.lang.Math" "java.lang.Float") ; might need to expand this later
    (if (eq :all classes-to-assume-initialized)
        (strip-cars class-alist)
      (if (eq :system classes-to-assume-initialized)
          (append (strings-starting-with "java.lang." (strip-cars class-alist))
                  (strings-starting-with "java.util." (strip-cars class-alist))
                  (strings-starting-with "java.io." (strip-cars class-alist)))
        ;; must be an explicit list of class names:
        classes-to-assume-initialized))))

(defthm class-name-listp-of-choose-classes-to-assume-initialized
  (implies (and (classes-to-assume-initialized-optionp classes-to-assume-initialized)
                (class-table-alistp class-alist))
           (jvm::class-name-listp (choose-classes-to-assume-initialized classes-to-assume-initialized class-alist)))
  :hints (("Goal" :in-theory (enable choose-classes-to-assume-initialized class-name-listp-becomes-string-listp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; is this defined elsewhere too?
(defund steps-optionp (steps)
  (declare (xargs :guard t))
  (or (eq :auto steps)
      (natp steps)))

(defund branches-optionp (branches)
  (declare (xargs :guard t))
  (or (eq :smart branches)
      (eq :split branches)))

(defund choose-symbolic-execution-rules (steps branches)
  (declare (xargs :guard (and (steps-optionp steps)
                              (branches-optionp branches))))
  (if (eq :auto steps)
      (if (eq branches :smart)
          (run-until-return-from-stack-height-rules-smart)
        (if (eq branches :split)
            (run-until-return-from-stack-height-rules-split)
          (er hard? 'unroll-java-code-fn "Illegal value for :branches: ~x0.  Must be :smart or :split." branches)))
    (symbolic-execution-rules-for-run-n-steps) ;todo: add a :smart analogue of this rule set
    ))

(defthm symbol-listp-of-choose-symbolic-execution-rules
  (symbol-listp (choose-symbolic-execution-rules steps branches))
  :hints (("Goal" :in-theory (enable choose-symbolic-execution-rules))))

;; Returns (mv erp rule-alists).
;; Having this separate speeds up the guard proof below
(defund rule-alists-for-unroll (rule-alists symbolic-execution-rules wrld)
  (declare (xargs :guard (and (rule-alistsp rule-alists)
                              (symbol-listp symbolic-execution-rules)
                              (plist-worldp wrld))))
  (if rule-alists ; use the user-supplied rule-alists, if any
      ;; todo:  should we at least include the symbolic-execution-rules?
      (mv (erp-nil) rule-alists)
    ;; by default, we use 1 rule-alist:
    ;; todo: pre-compute each possibility here (but what about priorities?)
    (b* (((mv erp rule-alist)
          (make-rule-alist (append (unroll-java-code-rules)
                                   symbolic-execution-rules)
                           wrld))
         ((when erp) (mv erp nil)))
      (mv (erp-nil) (list rule-alist)))))

(defthm rule-alistsp-of-mv-nth-1-of-rule-alists-for-unroll
  (implies (and (not (mv-nth 0 (rule-alists-for-unroll rule-alists symbolic-execution-rules wrld)))
                (rule-alistsp rule-alists)
                (symbol-listp symbolic-execution-rules)
                (plist-worldp wrld))
           (rule-alistsp (mv-nth 1 (rule-alists-for-unroll rule-alists symbolic-execution-rules wrld))))
  :hints (("Goal" :in-theory (e/d (rule-alists-for-unroll symbol-listp-of-unroll-java-code-rules)
                                  (append-of-cons-arg1 ; todo: bad
                                   )))))

;; Returns (mv erp dag all-assumptions term-to-run-with-output-extractor parameter-names state).
;; Consider
;; (set-inhibit-output-lst '(proof-tree event))
;;when working with this function.
;; Somewhat slow guard proof
;; This is also called in tester.lisp.
;; Chunked execution can be necessary to make use of overarching if-conditions. For example, we may have a test that ensures that a later loop terminates.
(defund unroll-java-code-core (method-designator-string
                                nice-output-indicator
                                array-length-alist
                                extra-rules  ;to add to default set
                                remove-rules ;to remove from default set
                                extra-assumption-rules
                                rule-alists
                                monitored-rules
                                user-assumptions
                                normalize-xors
                                classes-to-assume-initialized
                                ignore-exceptions
                                ignore-errors
                                count-hits
                                print
                                print-interval
                                memoizep
                                vars-for-array-elements
                                prune-precise
                                prune-approx ; todo: separate options for pruning during a run (can be slow) vs at the end?
                                call-stp ;t, nil, or a max-conflicts
                                steps
                                branches
                                param-names ; may be :auto
                                chunkedp ;whether to divide the execution into chunks of steps (can help use early tests as assumptions when lifting later code?)
                                error-on-incomplete-runsp ;whether to throw a hard error (may be nil if further pruning can be done in the caller)
                                assume-object-params-non-null
                                class-alist
                                state)
  (declare (xargs :guard (and (method-designator-stringp method-designator-string)
                              (nice-output-indicatorp nice-output-indicator)
                              (array-length-alistp array-length-alist)
                              (symbol-listp extra-rules)
                              (symbol-listp remove-rules)
                              (symbol-listp extra-assumption-rules)
                              (rule-alistsp rule-alists)
                              (symbol-listp monitored-rules)
                              (pseudo-term-listp user-assumptions)
                              (booleanp normalize-xors)
                              (classes-to-assume-initialized-optionp classes-to-assume-initialized)
                              (booleanp ignore-exceptions)
                              (booleanp ignore-errors)
                              (count-hits-argp count-hits)
                              (print-levelp print)
                              ;; print-interval -- drop?
                              (booleanp memoizep)
                              (member-eq vars-for-array-elements '(t nil :bits))
                              (prune-precise-optionp prune-precise)
                              (prune-approx-optionp prune-approx)
                              (call-stp-optionp call-stp)
                              (steps-optionp steps)
                              (branches-optionp branches)
                              (or (eq :auto param-names)
                                  (symbol-listp param-names)) ;todo: check for dups and keywords and case clashes
                              (booleanp chunkedp)
                              (booleanp error-on-incomplete-runsp)
                              (booleanp assume-object-params-non-null)
                              (class-table-alistp class-alist) ; rename
                              (plist-worldp-with-formals (w state))
                              )
                  :stobjs state
                  :guard-hints (("Goal" :in-theory (e/d (symbol-listp-of-unroll-java-code-rules
                                                         steps-optionp ; todo
                                                         true-listp-when-pseudo-term-listp-2)
                                                        (quotep
                                                         myquotep
                                                         integerp-of-nth-when-all-natp))))))
  (b* ((method-class (extract-method-class method-designator-string))
       (method-name (extract-method-name method-designator-string))
       (method-descriptor (extract-method-descriptor method-designator-string)) ;todo: should this be called a descriptor?
       ((when (not (jvm::method-descriptorp method-descriptor)))
        (mv :bad-descriptor nil nil nil nil state))
       ;; TODO: If only one method with that name, just put in its descriptor
       ((when (equal method-descriptor ""))
        (mv t
            (er hard? 'unroll-java-code-fn "Method descriptor is missing in ~x0." method-designator-string)
            nil nil nil
            state))
       ((when (not (assoc-equal method-class class-alist)))
        (mv t
            (er hard? 'unroll-java-code-fn "Class ~x0 not found." method-class)
            nil nil nil
            state))
       (class-info (lookup-equal method-class class-alist))
       ((when (not (jvm::class-infop0 class-info))) ; drop?
        (mv :bad-class-info nil nil nil nil state))
       (method-info-alist (jvm::class-decl-methods class-info))
       (method-id (cons method-name method-descriptor))
       ((when (not (assoc-equal method-id method-info-alist)))
        (mv t
            (er hard? 'unroll-java-code-fn "Method ~x0 not found." method-id)
            nil nil nil
            state))
       (method-info (lookup-equal method-id method-info-alist))
       ((when (not (jvm::method-infop method-info)))
        (mv :bad-method-info nil nil nil nil state))
       (param-slot-to-name-alist (make-param-slot-to-name-alist method-info param-names))
       (parameter-names (strip-cdrs param-slot-to-name-alist)) ; the actual names used
       (class-table-term (make-class-table-term-compact class-alist 'initial-class-table))
       (locals-term 'locals)
       (initial-heap-term 'initial-heap)
       (initial-intern-table-term 'initial-intern-table)
       ;; TODO: Not quite right.  Need to allow the byte- or bit-blasted array var names (todo: what about clashes between those and the other param names?):
       ;; (assumption-vars (free-vars-in-terms user-assumptions))
       ;; (allowed-assumption-vars (append parameter-names
       ;;                                  '(locals initial-heap initial-static-field-map and initial-intern-table)))
       ;; ((when (not (subsetp-eq assumption-vars allowed-assumption-vars)))
       ;;  (er hard? 'unroll-java-code-core "Disallowed variables in assumptions, ~x0.  The only allowed vars are ~x1." user-assumptions allowed-assumption-vars)
       ;;  (mv :bad-assumption-vars nil nil nil nil state))
       (user-assumptions (desugar-calls-of-contents-in-terms user-assumptions initial-heap-term))
       ;; todo: have this return all the var names created for array components/bits:
       (parameter-assumptions (parameter-assumptions method-info array-length-alist locals-term initial-heap-term
                                                     vars-for-array-elements
                                                     param-slot-to-name-alist
                                                     method-designator-string
                                                     assume-object-params-non-null))
       (all-assumptions (append `((jvm::heapp ,initial-heap-term) ;assume the heap is well-formed
                                  (jvm::intern-tablep ,initial-intern-table-term) ;assume the intern-table is well-formed
                                  )
                                user-assumptions
                                parameter-assumptions))
       (- (and print (cw "(Parameter names are: ~x0.)~%" parameter-names)))
       ((when (not (no-duplicatesp parameter-names)))
        (mv t
            (er hard? 'unroll-java-code-fn "We don't yet support lifting methods with parameter names that differ only in case, but method ~x0 has params ~x1." method-name parameter-names)
            nil nil nil
            state))
       ((when (not (subsetp-eq (strip-cars array-length-alist) parameter-names)))
        (mv t
            (er hard? 'unroll-java-code-fn "Bad :array-length-alist: ~x0.  Should only mention params ~x1.  Note that param names may depend on whether debugging info is present in the .class file." array-length-alist parameter-names)
            nil nil nil
            state))
       (- (and print (cw "(Parameter assumptions: ~x0.)~%" parameter-assumptions)))
       (classes-to-assume-initialized (choose-classes-to-assume-initialized classes-to-assume-initialized class-alist))
       (- (and print (cw "(Assuming the following classes are initialized: ~x0.)~%" classes-to-assume-initialized)))

       ;; TODO: The term generated here could be improved by using a let:
       (term-to-run (if (eq :auto steps)
                        (build-run-term-for-method2
                          method-name
                          method-descriptor
                          method-info
                          locals-term
                          method-class
                          initial-heap-term
                          class-table-term
                          'initial-static-field-map
                          ;;fixme currently cheating since java.lang.Object's <clinit> method calls registerNatives, and java.lang.System makes more calls we don't handle:
                          ;;also for now, i guess we are nailing this down so as not to have to split cases depending on which classes have been initialized:
                          (enquote classes-to-assume-initialized)
                          initial-intern-table-term)
                      (build-run-n-steps-term-for-method
                        steps
                        method-name
                        method-descriptor
                        method-info
                        locals-term
                        method-class
                        initial-heap-term
                        class-table-term
                        'initial-static-field-map
                        ;;fixme currently cheating since java.lang.Object's <clinit> method calls registerNatives, and java.lang.System makes more calls we don't handle:
                        ;;also for now, i guess we are nailing this down so as not to have to split cases depending on which classes have been initialized:
                        (enquote classes-to-assume-initialized)
                        'initial-intern-table)))
       (return-type (lookup-eq :return-type method-info))
       ((when (not (or (eq :void return-type)
                       (jvm::typep return-type))))
        (mv :bad-return-type nil nil nil nil state))
       (parameter-types (lookup-eq :parameter-types method-info))
       ;; Handle an output-indicator of :rv or a param-name:
       (simple-output-indicator (desugar-nice-output-indicator nice-output-indicator param-slot-to-name-alist parameter-types return-type))
       ((when (not simple-output-indicator))
        (mv :failed-to-resolve-output-indicator nil nil nil nil state))
       ;;todo: can we call output-extraction-term here?
       (term-to-run-with-output-extractor (wrap-term-with-output-extractor simple-output-indicator ;return-type
                                                                           locals-term term-to-run class-alist))
       ;; Decide which symbolic execution rules to use:
       (symbolic-execution-rules (choose-symbolic-execution-rules steps branches))

       ;; Make the rule-alists:
       ((mv erp rule-alists)
        (rule-alists-for-unroll rule-alists symbolic-execution-rules (w state)))
       ((when erp) (mv erp nil nil nil nil state))
       ;; maybe add some rules (can't call add-to-rule-alists because these are not theorems in the world):
       (rule-alists (extend-rule-alists2 ;; Maybe include the ignore-XXX rules:
                      (append (and ignore-exceptions *ignore-exception-axe-rule-set*)
                              (and ignore-errors *ignore-error-state-axe-rule-set*))
                      rule-alists
                      (w state)))
       ;; Include any :extra-rules given:
       ((mv erp rule-alists) (add-to-rule-alists extra-rules rule-alists (w state)))
       ((when erp) (mv erp nil nil nil nil state))
       ;; Exclude any :remove-rules given:
       (rule-alists (remove-from-rule-alists remove-rules rule-alists))

       ;; Simplify the assumptions using themselves (example: an automatic
       ;; assumption replaces an array's contents with a var, and a user
       ;; assumption replaces that var with another term):
       (assumption-rule-alists rule-alists) ; todo: allow overriding
       (assumption-rule-alists ; todo: also add support for remove-assumption-rules
         ;; why are we removing this?:
         (remove-from-rule-alists '(unsigned-byte-p-when-array-refp) assumption-rule-alists) ; could use separate rules for this assumption simplification
         )
       ((mv erp assumption-rule-alists)
        (add-to-rule-alists extra-assumption-rules assumption-rule-alists (w state)))
       ((when erp) (mv erp nil nil nil nil state))
       ;; todo: perhaps remove this:
       ((when (not (term-listp-simple all-assumptions (w state))))
        (er hard? 'unroll-java-code-core "Non-term(s) found among the assumptions, ~X01." all-assumptions nil)
        (mv :non-term-assumption nil nil nil nil state))
       ((mv erp all-assumptions &)
        (acl2::simplify-conjunction-with-rule-alists-basic ;simplify-terms-repeatedly
          all-assumptions
          assumption-rule-alists
          (acl2::known-booleans (w state))
          (rewrite-objective-strengthen)
          nil ; rules-to-monitor ; do we want to monitor here?  What if some rules are not included?
          nil ; no-warn-ground-functions
          nil ; don't memoize (avoids time spent making empty-memoizations)
          count-hits
          (empty-hits)
          t   ; todo: warn just once
          ))
       ((when erp) (mv erp nil nil nil nil state))
       (- (and (print-level-at-least-tp print)
               (cw "(Simplified assumptions:~%~X01)" all-assumptions nil)))

       ;; Convert the term into a dag for passing to repeatedly-run:
       ((mv erp dag-to-simulate) (make-term-into-dag-basic term-to-run-with-output-extractor nil))
       ((when erp) (mv erp nil nil nil nil state))
       ((when (quotep dag-to-simulate)) ; todo: return it?
        (mv :unexpected-quotep nil nil nil nil state))
       (step-limit 1000000)
       (step-increment (if chunkedp 100 1000000)) ; todo: let the chunk size be configurable
       ((mv erp dag hits state)
        (repeatedly-run dag-to-simulate
                        step-limit
                        step-increment
                        rule-alists
                        all-assumptions
                        normalize-xors
                        monitored-rules
                        count-hits
                        (empty-hits)
                        print
                        print-interval
                        memoizep
                        prune-precise
                        prune-approx
                        0
                        state))
       ((when erp)
        (er hard? 'unroll-java-code-fn "Error in unrolling.")
        (mv erp nil nil nil nil state))
       (- (maybe-print-hits hits))
       ((when (quotep dag)) ; todo: test this case
        (mv (erp-nil) dag all-assumptions term-to-run-with-output-extractor parameter-names state))

       ;; TODO: Analyze and count good and bad branches here.

       ;;; Prune irrelevant branches, if instructed:
       ;; TODO: Consider calling prune-dag-approximately here:
       ;; TODO: Consider making this final pruning a separate option
       ;; TODO: Consider only pruning top-level IFs, not IFs in state components
       ((mv erp dag state)
        (maybe-prune-dag-precisely prune-precise
                                   dag
                                   all-assumptions ;are they all needed?
                                   :none ; we give a rule-alist instead
                                   (first rule-alists) ;what should we use here?
                                   nil ; interpreted-function-alist
                                   monitored-rules
                                   call-stp
                                   *no-warn-ground-functions-jvm*
                                   print
                                   state))
       ((when erp) (mv erp nil nil nil nil state))
       ((when (quotep dag)) ; todo: test this case
        (mv (erp-nil) dag all-assumptions term-to-run-with-output-extractor parameter-names state))
       ;; Check whether symbolic execution failed:
       (dag-okp (dag-ok-after-symbolic-executionp dag all-assumptions error-on-incomplete-runsp state)))
    (mv (if (and (not dag-okp)
                 error-on-incomplete-runsp)
            (erp-t)
          (erp-nil))
        dag all-assumptions term-to-run-with-output-extractor parameter-names state)))

;; Returns (mv erp event state).
;; This uses all classes currently in the global-class-alist.
(defun unroll-java-code-fn (defconst-name
                             method-indicator
                             nice-output-indicator
                             array-length-alist
                             extra-rules ;to add to default set
                             remove-rules ;to remove from default set
                             extra-assumption-rules
                             rule-alists
                             monitored-rules
                             user-assumptions
                             normalize-xors
                             classes-to-assume-initialized
                             ignore-exceptions
                             ignore-errors
                             count-hits
                             print
                             print-interval
                             memoizep
                             vars-for-array-elements
                             prune-precise
                             prune-approx
                             call-stp ;t, nil, or a max-conflicts
                             produce-theorem
                             steps
                             branches
                             param-names
                             produce-function
                             chunkedp ;whether to divide the execution into chunks of steps (can help use early tests as assumptions when lifting later code?)
                             assume-object-params-non-null
                             whole-form
                             state)
  (declare (xargs :guard (and (nice-output-indicatorp nice-output-indicator)
                              (jvm::method-indicatorp method-indicator)
                              (classes-to-assume-initialized-optionp classes-to-assume-initialized)
                              (symbol-listp extra-rules)
                              (symbol-listp remove-rules)
                              (symbol-listp extra-assumption-rules)
                              (rule-alistsp rule-alists)
                              (symbol-listp monitored-rules)
                              (array-length-alistp array-length-alist)
                              (booleanp memoizep)
                              (member-eq vars-for-array-elements '(t nil :bits))
                              (prune-precise-optionp prune-precise)
                              (prune-approx-optionp prune-approx)
                              (call-stp-optionp call-stp)
                              (booleanp produce-theorem)
                              (booleanp produce-function)
                              (or (eq :auto steps)
                                  (natp steps))
                              (branches-optionp branches)
                              (or (eq :auto param-names)
                                  (symbol-listp param-names)) ;todo: check for dups and keywords and case clashes
                              (booleanp chunkedp)
                              (booleanp assume-object-params-non-null)
                              (booleanp normalize-xors))
                  :stobjs state
                  :mode :program ; todo: because of chk-fresh-namep and fresh-namep-msg
                  ))
  (b* ((;; Check whether this call to the lifter is redundant:
        (when (command-is-redundantp whole-form state))
        (mv nil '(value-triple :redundant) state))
       ;; Record the start time:
       ((mv start-time state) (acl2::get-real-time state)) ; we use wall-clock time so that time in STP is counted
       ;; check the name that will be defined:
       ((mv erp & state) (chk-fresh-namep defconst-name 'const 'unroll-java-code (w state) state))
       ((when erp) (mv erp nil state))
       ;; Check inputs:
       ((when (and produce-theorem (not produce-function)))
        (er hard? 'unroll-java-code-fn "When :produce-theorem is t, :produce-function must also be t.")
        (mv (erp-t) nil state))
       ((mv erp user-assumptions state) (translate-terms-in-logic-mode user-assumptions 'unroll-java-code-fn state)) ;throws an error on bad input
       ((when erp) (mv erp nil state))
       ;; Adds the descriptor if omitted and unambiguous:
       (method-designator-string (jvm::elaborate-method-indicator method-indicator (jvm::global-class-alist state)))
       (class-alist (jvm::global-class-alist state))
       ((when (not (class-table-alistp class-alist)))
        (mv :bad-global-class-alist nil state))
       ;; Printed even if print is nil (seems ok):
       (- (cw "(Unrolling ~x0.~%"  method-designator-string))
       ((mv erp dag-or-quotep all-assumptions term-to-run-with-output-extractor parameter-names state)
        (unroll-java-code-core method-designator-string
                               nice-output-indicator
                               array-length-alist
                               extra-rules ;to add to default set
                               remove-rules ;to remove from default set
                               extra-assumption-rules
                               rule-alists
                               monitored-rules
                               user-assumptions
                               normalize-xors
                               classes-to-assume-initialized
                               ignore-exceptions
                               ignore-errors
                               count-hits
                               print
                               print-interval
                               memoizep
                               vars-for-array-elements
                               prune-precise
                               prune-approx
                               call-stp ;t, nil, or a max-conflicts
                               steps
                               branches
                               param-names
                               chunkedp ;whether to divide the execution into chunks of steps (can help use early tests as assumptions when lifting later code?)
                               t ;error on incomplete runs
                               assume-object-params-non-null
                               class-alist
                               state))
       ((when erp) (mv erp nil state))
       (- (and (quotep dag-or-quotep)
               (cw "Warning: Code unexpectedly rewrote to the constant ~x0." dag-or-quotep))) ; may be common for the tester?
       (dag-vars (if (quotep dag-or-quotep)
                     nil
                   ;;todo: check these (what should be allowed)?
                   (sort-vars-with-guidance (dag-vars-unsorted dag-or-quotep) parameter-names)))
       ;; maybe build a function:
       ((mv erp maybe-function-name events-for-defun state)
        (if (not produce-function)
            (mv (erp-nil) nil nil state)
          (b* ((function-name (intern-in-package-of-symbol
                                ;;todo: why is the re-interning needed here?
                                (symbol-name (strip-stars-from-name defconst-name))
                                defconst-name))
               ((mv & msg/nil state) (fresh-namep-msg function-name 'acl2::function (w state) state)) ; todo: this should not return state
               ((when msg/nil)
                (er hard? 'unroll-java-code-fn "We have been told to create a function, but the name ~x0 function-name is not fresh.")
                (mv :non-fresh-name nil nil state))
               (dag-fns (dag-or-quotep-fns dag-or-quotep))
               (termp (dag-or-quotep-size-less-thanp dag-or-quotep 1000))
               (function-body (if termp
                                  (dag2term dag-or-quotep)
                                `(dag-val-with-axe-evaluator ,defconst-name
                                                             ,(make-acons-nest dag-vars)
                                                             ',(make-interpreted-function-alist (get-non-built-in-supporting-fns-list dag-fns *axe-evaluator-functions* (w state)) (w state))
                                                             '0 ;array depth (not very important)
                                                             )))
               (defun `(defun ,function-name ,dag-vars ,function-body)))
            (mv (erp-nil)
                function-name
                (append (if termp
                            nil
                          ;; We bring in the evaluator only if needed to embed a dag in the defun:
                          '((include-book "kestrel/axe/evaluator" :dir :system)) ; note that this has skip-proofs (currently)
                          )
                        (list defun))
                state))))
       ((when erp) (mv erp nil state))
       ;; maybe build a theorem:
       ((mv maybe-theorem-name events-for-defthm)
        (if (not produce-theorem)
            (mv nil nil)
          (b* ((theorem-name (pack$ maybe-function-name '-correct))
               (defthm `(skip-proofs
                          (defthm ,theorem-name
                            (implies (and ,@all-assumptions)
                                     (equal ,term-to-run-with-output-extractor
                                            (,maybe-function-name ,@dag-vars)))))))
            (mv theorem-name (list defthm)))))
       ; build the whole event:
       (event `(progn (defconst ,defconst-name ',dag-or-quotep)
                 ,@events-for-defun
                 ,@events-for-defthm))
       (items-created (append (list defconst-name)
                              (if produce-function (list maybe-function-name) nil)
                              (if produce-theorem (list maybe-theorem-name) nil)))
       ((mv end-time state) (acl2::get-real-time state))
       (- (if (= 1 (len items-created))
              (cw "Created ~x0.~%~%" (first items-created))
            (cw "Created ~x0 items: ~X12.~%~%" (len items-created) items-created nil)))
       (- (print-dag-info dag-or-quotep defconst-name nil)) ; maybe suppress with print arg?
       ;; (- (if (quotep dag-or-quotep)
       ;;        nil
       ;;      (if (dag-is-purep-aux dag-or-quotep :all t) ; prints any non-pure nodes
       ;;          (cw "~x0 is a pure dag.~%" defconst-name)
       ;;        (cw "~%WARNING: ~x0 is not a pure dag (see above)!~%" defconst-name))))
       (- (progn$ (cw "~%BYTECODE UNROLLING FINISHED (")
                  (acl2::print-to-hundredths (- end-time start-time))
                  (cw "s).") ; s = seconds
                  ))
       (event (extend-progn event (redundancy-table-event whole-form event)))
       (event (extend-progn event `(value-triple ',items-created)))
       (- (cw ")~%~%")) ; matches "(Unrolling"
       )
    (mv (erp-nil) event state)))

;; This introduces a defconst that represents the unrolled computation
;; performed by the indicated method.
;;TODO: Could make unroll-java-code just be a call to lift-java-code with :unroll t.
;;We need to supply:
;; - the name of the method to unroll
;; - the lengths of the array inputs
;; - the output to extract (e.g., final contents of the array reference returned by the method)
;; - extra rules to use
;; TODO: Have this also return a theorem.
(defmacrodoc unroll-java-code (&whole whole-form
                                      defconst-name
                                      method-indicator
                                      &key
                                      ;; Options affecting what is proved:
                                      (assumptions 'nil) ;TODO: What variables are these over? 'locals'?  well, at least the params of the function ; todo: rename extra-assumptions
                                      (array-length-alist 'nil)
                                      (classes-to-assume-initialized ':basic) ;TODO; Try making :all the default
                                      (ignore-exceptions 'nil)
                                      (ignore-errors 'nil)
                                      (count-hits 'nil)
                                      (vars-for-array-elements 't) ;whether to introduce vars for individual array elements
                                      (param-names ':auto)
                                      (output ':rv)
                                      (steps ':auto) ; todo: can this ever be less than the whole run, other than to debug a failed run?
                                      ;; Options affecting how the lifting goes:
                                      (rule-alists 'nil) ;to completely replace the usual sets of rules
                                      (extra-rules 'nil) ; to add to the usual set of rules
                                      (remove-rules 'nil)
                                      (extra-assumption-rules 'nil) ; to add to the usual set of rules
                                      (normalize-xors 'nil) ; defaults to nil, since it's better to normalize the xors of the spec and code dags together
                                      (prune-precise 'nil) ; can blow up! was called prune-branches-precisely
                                      (prune-approx 'nil) ;todo: make t the default (but that slows down DES a lot), was called prune-branches-approximately
                                      (call-stp 'nil)
                                      ;; Options affecting performance:
                                      (memoizep 't)
                                      (branches ':smart) ;; either :smart (try to merge at join points) or :split (split the execution and don't re-merge)
                                      (chunkedp 'nil)
                                      ;; Options for debugging:
                                      (monitor 'nil) ;rules to monitor
                                      (print 'nil)
                                      (print-interval 'nil)
                                      ;; Options to produce extra events:
                                      (produce-theorem 'nil)
                                      (produce-function 'nil)
                                      (local 't)
                                      (assume-object-params-non-null 't))
  (let* ((form `(unroll-java-code-fn ',defconst-name
                                     ',method-indicator
                                     ',output
                                     ,array-length-alist
                                     ,extra-rules
                                     ,remove-rules
                                     ,extra-assumption-rules
                                     ,rule-alists
                                     ,monitor
                                     ,assumptions
                                     ',normalize-xors
                                     ,classes-to-assume-initialized
                                     ,ignore-exceptions
                                     ,ignore-errors
                                     ,count-hits
                                     ,print
                                     ,print-interval
                                     ,memoizep
                                     ,vars-for-array-elements
                                     ',prune-precise
                                     ',prune-approx
                                     ',call-stp
                                     ',produce-theorem
                                     ',steps
                                     ',branches
                                     ',param-names
                                     ',produce-function
                                     ',chunkedp
                                     ',assume-object-params-non-null
                                     ;; end of normal args
                                     ',whole-form
                                     state))
         (form (if print
                   `(make-event ,form)
                 `(with-output ; todo: suppress the output from processing the events even if :print is t?
                    :off :all
                    :on (comment error)
                    :gag-mode nil
                    (make-event ,form))))
         (form (if (check-boolean local)
                   `(local ,form)
                 form)))
    form)
  :parents (axe-jvm axe-lifters)
  :short "A tool to lift Java/JVM code into logic, unrolling any loops encountered."
  :args ((defconst-name
           "The name of the constant to create.  This constant will represent the computation in DAG form.  A function may also created, according to the @(':produce-function') argument.  If a funtion is created, its name is obtained by stripping the stars from the defconst name.")
         (method-indicator
          "The Java method to unroll (a string like \"java.lang.Object.foo(IB)V\").  The descriptor (input and output type) can be omitted if only one method in the given class has the given name.")
         (assumptions             "Terms to assume true when unrolling.  These assumptions can mention the method's parameter names (symbols), the byte-variables and/or bit-variables in the contents of array parameters, and the special variables @('locals'), @('initial-heap'), @('initial-static-field-map'), and @('initial-intern-table').")
         (array-length-alist      "An alist pairing array parameter names (symbols) with their lengths.")
         (classes-to-assume-initialized "The set of classes to assume that the JVM has already initialized.  A list of class names (strings), or @(':basic'), or @(':all').  The value @(':basic') means to assume that the inititialzed classes are exactly the set containing java.lang.Object and java.lang.System (we may in the future extend this set with other fundamental classes).")
         (ignore-exceptions       "Whether to assume exceptions do not happen (e.g., out-of-bounds array accesses)")
         (ignore-errors           "Whether to assume JVM errors do not happen")
         (count-hits "Whether to count rule hits.")
         (rule-alists             "If non-@('nil'), rule-alists to use (these completely replace the usual rule sets)")
         (extra-rules             "A symbol-list indicating rules to add to the usual set of rules")
         (remove-rules            "A symbol-list indicating rules to remove from the usual set of rules")
         (extra-assumption-rules             "Rules to add to the usual set of rules for simplifying assumptions")
         (vars-for-array-elements "Whether to introduce vars for individual array elements in the input (@('nil'), @('t'), or :@('bits')).  For @('nil'), a single variable is introduced for the entire array.  For @('t'), a variable is introduced for each element of the array.  For @(':bits'), a variable is introduced for each bit of each element of the array.")
         (param-names "Names to use for the parameters (e.g., if no debugging information is available), or @(':auto').")
         (output                  "An indication of which state component to extract")
         (steps "A number of steps to run, or :auto, meaning run until the method returns. (Consider using :output :all when using :steps, especially if the computation may not complete after that many steps.)")
         (normalize-xors           "Whether to normalize xor nests (t or nil)")
         (prune-precise "Whether to prune unreachable branches, using precise contexts, during and after lifting (@('t'), @('nil'), or a dag size threshold).  Warning: Can take an exponential amount of time and space for DAGs with extensive sharing!")
         (prune-approx "Whether to prune unreachable branches, using approximate contexts, during and after lifting (@('t'), @('nil'), or a dag size threshold).  Can be slow but should not cause an exponential blowup.")
         (call-stp                "whether to call STP when pruning (@('t'), @('nil'), or a number of conflicts before giving up)")
         (memoizep "Whether to memoize rewrites during unrolling (a boolean).")
         (branches "How to handle branches in the execution. Either @(':smart') (try to merge at join points) or @(':split') (split the execution and don't re-merge).")
         (chunkedp "whether to divide the execution into chunks of steps (can help use early tests as assumptions when lifting later code)")
         (monitor                 "Rules to monitor (to help debug failures)")
         (print                   "How much to print (@('t') or @('nil') or @(':brief'), etc.)")
         (print-interval "How often to print (number of nodes)")
         (produce-theorem "Whether to produce a theorem about the result of the lifting (currently has to be trusted).")
         (produce-function "Whether to produce a defun in addition to a DAG, a boolean.")
         (local "Whether to make the result of @('unroll-java-code') local to the enclosing book (or @('encapsulate')).  This prevents a large DAG from being stored in the @(tsee certificate) of the book, but it means that the result of @('unroll-java-code') is not accessible from other books.  Usually, the default value of @('t') is appropriate, because the book that calls @('unroll-java-code') is not included by other books.")
         (assume-object-params-non-null "Whether to assume that object parameters of the method being lifted are non-null.")
         )
  :description ("Given a Java method, extract an equivalent term in DAG form, by symbolic execution including inlining all functions and unrolling all loops."
                "This event creates a @(tsee defconst) whose name is given by the @('defconst-name') argument."
                "To inspect the resulting DAG, you can simply enter its name at the prompt to print it."))

;; Ensure all the rules needed by the unroller are included:
(assert-event (ensure-all-theoremsp (unroll-java-code-rules) (w state)))
