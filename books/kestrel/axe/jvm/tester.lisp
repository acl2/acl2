; The formal unit testing tool
;
; Copyright (C) 2016-2020 Kestrel Technology, LLC
; Copyright (C) 2020-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

(include-book "kestrel/jvm/find-class-in-classpath" :dir :system)
(include-book "kestrel/jvm/mentioned-classes" :dir :system)
(include-book "kestrel/utilities/unify" :dir :system)
(include-book "unroller")
(include-book "../tactic-prover") ; has skip-proofs
(include-book "kestrel/bv/bvdiv-rules" :dir :system)
(include-book "kestrel/strings-light/string-starts-with-anyp" :dir :system)
(local (include-book "kestrel/typed-lists-light/character-listp" :dir :system))

(local (in-theory (disable jvm::method-descriptorp jvm::method-idp jvm::method-namep))) ;todo: push back

;; TODO: Support API calls -- load in the libraries
;; TODO: Support classes that must be initialized.

;; TODO: Clarify which Java versions we support

;; TODO: Current restrictions of the tool:
;; Problem must be simple enough for unrolling and solving to work (bounded
;; computation, given the assumptions).
;; No API calls (coming soon).
;; Program must be in a single, self-contained file (more general support
;; coming soon).
;; No use of assertions (may be coming soon).
;; The tester will test any method whose name starts with "test" or "fail_test".

;; The tool supports two methods of specifying correct behavior: having the
;; test method return a boolean or using asserts. In either case, encode
;; assumptions for testing as explicit tests (either return true or refrain
;; from testing any asserts if they are violated).

;; Setup

;; 1. Ensure that a recent version of STP is installed and findable on your
;; path.

;; 2. Ensure that the ACL2_ROOT environment variable points to your ACL2
;; directory (which should contain a books/ subdirectory).  The directory name
;; given should not end in a slash.

;; 3. Set the JAVA_BOOTSTRAP_CLASSES_ROOT environment variable to point to a
;; hierarchy of .class files for the built-in Java bootstrap classes.  Such a
;; directory can be usually created by unzipping the rt.jar file that comes
;; with Java.  The directory name given should not end in a slash.

;; NOTE: To run the Formal Unit Tester from an IDE such as IntelliJ IDEA,
;; relevant environment variables may need to be set in your .profile file,
;; rather than a shell-specific file such as .bashrc.

;; Installation into IntelliJ IDEA:
;; 1. Under Preferences, choose Tools and then External Tools.
;; 2. Press '+' to add a tool.
;; 3. Set the options as follows:
;; Name: Formal Unit Tester
;; Description: Formal Unit Tester
;; Program: <insert the path to community book kestrel/axe/jvm/tester.sh>
;; Arguments: $FilePath$

;; To run the tool in IntelliJ IDEA:
;; 1. Open the .java file to be tested.
;; 2. Select Tools / External Tools / Formal Unit Tester.
;; 3. Results should appear in the "Run" window (often positioned at the bottom
;;    of the screen).

;; Interestingly, too many assumptions when lifting can cause overarching
;; "assumptions" that we need during the proof to be rewritten away.  We expect
;; the DAG to be proved to be of the form (bvif 1 <assumptions> <test-expr> 1)
;; and then we try to prove that is equals 1.

;;;
;;;
;;;

;; (thm
;;  (equal (equal (bvchop 8 x) (bvsx 32 16 (bvchop 16 x)))
;;         (equal 0 (slice 15 8 x)))
;;  :hints (("Goal"
;;           :cases ((equal 0 (GETBIT 15 X)))
;;           :use (:instance split-bv (x (slice 15 8 x)) (n 16) (m 8))
;;           :in-theory (e/d (bvsx) (BVCAT-EQUAL-REWRITE-ALT BVCAT-EQUAL-REWRITE
;;                                   )))))

;; Adds info for each of the CLASS-NAMES to CLASS-ALIST.
;; Returns (mv erp class-alist state).
(defund extend-class-alist-using-classpath (class-names classpath class-alist state)
  (declare (xargs :guard (and (jvm::class-name-listp class-names) ; do better?  fully qualified
                              (stringp classpath)
                              (class-alistp class-alist))
                  :stobjs state))
  (if (endp class-names)
      (mv (erp-nil) class-alist state)
    (b* ((class-name (first class-names))
         ((mv erp foundp class-info state)
          (find-class-in-classpath class-name classpath state))
         ((when erp) (mv erp nil state))
         ((when (not foundp))
          (er hard? 'extend-class-alist-using-classpath "Failed to find class ~s0 in classpath ~s1." class-name classpath)
          (mv :failed-to-find-class nil state))
         (class-alist (acons class-name class-info class-alist)))
      (extend-class-alist-using-classpath (rest class-names) classpath class-alist state))))

(local
 (defthmd true-listp-when-class-name-listp
   (implies (jvm::class-name-listp names)
            (true-listp names))))

;; Returns (mv erp class-alist state).
(defund extend-class-alist-using-classpath*-aux (count   ; for termination
                                                 class-names ; a worklist
                                                 classpath
                                                 excluded-prefixes
                                                 class-alist state)
  (declare (xargs :guard (and (natp count)
                              (jvm::class-name-listp class-names) ; do better?  fully qualified
                              (stringp classpath)
                              (jvm::string-listp excluded-prefixes)
                              (class-alistp class-alist))
                  :guard-hints (("Goal" :in-theory (enable true-listp-when-class-name-listp)))
                  :stobjs state))
  (if (zp count)
      (prog2$ (er hard? 'extend-class-alist-using-classpath*-aux "Limit reached.")
              (mv :error nil state))
    (if (endp class-names)
        (mv (erp-nil) class-alist state)
      (let ((class-name (first class-names)))
        (if (or (string-starts-with-anyp class-name excluded-prefixes)
                (assoc-equal class-name class-alist))
            (extend-class-alist-using-classpath*-aux (+ -1 count) (rest class-names) classpath excluded-prefixes class-alist state)
          (b* (((mv erp foundp class-info state)
                (find-class-in-classpath class-name classpath state))
               ((when erp) (mv erp nil state))
               ((when (not foundp))
                (er hard? 'extend-class-alist-using-classpath "Failed to find class ~s0 in classpath ~s1." class-name classpath)
                (mv :failed-to-find-class nil state))
               (class-alist (acons class-name class-info class-alist))
               (mentioned-classes (mentioned-classes-from-class-info class-info)))
            (extend-class-alist-using-classpath*-aux (+ -1 count)
                                                     (append mentioned-classes (rest class-names))
                                                     classpath excluded-prefixes class-alist state)))))))

;; Returns (mv erp class-alist state).
(defund extend-class-alist-using-classpath* (class-names classpath excluded-prefixes class-alist state)
  (declare (xargs :guard (and (jvm::class-name-listp class-names) ; do better?  fully qualified
                              (stringp classpath)
                              (jvm::string-listp excluded-prefixes)
                              (class-alistp class-alist))
                  :stobjs state))
  (extend-class-alist-using-classpath*-aux 1000000000 class-names classpath excluded-prefixes class-alist state))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defund method-id-to-string (method-id)
  (declare (xargs :guard (jvm::method-idp method-id)))
  (let ((name (jvm::method-id-name method-id))
        (descriptor (jvm::method-id-descriptor method-id)))
    (concatenate 'string name descriptor)))

(defun method-ids-to-strings (method-ids)
  (declare (xargs :guard (and (true-listp method-ids)
                              (jvm::method-id-listp method-ids))))
  (if (endp method-ids)
      nil
    (cons (method-id-to-string (first method-ids))
          (method-ids-to-strings (rest method-ids)))))

(defun print-strings-on-lines (strings)
  (if (endp strings)
      nil
    (prog2$ (cw "~x0~%" (first strings))
            (print-strings-on-lines (rest strings)))))

(defun print-string-left-aligned-in-field (str field-width)
  (declare (xargs :guard (and (stringp str)
                              (natp field-width)
                              (<= 3 field-width) ;must have enough room for 3 dots
                              )))
  (let ((str-length (length str)))
    (if (> str-length field-width)
        (prog2$ (cw "~s0" (coerce (take (- field-width 3) (coerce str 'list)) 'string))
                (cw "..."))
      (prog2$ (cw "~s0" str)
              (cw "~_0" (- field-width str-length))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; TODO: Add more cases?
;; TODO: Can this blow-up, due to dag-to-term-aux?
;; This could be more generally useful, especially when trying to get STP to
;; prove a claim of the form (equal (get-field ..) ..).
(defund type-assumptions-for-get-field-nodes (dag current-nodenum acc)
  (declare (xargs :guard (and (integerp current-nodenum)
                              (<= -1 current-nodenum)
                              (pseudo-dagp-aux dag current-nodenum))
                  :measure (len dag)
                  :guard-hints (("Goal" :in-theory (enable pseudo-dagp-aux)))))
  (if (endp dag)
      acc
    (let* ((entry (first dag))
           (expr (cdr entry)))
      (type-assumptions-for-get-field-nodes (rest dag)
                                            (+ -1 current-nodenum)
                                            (if (and (call-of 'GET-FIELD expr) ;; ex: (GET-FIELD <node> '("Packing" "C3" . :INT) <node>)
                                                     (= 3 (len (dargs expr)))
                                                     ;; arg1 should be a local?
                                                     (myquotep (darg2 expr)) ;ex: '("Packing" "C3" . :INT)
                                                     (= 2 (len (unquote (darg2 expr))))
                                                     (eq ':int (cddr (unquote (darg2 expr))))
                                                     ;;arg3 should be (the nodenum of) INITIAL-HEAP?
                                                     )
                                                (cons `(unsigned-byte-p '32 ,(dag-to-term-aux current-nodenum dag))
                                                      acc)
                                              acc)))))

(local
 (defthm pseudo-termp-when-symbolp
   (implies (symbolp x)
            (pseudo-termp x))))

(defund param-var-assumptions-aux (slot parameter-types param-slot-to-name-alist
                                        ;; array-length-alist ;the array lengths may be assumed by tests in the code, so we may not have this
                                        assume-java-type-ranges)
  (declare (xargs :guard (and (natp slot)
                              (true-listp parameter-types)
                              (jvm::all-typep parameter-types)
                              (param-slot-to-name-alistp param-slot-to-name-alist)
                              (booleanp assume-java-type-ranges))))
  (if (endp parameter-types)
      nil
    (let* ((type (first parameter-types))
           (parameter-name (lookup slot param-slot-to-name-alist))
           (assumptions (if (jvm::primitive-typep type)
                            (type-assumptions-for-param type parameter-name assume-java-type-ranges)
                          (if (jvm::class-or-interface-namep type)
                              nil ; todo: anything to do here?
                            ;; Must be an array-type:
                            (if (jvm::is-one-dim-array-typep type)
                                (let ((component-type (jvm::get-array-component-type type)))
                                  (if (and (jvm::bit-vector-typep component-type)
                                           (not (eq type :boolean)) ; exclude for now, since we need to think about packed booleans (see baload)
                                           )
                                      ;; array of BVs:
                                      ;; even though the tester calls the unroller with :vars-for-array-elements t, that is ignored because the array length is not known:
                                      (list `(true-listp ,parameter-name)
                                            `(all-unsigned-byte-p ',(jvm::size-of-array-element component-type) ,parameter-name)
                                            ;; can't put in anything about the length, since we don't know it
                                            )
                                    nil ; array of some other type (todo: can we do anything here?)
                                    ))
                              ;; Multi-dimensional array ; TODO: anything to do here?
                              nil))))
           (slot-count (jvm::type-slot-count type)))
      (append assumptions
              (param-var-assumptions-aux (+ slot slot-count)
                                         (rest parameter-types)
                                         param-slot-to-name-alist
                                         assume-java-type-ranges)))))

;; todo: compare to parameter-assumptions-aux
;; Returns a list of terms.
;; Only used when calling the tactic-prover, not for lifting, so this only
;; generates type-like information about the vars that parameter-assumptions puts in
;; for the parameters.
(defund param-var-assumptions (method-info ; array-length-alist
                               param-slot-to-name-alist
                               assume-java-type-ranges)
  (declare (xargs :guard (and (jvm::method-infop method-info)
                              ;;(array-length-alistp array-length-alist)
                              (param-slot-to-name-alistp param-slot-to-name-alist)
                              ;;(member-eq vars-for-array-elements '(t nil :bits))
                              (booleanp assume-java-type-ranges))))
  (let* ((parameter-types (lookup-eq :parameter-types method-info)) ;does not include "this"
         (staticp (jvm::method-staticp method-info))
         (first-param-slot (if staticp 0 1)) ;skip a slot for "this" if it's an instance method
         )
    (param-var-assumptions-aux first-param-slot parameter-types param-slot-to-name-alist ; array-length-alist
                               assume-java-type-ranges)))

;;;
;;; Testing a given method (to be called from the ACL2 REPL)
;;;

;; ;; Returns an event.
;; ;; todo: deprecate?
;; (defun test-method-event (method-id method-info-alist class-name assumptions root-of-class-hierarchy)
;;   (b* ((method-name (car method-id))
;;        (method-signature (cdr method-id))
;;        (method-designator-string (concatenate 'string class-name "." method-name method-signature))
;;        ((when (not (assoc-equal method-id method-info-alist)))
;;         (er hard? 'test-method-event "Method ~x0 not found in class ~x1." method-designator-string class-name))
;;        (method-info (lookup-equal method-id method-info-alist))
;;        (param-slot-to-name-alist (make-param-slot-to-name-alist method-info nil ;param-names
;;                                                                 ))
;;        (param-var-assumptions (param-var-assumptions method-info param-slot-to-name-alist))
;;        (defconst-name (pack$ '*lifted-program- method-name '-*))
;;        )
;;     `(progn
;;        (read-class ,class-name :root ,root-of-class-hierarchy) ;; done so that unroll-java-code can find it
;;        (unroll-java-code ,defconst-name ,method-designator-string
;;                          :chunkedp t)
;;        (prove-with-tactics ,defconst-name
;;                            :rules (formal-unit-tester-extra-simplification-rules)
;;                            :assumptions (append ',param-var-assumptions
;;                                                 ,assumptions)
;;                            :type :bit
;;                            :tactics '(:rewrite :stp) ;todo: maybe prune?
;;                            :max-conflicts nil
;;                            :print t
;;                            :rule-classes nil ;todo: will always be needed if we use :type :bit?
;;                            )
;;        (cw-event "Test passed for method ~x0." ,method-designator-string))))

;; ;; todo: deprecate?
;; ;;Returns (mv erp event state).
;; (defun prove-test-fn (method-designator-string assumptions root-of-class-hierarchy state)
;;   (declare (xargs :guard (and (method-designator-stringp method-designator-string)
;;                               (stringp root-of-class-hierarchy))
;;                   :verify-guards nil ;todo
;;                   :stobjs state))
;;   (b* ((fully-qualified-class-name (extract-method-class method-designator-string))
;;        (method-name (extract-method-name method-designator-string))
;;        (method-descriptor (extract-method-descriptor method-designator-string))
;;        (class-file (concatenate 'string root-of-class-hierarchy "/" (turn-dots-into-slashes fully-qualified-class-name) ".class"))
;;        ((mv erp class-info state) (read-and-parse-class-file class-file t state))
;;        ((when erp) (mv erp nil state))
;;        (method-info-alist (jvm::class-decl-methods class-info))
;;        (method-id (cons method-name method-descriptor)))
;;     (mv (erp-nil)
;;         (test-method-event method-id method-info-alist fully-qualified-class-name assumptions ".")
;;         state)))

;; ;; todo: deprecate?
;; ;; todo: rename to something like test-method?
;; (defmacro prove-test (method-designator-string &key
;;                                                (root-of-class-hierarchy '".")
;;                                                (assumptions 'nil))
;;   `(make-event (prove-test-fn ,method-designator-string ',assumptions ,root-of-class-hierarchy state)))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Support for the assert variant

(defun strip-steps-from-term (expr)
  (declare (xargs :guard (pseudo-termp expr)))
  (if (and (call-of 'step-state-with-pc-and-call-stack-height expr)
           (= 3 (len (fargs expr))))
      (strip-steps-from-term (farg3 expr))
    (if (and (call-of 'step-state-with-pc-designator-stack expr)
             (= 2 (len (fargs expr))))
        (strip-steps-from-term (farg2 expr))
      expr)))

;; Convert branches that are throwing asserts to 0 and regular make-states to 1:
;; TODO: Consider skipping over enclosing calls of STEP-STATE-WITH-PC-AND-CALL-STACK-HEIGHT.
(defun convert-assert-branches-in-term (term)
  (declare (xargs :guard (pseudo-termp term)))
  (if (call-of 'jvm::make-state term)
      ''1 ;; this branch is not throwing an assert
    (if (and (call-of 'myif term)
             (= 3 (len (fargs term))))
        ;;Process both branches of the myif:
        `(myif ,(farg1 term)
               ,(convert-assert-branches-in-term (farg2 term))
               ,(convert-assert-branches-in-term (farg3 term)))
      ;; Look for run-until-return-from-stack-height applied to some number of
      ;; steps (maybe 0), applied to a call of jvm::execute-new to make the
      ;; AssertionError:
      (mv-let (matchp alist)
        (unify-term term '(run-until-return-from-stack-height
                           (binary-+ '2 (jvm::call-stack-size :call-stack))
                           :s))
        (if (not matchp)
            (er hard? 'convert-assert-branches-in-term "Unrecognized term: ~X01." term nil)
          (b* ((s (lookup-eq :s alist))
               ((when (not (pseudo-termp s))) (er hard? 'convert-assert-branches-in-term "Bad term: ~X01." s nil)) ;todo: drop this (prove it can't happen)
               (stripped-s (strip-steps-from-term s))
               ((when (not (pseudo-termp stripped-s))) (er hard? 'convert-assert-branches-in-term "Bad term: ~X01." s nil)))
            (mv-let (matchp alist)
              (unify-term stripped-s '(jvm::execute-new
                                       '(:new "java.lang.AssertionError")
                                       :th
                                       (jvm::make-state :tt :heap :ct :hrt :mt :sfm :icn :it)))
              (declare (ignore alist))
              (if (not matchp)
                  (er hard? 'convert-assert-branches-in-term "Unrecognized term after stripping steps: ~X01." stripped-s nil)
                ''0 ;; this branch is throwing an assert
                ))))))))

(defthm pseudo-termp-of-convert-assert-branches-in-term
  (implies (pseudo-termp term)
           (pseudo-termp (convert-assert-branches-in-term term)))
  :hints (("Goal" :in-theory (enable convert-assert-branches-in-term))))

;; Returns (mv erp dag-or-quotep).
;;todo: Avoid going to a term
(defun convert-assert-branches (dag)
  (declare (xargs :guard (pseudo-dagp dag)))
  (let* ((term (dag2term dag))
         (term (convert-assert-branches-in-term term))
         )
    (dagify-term term)))

;; Returns (mv erp dag-or-quotep).
;; This version avoids imposing invariant-risk on callers, because it has a guard of t.
(defun convert-assert-branches-unguarded (dag)
  (declare (xargs :guard t))
  (if (not (pseudo-dagp dag))
      (mv :bad-dag
          (er hard? 'convert-assert-branches-unguarded "Bad dag: ~x0." dag))
    (convert-assert-branches dag)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; TODO: Consider assuming some of these all the time, not just when assertions are involved:
(defund assert-assumptions (class-name)
  (declare (xargs :guard (jvm::class-namep class-name)))
  `(;; assertion checking is on:
    (equal '0
           (jvm::get-static-field ',class-name
                                  '("$assertionsDisabled" . :boolean)
                                  initial-static-field-map))
    ;; (lookup-equal ',class-name initial-heapref-table)
    ;; (not (null-refp (lookup-equal ',class-name initial-heapref-table)))
    ;; (equal (get-field (lookup-equal ',class-name
    ;;                                 initial-heapref-table)
    ;;                   '(:special-data . :class)
    ;;                   initial-heap)
    ;;        '"java.lang.Class")

    (jvm::get-class-object ',class-name initial-heapref-table)

    (set::in (jvm::get-class-object ',class-name initial-heapref-table) (rkeys initial-heap))
    ;; (not (null-refp (lookup-equal ',class-name initial-heapref-table)))
    ;; it would be nice to know this by construction:
    (equal (get-field (jvm::get-class-object ',class-name initial-heapref-table)
                      '(:special-data . :class)
                      initial-heap)
           '"java.lang.Class")
    ;; more like this?
    (jvm::heapref-tablep initial-heapref-table)))

(defthm pseudo-term-listp-of-assert-assumptions
  (pseudo-term-listp (assert-assumptions class-name))
  :hints (("Goal" :in-theory (enable assert-assumptions))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;
;;; Testing an entire file
;;;

;; Decides which methods to test (default: all whose names start with "test" or "fail_test").
;; TODO: Check that every method to test returns a boolean.
(defun select-method-ids-to-test (method-info-alist
                                  methods-to-test ; either :auto, or a list of names (need to be elaborated to method-ids)
                                  )
  (declare (xargs :guard (and (jvm::method-info-alistp method-info-alist)
                              (or (eq :auto methods-to-test)
                                  (string-listp methods-to-test)))
                  :guard-hints (("Goal" :in-theory (enable jvm::method-info-alistp
                                                           jvm::all-keys-bound-to-method-infosp)))))
  (if (endp method-info-alist)
      nil
    (let* ((entry (first method-info-alist))
           (method-id (first entry))
           (name (jvm::method-id-name method-id))
           ;;(signature (cdr method-id))
           (testp (if (eq :auto methods-to-test)
                      ;; todo: abstract this pattern as string-starts-with:
                      (or (prefixp (explode-atom "test" 10)
                                   (explode-atom name 10))
                          (prefixp (explode-atom "fail_test" 10)
                                   (explode-atom name 10)))
                    (member-equal name methods-to-test))))
      (if testp
          (cons method-id (select-method-ids-to-test (rest method-info-alist) methods-to-test))
        (select-method-ids-to-test (rest method-info-alist) methods-to-test)))))

(defun method-should-failp (method-name methods-expected-to-fail)
  (declare (xargs :guard (and (stringp method-name)
                              (or (eq :auto methods-expected-to-fail)
                                  (string-listp methods-expected-to-fail)))))
  (if (eq :auto methods-expected-to-fail)
      ;; Look at the name to decide whether the method should fail:
      (prefixp (explode-atom "fail_test" 10)
               (explode-atom method-name 10))
    ;; We have an explicit list of the names of methds that should fail:
    (member-equal method-name methods-expected-to-fail)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The result of a FUT call
(defun fut-resultp (res)
  (declare (xargs :guard t))
  (and (consp res)
       (jvm::method-idp (car res))
       (member-equal (cdr res) '("FAILED" "PASSED"))))

(defun fut-result-listp (results)
  (declare (xargs :guard t))
  (if (atom results)
      (null results)
    (and (fut-resultp (first results))
         (fut-result-listp (rest results)))))

(defun print-test-results (results methods-expected-to-fail)
  (declare (xargs :guard (and (fut-result-listp results)
                              (or (eq :any methods-expected-to-fail)
                                  (eq :auto methods-expected-to-fail)
                                  (string-listp methods-expected-to-fail) ;these are just bare names, for now
                                  ))
                  :guard-hints (("Goal" :in-theory (enable jvm::stringp-when-method-namep)))))
  (if (endp results)
      nil
    (let* ((result (first results))
           (method-id (car result))
           (method-name (jvm::method-id-name method-id))
           ;; (method-descriptor (cdr method-id))
           (res (cdr result)))
      (progn$ (cw "The test for method ")
              (print-string-left-aligned-in-field method-name ;todo: include the descriptor if needed to disambiguate: (concatenate 'string method-name method-descriptor)
                                                  20)
              (if (eq :any methods-expected-to-fail)
                  ;; We don't know if the failure was expected, so just print the result:
                  (cw " ~s0.~%" res)
                ;; Print the result and whether it is as expected:
                (let ((expected-res (if (method-should-failp method-name methods-expected-to-fail) "FAILED" "PASSED")))
                  (if (equal res expected-res)
                      (cw " ~s0, as expected.~%" res)
                    (cw " ~s0 -- UNEXPECTED!~%" res))))
              (print-test-results (rest results) methods-expected-to-fail)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Returns (mv erp failedp state)
(defun run-formal-test-on-method (method-id class-name methods-expected-to-fail error-on-unexpectedp method-info-alist assumptions classes-to-assume-initialized class-alist count-hits print extra-rules remove-rules prune-precise prune-approx monitor assume-object-params-non-null assume-java-type-ranges state)
  (declare (xargs :guard (and (jvm::method-idp method-id)
                              (jvm::class-namep class-name)
                              (or (eq :any methods-expected-to-fail)
                                  (eq :auto methods-expected-to-fail)
                                  (string-listp methods-expected-to-fail))
                              (booleanp error-on-unexpectedp)
                              (jvm::method-info-alistp method-info-alist)
                              (lookup-equal method-id method-info-alist)
                              ;; TODO: translate the assumptions!
                              (classes-to-assume-initialized-optionp classes-to-assume-initialized)
                              (class-alistp class-alist)
                              (count-hits-argp count-hits)
                              ;;print
                              (symbol-listp extra-rules)
                              (symbol-listp remove-rules)
                              (prune-precise-optionp prune-precise)
                              (prune-approx-optionp prune-approx)
                              (symbol-listp monitor)
                              (booleanp assume-object-params-non-null)
                              (booleanp assume-java-type-ranges))
                  :stobjs state
                  :mode :program ;; for simp-dag-fn, and apply-tactic-prover
                  ))
  (b* ((method-name (jvm::method-id-name method-id))
       (method-descriptor (jvm::method-id-descriptor method-id))
       (method-info (lookup-equal method-id method-info-alist)) ; must be present, per the guard
       ;; We had thought that perhaps test harnesses should always be static, but that would prevent them
       ;; from easily calling instance methods (see for example the Packing.java example).
       ;; (staticp (jvm::method-staticp method-info))
       ;; ((when (not staticp))
       ;;  (er hard? 'run-formal-test-on-method "Methods being tested must be static, but ~x0 (in class ~x1)is not." method-name class-name)
       ;;  (mv :method-not-static t state))
       (method-designator-string (concatenate 'string class-name "." method-name method-descriptor)) ;todo: use fully qualified name?
       (method-return-type (jvm::return-type-from-method-descriptor method-descriptor))
       (variant (if (eq method-return-type :void)
                    :assert ;; void method means the proof is that it triggers no asserts (todo: what about exceptions?)
                  (if (eq method-return-type :boolean)
                      :boolean ;; boolean method means the proof is that it returns true
                    (er hard? 'run-formal-test-on-method "Method ~x0 is neither boolean nor void." method-name))))
       (- (cw "~%(Testing ~x0:~%" method-designator-string))
       (- (if (eq variant :assert)
              (cw "(Will try to show that no asserts are triggered.)~%")
            (cw "(Will try to show that it returns true.)~%")))
       (param-slot-to-name-alist (make-param-slot-to-name-alist method-info :auto))
       (param-var-assumptions (param-var-assumptions method-info param-slot-to-name-alist assume-java-type-ranges)) ; only used for the tactic prover ; todo: compare to the function parameter-assumptions
       (output-indicator (if (eq variant :assert)
                             :all
                           :return-value))
       (error-on-incomplete-runsp (if (eq variant :assert)
                                      nil ; stop before throwing an assert (will try to show such branches unreachable)
                                    nil ;; exception branches may be pruned below
                                    ))
       (assert-assumptions (assert-assumptions class-name))
       ;; todo: think about these:
       (user-assumptions assert-assumptions)
       (- (cw "(Unrolling code:~%"))
       ((mv erp dag & & & state)
        ;; TODO: Use assumptions here:
        (unroll-java-code-core method-designator-string
                               output-indicator
                               nil ; array-length-alist
                               ;; extra-rules, to add to default set:
                               (append (formal-unit-tester-extra-lifting-rules)
                                       extra-rules)
                               ;; remove-rules, to remove from default set (since boolif isn't handled right by pruning -- todo, maybe it is handled now?):
                               ;; todo: commenting these out caused a loop:
                               (append '(;MYIF-OF-T-BECOMES-BOOLOR
                                         ;MYIF-BECOMES-BOOLIF-T-ARG2
                                         ;MYIF-BECOMES-BOOLIF-NIL-ARG1
                                         ;MYIF-OF-NIL-BECOMES-BOOLAND
                                         ;MYIF-BECOMES-BOOLIF-AXE
                                         )
                                       (boolif-removal-rules) ; because rule-alists-for-unroll brings in the boolif-removal-rules
                                       (sbvlt-of-bvif-rules) ; caused problems with BinarySearch ; todo: make cheap versions?
                                       remove-rules)
                               nil ; extra-assumption-rules ; consider adding support for this
                               nil ; rule-alists
                               monitor
                               user-assumptions
                               t ;normalize-xors
                               classes-to-assume-initialized
                               nil ; ignore-exceptions
                               nil ; ignore-errors
                               count-hits
                               print
                               nil ; print-interval
                               t ; memoizep
                               t ; vars-for-array-elements
                               prune-precise
                               prune-approx
                               nil ; call-stp ;t, nil, or a max-conflicts ; todo: why nil?
                               :auto ; steps
                               :smart ;; (if (eq variant :assert) :split :smart)
                               :auto ; param-names
                               t ; chunkedp
                               error-on-incomplete-runsp
                               assume-object-params-non-null
                               assume-java-type-ranges
                               class-alist
                               state))
       ((when erp) (mv erp t state))
       ;; ;;prune again: todo: shouldn't be needed!:
       ;; (- (cw "(Pruning again:~%"))
       ;; ((mv erp dag state)
       ;;  (prune-dag dag nil (formal-unit-tester-extra-simplification-rules-no-boolif) nil nil state))
       ;; ((when erp) (mv erp t state))
       ;; (- (cw "Result of pruning again: ~X01)~%"
       ;;        (dag2term dag) ;todo: limit
       ;;        nil))
       ;; put boolifs back:
       ;; ((mv erp dag state) ; todo: use jvm rewriter here?
       ;;  (simp-dag dag :rules (set-difference-equal
       ;;                         (append (formal-unit-tester-extra-simplification-rules)
       ;;                                 ;; '(booland-becomes-boolif
       ;;                                 ;;   boolor-becomes-boolif)
       ;;                                 )
       ;;                         nil ;; (boolif-removal-rules)
       ;;                         )
       ;;            :check-inputs nil))
       ;; ((when erp) (mv erp t state))
       (- (cw "Done unrolling code (~x0 nodes))~%" (len dag)))
       ;; Handle the :assert case, if applicable:
       ((mv erp dag state)
        (if (eq variant :assert)
            (b* (((mv erp dag) (convert-assert-branches-unguarded dag))
                 ((when erp) (mv erp dag state))
                 ;; Simplify the DAG in case putting in the 0s and 1s allows it:
                 (- (cw "(Simplifying the dag to prove:~%"))
                 ((mv erp dag state)
                  (simp-dag dag
                            :rules (append (set-difference-equal (amazing-rules-bv)
                                                                 (append ;; (boolif-removal-rules) ; todo: put back
                                                                         remove-rules))
                                           extra-rules)
                            :use-internal-contextsp t
                            :monitor monitor
                            :check-inputs nil))
                 ((when erp) (mv erp dag state))
                 (- (cw "Done Simplifying)~%")))
              (mv (erp-nil) dag state))
          ;; Do nothing since the dag should already be simplified
          (mv (erp-nil) dag state)))
       ((when erp) (mv erp t state))
       ;; Handle a DAG that is a quotep:
       ((when (quotep dag))
        (cw "The DAG to prove for ~s0 is the constant ~x1.)~%" method-designator-string dag)
        (mv (erp-nil)
            (let ((expected-result 1))
              (if (equal (unquote dag) expected-result)
                  nil ;did not fail
                t     ;failed
                ))
            state))
       (- (and print (cw "(DAG to prove: ~x0)~%" dag)))
       ;; (dag-len (len dag))
       (dag-size (dag-size-unguarded dag))
       (- (cw "(DAG to prove for ~s0 has size ~x1.)~%" method-designator-string dag-size))
       (- (and (< dag-size 1000)
               (progn$ (cw "(DAG is:~%")
                       (cw "~X01" (dag2term-unguarded dag) nil)
                       (cw ")~%"))))
       (- (cw "~%~%(Now applying tactic prover:~%"))
       ;; todo: we might want this info when lifting too:
       (type-assumptions-for-fields (type-assumptions-for-get-field-nodes dag (top-nodenum dag) nil))
       ;; Make the rule-alist:
       (rules (append extra-rules
                      (set-difference-eq (formal-unit-tester-extra-simplification-rules)
                                         (append ;; (boolif-removal-rules)
                                          remove-rules))))
       ((mv erp rule-alist) (make-rule-alist rules (w state)))
       ((when erp) (mv :error-making-rule-list t state))
       ;; Call the tactic-prover:
       ((mv result
            & ;info-acc
            state)
        (apply-tactic-prover dag
                             (append param-var-assumptions
                                     type-assumptions-for-fields
                                     assumptions)
                             nil ; interpreted-fns
                             :bit ; type
                             '(:rewrite :stp) ;todo: maybe prune? ;; tactics
                             rule-alist
                             nil ; simplify-assumptions
                             print
                             nil ; *default-stp-max-conflicts* ;max-conflicts ;a number of conflicts, or nil for no max
                             t  ; call-stp-when-pruning
                             t ; counterexamplep
                             t ; print counterexamples as signed
                             nil ; monitor
                             t ; normalize-xors (todo: try nil? or make an option?)
                             state))
       (- (cw ")~%"))
       ((when (eq *error* result)) (prog2$ (cw "An error occurred when testing method ~x0.)~%" method-designator-string)
                                           (mv (erp-t) t state))))
    (if (eq *valid* result)
        (progn$ (cw "PASSED test for method ~x0.)~%" method-designator-string)
                (and (not (eq :any methods-expected-to-fail))
                     (method-should-failp method-name methods-expected-to-fail)
                     (if error-on-unexpectedp
                         (er hard? 'run-formal-test-on-method "Method ~x0 was expected to fail but actually passed." method-name)
                       (cw "ERROR: Method ~x0 was expected to fail but actually passed." method-name)))
                (mv (erp-nil)
                    nil ;no failure
                    state))
      (progn$ (cw "FAILED test for method ~x0.)~%" method-designator-string)
              (and (not (eq :any methods-expected-to-fail))
                   (not (method-should-failp method-name methods-expected-to-fail))
                   (if error-on-unexpectedp
                       (er hard? 'run-formal-test-on-method "Method ~x0 was expected to pass but actually failed." method-name)
                     (cw "ERROR: Method ~x0 was expected to pass but actually failed." method-name)))
              (mv (erp-nil)
                  t ;failed
                  state)))))

;; Returns (mv erp results state).
(defun run-formal-tests-on-methods (method-ids class-name methods-expected-to-fail error-on-unexpectedp method-info-alist classes-to-assume-initialized class-alist count-hits print extra-rules remove-rules prune-precise prune-approx monitor assume-object-params-non-null assume-java-type-ranges results-acc state)
  (declare (xargs :guard (and (jvm::method-id-listp method-ids)
                              (jvm::class-namep class-name)
                              (or (eq :any methods-expected-to-fail)
                                  (eq :auto methods-expected-to-fail)
                                  (string-listp methods-expected-to-fail))
                              (booleanp error-on-unexpectedp)
                              (jvm::method-info-alistp method-info-alist)
                              (classes-to-assume-initialized-optionp classes-to-assume-initialized)
                              (class-alistp class-alist)
                              (count-hits-argp count-hits)
                              ;;print
                              (symbol-listp extra-rules)
                              (symbol-listp remove-rules)
                              (prune-precise-optionp prune-precise)
                              (prune-approx-optionp prune-approx)
                              (booleanp assume-object-params-non-null)
                              (booleanp assume-java-type-ranges))
                           :stobjs state
                           :mode :program ; because of run-formal-test-on-method
                           ))
  (if (endp method-ids)
      (mv (erp-nil) (reverse results-acc) state)
    (let ((method-id (first method-ids)))
      (mv-let (erp failedp state)
        (run-formal-test-on-method method-id class-name methods-expected-to-fail error-on-unexpectedp method-info-alist nil classes-to-assume-initialized class-alist count-hits print extra-rules remove-rules prune-precise prune-approx monitor assume-object-params-non-null assume-java-type-ranges state)
        (if erp
            (mv erp nil state)
          (run-formal-tests-on-methods (rest method-ids)
                                       class-name
                                       methods-expected-to-fail error-on-unexpectedp method-info-alist classes-to-assume-initialized class-alist count-hits print extra-rules remove-rules prune-precise prune-approx monitor assume-object-params-non-null assume-java-type-ranges
                                       (cons (cons method-id (if failedp "FAILED" "PASSED")) results-acc)
                                       state))))))


;; Returns (mv erp event state), but the event is always an
;; empty progn.  This may need to be called inside a make-event.
(defun test-class-fn (class-name ; fully qualified
                     ;; classpath ; todo
                     methods-to-test
                     classes-to-assume-initialized
                     methods-expected-to-fail ;todo: check that these are all methods in the class
                     error-on-unexpectedp
                     ;;assumptions
                     count-hits
                     print
                     extra-rules
                     remove-rules
                     prune-precise
                     prune-approx
                     monitor
                     assume-object-params-non-null
                     assume-java-type-ranges
                     extra-classes
                     state)
  (declare (xargs :guard (and (jvm::class-namep class-name)
                              (or (eq :auto methods-to-test)
                                  (string-listp methods-to-test) ;these are just bare names, for now
                                  )
                              (classes-to-assume-initialized-optionp classes-to-assume-initialized)
                              (or (eq :any methods-expected-to-fail) ; no checking of whether methods that should fail actually do
                                  (eq :auto methods-expected-to-fail) ; methods whose names start with "fail_test" should fail
                                  (string-listp methods-expected-to-fail) ;these are just bare names, for now
                                  )
                              (booleanp error-on-unexpectedp)
                              (count-hits-argp count-hits)
                              (prune-precise-optionp prune-precise)
                              (prune-approx-optionp prune-approx)
                              (booleanp assume-object-params-non-null)
                              (booleanp assume-java-type-ranges)
                              (jvm::class-name-listp extra-classes))
                  :mode :program ; because of run-formal-tests-on-methods
                  :stobjs state))
  (b* ((- (cw "Running tester on:~% ~s0.~%~%" class-name))

       ;;(absolute-path-no-extension (substring-before-last-occurrence absolute-path-to-java-file #\.)) ;strip the dot and extension, ex: "/home/emily/foo/bar/baz/Search"

       ;; todo: remove once the classpath is passed in
       ((mv & java-bootstrap-classes-root state) (getenv$ "JAVA_BOOTSTRAP_CLASSES_ROOT" state)) ; must contain a hierarchy of class files.  cannot be a jar.  should not end in slash.
       ((when (not java-bootstrap-classes-root))
        (er hard? 'test-class-fn "Please set your JAVA_BOOTSTRAP_CLASSES_ROOT environment var to a directory that contains a hierarchy of class files.")
        (mv :JAVA_BOOTSTRAP_CLASSES_ROOT-unset nil state))
       (classpath (concatenate 'string ".:" java-bootstrap-classes-root) ; search in current dir first, then java-bootstrap-classes-root (todo: just pass in the classpath)
                  )

       ;; (- (cw "Base name: ~s0~%" absolute-path-no-extension))
       ;; (root-of-user-class-hierarchy (substring-before-last-occurrence absolute-path-no-extension #\/)) ;; for now, we assume the given class is at the top level of the hierarchy (todo: deduce the root using the fully qualified name stored in the class file) ex: "/home/emily/foo/bar/baz"
       ;; (- (cw "Directory: ~s0~%" root-of-user-class-hierarchy))
       ;;(class-name (substring-after-last-occurrence absolute-path-no-extension #\/)) ;todo: add support for fully-qualified names ; todo: simplify the computation of the class-name

       ;; We look up the main class first, then later we look up the classes it mentions:
       (class-alist nil) ; better name than nil?
       ((mv erp class-alist state)
        (extend-class-alist-using-classpath (list class-name) classpath class-alist state))
       ((when erp) (mv erp nil state))
       (class-info (lookup-equal class-name class-alist))

       (mentioned-classes (mentioned-classes-from-class-info class-info))
       (- (cw "(Mentioned classes to bring in: ~X01)~%" mentioned-classes nil))
       (relevant-classes (append mentioned-classes
                                 extra-classes)
                          ;; (remove-equal "java.lang.AssertionError" ; special case, we don't want to start creating the error objects (and that code may be provably unreachable once we try to prune), so we now we remove the class -- instead, we are trying to just not open NEW when this is the class
                          ;;               mentioned-classes)
                          )

       ;; TODO: Build in many more classes?
       ;; TODO: Should we save these when we build the FUT executable?
       ;; TODO: Any way to track these dependencies?
       ;; We could use extend-class-alist-using-classpath* here, but that brings in a lot, including stuff (e.g., javax.crypto.Cipher) that we may not have.
       ((mv erp class-alist state)
        (extend-class-alist-using-classpath relevant-classes ;'("java.lang.Object" "java.lang.Class" "java.lang.Math")
                                            classpath
                                            ;; '("javax.crypto") ; excluded-prefixes
                                            class-alist state))
       ((when erp) (mv erp nil state))
       (- (cw "(All classes brought in: ~X01)~%" (strip-cars class-alist) nil))

       ;; ;; (- (cw "Class name: ~s0~%" class-name))
       ;; (absolute-path-to-class-file (concatenate 'string absolute-path-no-extension ".class"))
       ;; ;; (- (cw "Class file name: ~s0~%" absolute-path-to-class-file))
       ;; ;; Read the class file:
       ;; ((mv erp class-name-from-class-file class-info
       ;;      & ; field-defconsts
       ;;      state) (read-and-parse-class-file absolute-path-to-class-file t state))
 ; todo: pass an absolute path?
       ;; ((when erp) (mv erp nil state))
       ;; ((when (not (equal class-name-from-class-file
       ;;                    class-name)))
       ;;  (er hard? 'test-class-fn "Class-name mismatch: ~x0 vs ~x1." class-name class-name-from-class-file)
       ;;  (mv :class-name-mismatch nil state))

       ;; We'll test any method whose name starts with "test" or "fail_test": ;; todo: update all docs to mention "fail_test"
       (method-info-alist (jvm::class-decl-methods class-info))
       (test-method-ids (select-method-ids-to-test method-info-alist methods-to-test))
       ((when (endp test-method-ids))
        (er hard? 'test-class-fn "There are no methods to test.")
        (mv (erp-t) nil state))
       ;; Print the methods to be tested:
       (- (if (endp (rest test-method-ids))
              (cw "Will test the single method ~s0.~%" (method-id-to-string (first test-method-ids)))
            (prog2$ (cw "Will test these ~x0 methods:.~%" (len test-method-ids))
                    (print-strings-on-lines (method-ids-to-strings test-method-ids)))))
       ;; Load the relevant classes (TODO: Consider speeding things up by doing this lazily):
       ;; ((mv erp kestrel-acl2 state) (getenv$ "KESTREL_ACL2" state))
       ;; ((when erp)
       ;;  (er hard? 'test-class-fn "KESTREL_ACL2 environment variable is unset.")
       ;;  (mv (erp-t) nil state))
       ;; (java-library-dir (concatenate 'string kestrel-acl2 "/examples/java7-libraries/rt.jar.unzipped"))
       ;; (- (cw "(Loading relevant classes:~%"))
       ;; (state (load-relevant-classes class-name root-of-user-class-hierarchy java-library-dir :skip state))
       ;; (- (cw ")~%"))
       ;; Run the tests:
       ((mv erp results state)
        (run-formal-tests-on-methods test-method-ids class-name methods-expected-to-fail error-on-unexpectedp method-info-alist classes-to-assume-initialized class-alist count-hits print extra-rules remove-rules prune-precise prune-approx monitor assume-object-params-non-null assume-java-type-ranges
                      nil ;empty accumulator
                      state))
       ((when erp) (mv erp nil state))
       (state (maybe-remove-temp-dir state))
       (- (cw "~%~%~%"))
       (- (cw "==============================================================================~%"))
       (- (cw "Summary of results for class ~x0:~%" class-name))
       (- (print-test-results results methods-expected-to-fail))
       (- (cw "==============================================================================~%"))
       ;;(- (cw "~%"))
       )
    (mv (erp-nil) '(progn) state)))

;; Test all methods in the given class whose names start with "test" or
;; "fail_test".  This variant of the tool should be called from within the ACL2
;; loop, or in a book.
(defmacro test-class (class-name &key
                                ;;(assumptions 'nil)
                                (methods ':auto) ;;which methods to test (default is ones whose names start with "test" or "fail_test")
                                (classes-to-assume-initialized ':system)
                                (expected-failures ':auto)
                                (error-on-unexpectedp 't) ; for interactive use, cause hard error on unexpected result
                                (count-hits 'nil)
                                (extra-rules 'nil)
                                (remove-rules 'nil)
                                (prune-precise '10000) ; todo: can explode
                                (prune-approx 't)
                                (monitor 'nil)
                                (print ':brief)
                                (assume-object-params-non-null 't)
                                (assume-java-type-ranges 't)
                                (extra-classes 'nil))
  `(make-event-quiet (test-class-fn ,class-name
                                   ;;',assumptions
                                   ,methods
                                   ,classes-to-assume-initialized
                                   ,expected-failures
                                   ,error-on-unexpectedp
                                   ,count-hits
                                   ,print
                                   ,extra-rules
                                   ,remove-rules
                                   ,prune-precise
                                   ,prune-approx
                                   ,monitor
                                   ,assume-object-params-non-null
                                   ,assume-java-type-ranges
                                   ,extra-classes
                                   state)))

;; Test all methods in the given class whose names start with "test" or
;; "fail_test".  This variant of the tool should be called from the shell or
;; from an IDE, but not from the ACL2 REPL or in a book, because it causes
;; ACL2 to exit once it has done its work.  This does not check whether the
;; tests get the right answers (it allows any of the tests to fail). By
;; contrast, test-class lets you indicate which tests should fail (and thus
;; which tests must not fail).
(defmacro test-class-and-exit (class-name &key
                                         ;;(assumptions 'nil)
                                         (methods ':auto) ;;which methods to test (default is ones whose names start with "test" or "fail_test")
                                         (classes-to-assume-initialized ':system)
                                         (expected-failures ':auto)
                                         (error-on-unexpectedp 'nil) ; for non-interactive use, don't cause hard error on unexpected result
                                         (count-hits 'nil)
                                         (extra-rules 'nil)
                                         (remove-rules 'nil)
                                         (prune-precise '10000) ; todo: can explode, was called was called prune-branches-precisely
                                         (prune-approx 't) ; was called prune-branches-approximately
                                         (monitor 'nil)
                                         (print ':brief) ;(print 'nil)
                                         (assume-object-params-non-null 't)
                                         (assume-java-type-ranges 't)
                                         (extra-classes 'nil))
  `(mv-let (erp event state)
     (test-class-fn ,class-name
                   ;;',assumptions
                   ,methods
                   ,classes-to-assume-initialized
                   ,expected-failures
                   ,error-on-unexpectedp
                   ,count-hits
                   ,print
                   ,extra-rules
                   ,remove-rules
                   ,prune-precise
                   ,prune-approx
                   ,monitor
                   ,assume-object-params-non-null
                   ,assume-java-type-ranges
                   ,extra-classes
                   state)
     (declare (ignore erp event))
     (prog2$ (exit 0) ;; Prevent printing of stuff (NIL, a prompt, and "Bye.") before exiting
             state)))
