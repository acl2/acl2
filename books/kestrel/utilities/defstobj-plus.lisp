; A drop-in replacement for defstobj that proves many helpful theorems
;
; Copyright (C) 2022-2025 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

;; See example in defstobj-plus-tests.lisp.

;; TODO: Add support for hash table fields!
;; TODO: Add support for stobj table fields!
;; TODO: Consider not disabling recognizers for non-array fields
;; TODO: Restrict the theories used in the hints

(include-book "split-keyword-args")
(include-book "pack") ; todo: reduce or drop?

;; Try to generate an equivalent predicate for a type-spec, or just the default-name if we can't do better.
;; TODO: Add more cases
(defun type-spec-to-name (type-spec default-name)
  (cond ((eq type-spec 'atom) 'atom)
        ((eq type-spec 'bit) 'bitp)
        ((eq type-spec 'character) 'characterp)
        ((eq type-spec 'cons) 'consp)
        ((eq type-spec 'integer) 'integerp)
        ;; todo: handle nil?
        ((eq type-spec 'null) 'not)
        ((eq type-spec 'rational) 'rationalp)
        ((and (consp type-spec)
              (eq 'satisfies (car type-spec)))
         (cadr type-spec))
        ((eq type-spec 'signed-byte) 'integerp)
        ((eq type-spec 'standard-char) 'standard-charp)
        ((eq type-spec 'string) 'stringp)
        ((eq type-spec 'symbol) 'symbolp)
        ;; todo: handle t?
        ((eq type-spec 'unsigned-byte) 'natp)
        ;; Special cases:
        ((equal type-spec '(integer * *)) 'integerp)
        ((equal type-spec '(integer 0 *)) 'natp)
        ((equal type-spec '(integer 1 *)) 'posp)
        (t default-name)))

;; Checks whether nil satisfies the predicate PRED.
(defun nil-satisfies-predp (pred state)
  (declare (xargs :stobjs state))
  (mv-let (erp value)
    ;; Apply pred to nil
    (magic-ev-fncall pred (list nil) state t nil)
    (if erp
        (er hard? 'nil-satisfies-predp "Error evaluating ~x0 on nil." pred)
      (if value t nil))))

(defun maybe-rename-symbol (sym alist)
  (declare (xargs :guard (and (symbolp sym)
                              (symbol-alistp alist))))
  (let ((res (assoc-eq sym alist)))
    (if res
        (cdr res)
      sym)))

(defund assoc-keyword-with-default (key keyword-value-list default)
  (declare (xargs :guard (and (keywordp key)
                              (keyword-value-listp keyword-value-list))))
  (let ((res (assoc-keyword key keyword-value-list)))
    (if res
        (cadr res)
      default)))

;; Theorems about operations wrapped around an inner scalar updater
(defun interaction-theorems-for-scalar-field (all-field-infos other-field-num stobj-name renaming inner-field-num inner-updater-fn)
  (if (endp all-field-infos)
      nil
    (if (= inner-field-num other-field-num)
        ;; no theorems about this field interacting with itself (that's handled elsewhere):
        (interaction-theorems-for-scalar-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn)
      (let* ((other-field-info (first all-field-infos))
             (name (if (consp other-field-info)
                   (car other-field-info)
                 ;; the entire arg is the field name:
                   other-field-info))
             ;; These are all for the other field, since their names don't contain "inner"
             (keyword-value-list (if (consp other-field-info) (cdr other-field-info) nil))
             (type (assoc-keyword-with-default :type keyword-value-list t))
             (type-kind (if (consp type) (car type) type)))
        (cond
         ((eq 'array type-kind)
          (let* (;(initial-value (assoc-keyword-with-default :initially keyword-value-list nil))
                 ;(resizable (assoc-keyword-with-default :resizable keyword-value-list nil))
                 ;(element-type (cadr type))
                 ;; is (nth n l) here okay (not a variable)?
                 ;(type-claim-for-nth-n-l (translate-declaration-to-guard-gen element-type '(nth n l) t nil))
                 (length-fn (defstobj-fnname name :length :array renaming))
                 (resize-fn (defstobj-fnname name :resize :array renaming)) ; todo: what if not resizable?
                 (accessor-fn (defstobj-fnname name :accessor :array renaming))
                 (updater-fn (defstobj-fnname name :updater :array renaming))
                 ;; todo: suppress these if they are 't:
                 ;(type-claim-for-default-value (translate-declaration-to-guard-gen element-type 'default-value t nil))
                 ;(type-claim-for-val (translate-declaration-to-guard-gen element-type 'val t nil))
                 ;(type-claim-for-v (translate-declaration-to-guard-gen element-type 'v t nil))
                 ;(type-claim-for-accessor (translate-declaration-to-guard-gen element-type `(,accessor-fn i ,stobj-name) t nil))
                 )
            ;; Array operations wrapped around scalar update
            (append `((defthm ,(pack$ accessor-fn '-of- inner-updater-fn)
                        (equal (,accessor-fn i (,inner-updater-fn v ,stobj-name))
                               (,accessor-fn i ,stobj-name))
                        :hints (("Goal" :in-theory '(,accessor-fn
                                                     ,inner-updater-fn
                                                     nth-update-nth
                                                     (:e nfix)))))

                      (defthm ,(pack$ length-fn '-of- inner-updater-fn)
                        (equal (,length-fn (,inner-updater-fn v ,stobj-name))
                               (,length-fn ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,length-fn ,inner-updater-fn))))
                      ,@(and (< inner-field-num other-field-num) ; bring inner writes outward since field number is lower
                             `((defthm ,(pack$ updater-fn '-of- inner-updater-fn)
                                 (equal (,updater-fn i v1 (,inner-updater-fn v2 ,stobj-name))
                                        (,inner-updater-fn v2 (,updater-fn i v1 ,stobj-name)))
                                 :hints (("Goal" :in-theory (enable ,updater-fn ,inner-updater-fn))))
                               (defthm ,(pack$ resize-fn '-of- inner-updater-fn)
                                 (equal (,resize-fn i (,inner-updater-fn v2 ,stobj-name))
                                        (,inner-updater-fn v2 (,resize-fn i ,stobj-name)))
                                 :hints (("Goal" :in-theory (enable ,resize-fn ,inner-updater-fn)))))))
                    (interaction-theorems-for-scalar-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn))))
         ;; Hash-table operations wrapped around an inner scalar update:
         ;; todo: add more theorems here (remove, clear, init?):
         ((eq 'hash-table type-kind)
          (let* ((accessor-fn (defstobj-fnname name :accessor :hash-table renaming))
                 (accessor?-fn (defstobj-fnname name :accessor? :hash-table renaming))
                 (boundp-fn (defstobj-fnname name :boundp :hash-table renaming))
                 (count-fn (defstobj-fnname name :count :hash-table renaming))
                 (updater-fn (defstobj-fnname name :updater :hash-table renaming))
                 (keys-fn (defstobj-fnname name :keys :hash-table renaming)))
            (append `((defthm ,(pack$ accessor-fn '-of- inner-updater-fn)
                        (equal (,accessor-fn key (,inner-updater-fn v ,stobj-name))
                               (,accessor-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,accessor-fn ,inner-updater-fn nth-update-nth (:e nfix)))))
                      (defthm ,(pack$ boundp-fn '-of- inner-updater-fn)
                        (equal (,boundp-fn key (,inner-updater-fn v ,stobj-name))
                               (,boundp-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,boundp-fn ,inner-updater-fn nth-update-nth (:e nfix)))))
                      (defthm ,(pack$ accessor?-fn '-of- inner-updater-fn)
                        (equal (,accessor?-fn key (,inner-updater-fn v ,stobj-name))
                               (,accessor?-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,accessor?-fn ,accessor-fn ,boundp-fn ,inner-updater-fn nth-update-nth (:e nfix)))))
                      (defthm ,(pack$ count-fn '-of- inner-updater-fn)
                        (equal (,count-fn (,inner-updater-fn v ,stobj-name))
                               (,count-fn ,stobj-name))
                        :hints (("Goal" :in-theory '(,count-fn ,inner-updater-fn nth-update-nth (:e nfix)))))
                      (defthm ,(pack$ keys-fn '-of- inner-updater-fn)
                        (equal (,keys-fn (,inner-updater-fn v ,stobj-name))
                               (,keys-fn ,stobj-name))
                        :hints (("Goal" :in-theory '(,keys-fn ,inner-updater-fn nth-update-nth (:e nfix)))))
                      ,@(and (< inner-field-num other-field-num) ; bring inner writes outward since field number is lower
                             `((defthm ,(pack$ updater-fn '-of- inner-updater-fn)
                                 (equal (,updater-fn i v1 (,inner-updater-fn v2 ,stobj-name))
                                        (,inner-updater-fn v2 (,updater-fn i v1 ,stobj-name)))
                                 :hints (("Goal" :in-theory (enable ,updater-fn ,inner-updater-fn)))))))
                    (interaction-theorems-for-scalar-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn))))
         ((eq 'stobj-table type-kind)
          (progn$ ;(cw "NOTE: Stobj table fields are not yet supported by defstobj+.~%")
           nil))
         (t ;must be a scalar type (possibly TYPE is t)
          (let* ( ;; (initial-value (assoc-keyword-with-default :initially keyword-value-list nil))
                 (accessor-fn (defstobj-fnname name :accessor :scalar renaming))
                 (updater-fn (defstobj-fnname name :updater :scalar renaming))
                 ;; todo: suppress these if they are 't:
                 ;; (type-claim-for-val (translate-declaration-to-guard-gen element-type 'val t nil))
                 ;(type-claim-for-v (translate-declaration-to-guard-gen type 'v t nil))
                 ;(type-claim-for-accessor (translate-declaration-to-guard-gen type `(,accessor-fn ,stobj-name) t nil))
                 )
            ;; Scalar operations wrapped around scalar update
            (append `((defthm ,(pack$ accessor-fn '-of- inner-updater-fn)
                        (equal (,accessor-fn (,inner-updater-fn v ,stobj-name))
                               (,accessor-fn ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,accessor-fn ,inner-updater-fn))))
                      ,@(and (< inner-field-num other-field-num) ; bring inner writes outward since field number is lower
                             `((defthm ,(pack$ updater-fn '-of- inner-updater-fn)
                                (equal (,updater-fn v1 (,inner-updater-fn v2 ,stobj-name))
                                       (,inner-updater-fn v2 (,updater-fn v1 ,stobj-name)))
                                :hints (("Goal" :in-theory (enable ,updater-fn ,inner-updater-fn)))))))
                    (interaction-theorems-for-scalar-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn)))))))))

;; Theorems about operations wrapped around an inner array updater
(defun interaction-theorems-for-array-field (all-field-infos other-field-num stobj-name renaming inner-field-num inner-updater-fn inner-resize-fn)
  (if (endp all-field-infos)
      nil
    (if (= inner-field-num other-field-num)
        ;; no theorems about this field interacting with itself (that's handled elsewhere):
        (interaction-theorems-for-array-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn inner-resize-fn)
      (let* ((other-field-info (first all-field-infos))
             (name (if (consp other-field-info)
                   (car other-field-info)
                 ;; the entire arg is the field name:
                   other-field-info))
             ;; These are all for the other field, since their names don't contain "this"
             (keyword-value-list (if (consp other-field-info) (cdr other-field-info) nil))
             (type (assoc-keyword-with-default :type keyword-value-list t))
             (type-kind (if (consp type) (car type) type)))
        (cond
         ((eq 'array type-kind)
          (let* (;(initial-value (assoc-keyword-with-default :initially keyword-value-list nil))
                 ;(resizable (assoc-keyword-with-default :resizable keyword-value-list nil))
                 ;(element-type (cadr type))
                 ;; is (nth n l) here okay (not a variable)?
                 ;;(type-claim-for-nth-n-l (translate-declaration-to-guard-gen element-type '(nth n l) t nil))
                 (length-fn (defstobj-fnname name :length :array renaming))
                 (resize-fn (defstobj-fnname name :resize :array renaming))
                 (accessor-fn (defstobj-fnname name :accessor :array renaming))
                 (updater-fn (defstobj-fnname name :updater :array renaming))
                 ;; todo: suppress these if they are 't:
                 ;(type-claim-for-default-value (translate-declaration-to-guard-gen element-type 'default-value t nil))
                 ;(type-claim-for-val (translate-declaration-to-guard-gen element-type 'val t nil))
                 ;(type-claim-for-v (translate-declaration-to-guard-gen element-type 'v t nil))
                 ;(type-claim-for-accessor (translate-declaration-to-guard-gen element-type `(,accessor-fn i ,stobj-name) t nil))
                 )
            ;; Array operations wrapped around an array update
            (append `((defthm ,(pack$ accessor-fn '-of- inner-updater-fn)
                        (equal (,accessor-fn i1 (,inner-updater-fn i2 v ,stobj-name))
                               (,accessor-fn i1 ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,accessor-fn ,inner-updater-fn))))

                      (defthm ,(pack$ length-fn '-of- inner-updater-fn)
                        (equal (,length-fn (,inner-updater-fn i v ,stobj-name))
                               (,length-fn ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,length-fn ,inner-updater-fn))))

                      (defthm ,(pack$ accessor-fn '-of- inner-resize-fn)
                        (equal (,accessor-fn i1 (,inner-resize-fn i2 ,stobj-name))
                               (,accessor-fn i1 ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,accessor-fn ,inner-resize-fn))))

                      (defthm ,(pack$ length-fn '-of- inner-resize-fn)
                        (equal (,length-fn (,inner-resize-fn i ,stobj-name))
                               (,length-fn ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,length-fn ,inner-resize-fn))))

                      ,@(and (< inner-field-num other-field-num) ; bring inner writes outward since field number is lower
                             `((defthm ,(pack$ updater-fn '-of- inner-updater-fn)
                                 (equal (,updater-fn i1 v1 (,inner-updater-fn i2 v2 ,stobj-name))
                                        (,inner-updater-fn i2 v2 (,updater-fn i1 v1 ,stobj-name)))
                                 :hints (("Goal" :in-theory (enable ,updater-fn ,inner-updater-fn))))
                               (defthm ,(pack$ resize-fn '-of- inner-updater-fn)
                                 (equal (,resize-fn i1 (,inner-updater-fn i2 v ,stobj-name))
                                        (,inner-updater-fn i2 v (,resize-fn i1 ,stobj-name)))
                                 :hints (("Goal" :in-theory (enable ,resize-fn ,inner-updater-fn))))
                               (defthm ,(pack$ updater-fn '-of- inner-resize-fn)
                                 (equal (,updater-fn i1 v (,inner-resize-fn i2 ,stobj-name))
                                        (,inner-resize-fn i2 (,updater-fn i1 v ,stobj-name)))
                                 :hints (("Goal" :in-theory (enable ,updater-fn ,inner-resize-fn))))
                               (defthm ,(pack$ resize-fn '-of- inner-resize-fn)
                                 (equal (,resize-fn i1 (,inner-resize-fn i2 ,stobj-name))
                                        (,inner-resize-fn i2 (,resize-fn i1 ,stobj-name)))
                                 :hints (("Goal" :in-theory (enable ,resize-fn ,inner-resize-fn)))))))
                    (interaction-theorems-for-array-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn inner-resize-fn))))
         ((eq 'hash-table type-kind)
          ;; Hash-table operations wrapped around an inner array update:
          (let* ((accessor-fn (defstobj-fnname name :accessor :hash-table renaming))
                 (accessor?-fn (defstobj-fnname name :accessor? :hash-table renaming))
                 (boundp-fn (defstobj-fnname name :boundp :hash-table renaming))
                 (count-fn (defstobj-fnname name :count :hash-table renaming))
                 (keys-fn (defstobj-fnname name :keys :hash-table renaming)))
            (append `(;; inner operation is array updater:
                      (defthm ,(pack$ accessor-fn '-of- inner-updater-fn)
                        (equal (,accessor-fn key (,inner-updater-fn i v ,stobj-name))
                               (,accessor-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,accessor-fn ,inner-updater-fn nth-update-nth (:e nfix) update-nth-array))))
                      (defthm ,(pack$ boundp-fn '-of- inner-updater-fn)
                        (equal (,boundp-fn key (,inner-updater-fn i v ,stobj-name))
                               (,boundp-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,boundp-fn ,inner-updater-fn nth-update-nth (:e nfix) update-nth-array))))
                      (defthm ,(pack$ accessor?-fn '-of- inner-updater-fn)
                        (equal (,accessor?-fn key (,inner-updater-fn i v ,stobj-name))
                               (,accessor?-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,accessor?-fn ,accessor-fn ,boundp-fn ,inner-updater-fn nth-update-nth (:e nfix) update-nth-array))))
                      (defthm ,(pack$ count-fn '-of- inner-updater-fn)
                        (equal (,count-fn (,inner-updater-fn i v ,stobj-name))
                               (,count-fn ,stobj-name))
                        :hints (("Goal" :in-theory '(,count-fn ,inner-updater-fn nth-update-nth (:e nfix) update-nth-array))))
                      (defthm ,(pack$ keys-fn '-of- inner-updater-fn)
                        (equal (,keys-fn (,inner-updater-fn i v ,stobj-name))
                               (,keys-fn ,stobj-name))
                        :hints (("Goal" :in-theory '(,keys-fn ,inner-updater-fn nth-update-nth (:e nfix) update-nth-array))))
                      ;; inner operation is resize:
                      (defthm ,(pack$ accessor-fn '-of- inner-resize-fn)
                        (equal (,accessor-fn key (,inner-resize-fn i ,stobj-name))
                               (,accessor-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,accessor-fn ,inner-resize-fn nth-update-nth (:e nfix)))))
                      (defthm ,(pack$ boundp-fn '-of- inner-resize-fn)
                        (equal (,boundp-fn key (,inner-resize-fn i ,stobj-name))
                               (,boundp-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,boundp-fn ,inner-resize-fn nth-update-nth (:e nfix)))))
                      (defthm ,(pack$ accessor?-fn '-of- inner-resize-fn)
                        (equal (,accessor?-fn key (,inner-resize-fn i ,stobj-name))
                               (,accessor?-fn key ,stobj-name))
                        :hints (("Goal" :in-theory '(,accessor?-fn ,accessor-fn ,boundp-fn ,inner-resize-fn nth-update-nth (:e nfix)))))
                      (defthm ,(pack$ count-fn '-of- inner-resize-fn)
                        (equal (,count-fn (,inner-resize-fn i ,stobj-name))
                               (,count-fn ,stobj-name))
                        :hints (("Goal" :in-theory '(,count-fn ,inner-resize-fn nth-update-nth (:e nfix))))))
                    (interaction-theorems-for-scalar-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn))))
         ((eq 'stobj-table type-kind)
          (progn$ ;(cw "NOTE: Stobj table fields are not yet supported by defstobj+.~%")
           nil))
         (t ;must be a scalar type (possibly TYPE is t)
          (let* ( ;; (initial-value (assoc-keyword-with-default :initially keyword-value-list nil))
                 (accessor-fn (defstobj-fnname name :accessor :scalar renaming))
                 (updater-fn (defstobj-fnname name :updater :scalar renaming))
                 ;; todo: suppress these if they are 't:
                 ;; (type-claim-for-val (translate-declaration-to-guard-gen element-type 'val t nil))
                 ;(type-claim-for-v (translate-declaration-to-guard-gen type 'v t nil))
                 ;(type-claim-for-accessor (translate-declaration-to-guard-gen type `(,accessor-fn ,stobj-name) t nil))
                 )
            ;; Scalar operations wrapped around array updates
            (append `((defthm ,(pack$ accessor-fn '-of- inner-updater-fn)
                        (equal (,accessor-fn (,inner-updater-fn i v ,stobj-name))
                               (,accessor-fn ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,accessor-fn ,inner-updater-fn))))
                      (defthm ,(pack$ accessor-fn '-of- inner-resize-fn)
                        (equal (,accessor-fn (,inner-resize-fn i ,stobj-name))
                               (,accessor-fn ,stobj-name))
                        :hints (("Goal" :in-theory (enable ,accessor-fn ,inner-resize-fn))))
                      ,@(and (< inner-field-num other-field-num) ; bring inner writes outward since field number is lower
                             `((defthm ,(pack$ updater-fn '-of- inner-updater-fn)
                                (equal (,updater-fn v1 (,inner-updater-fn i v2 ,stobj-name))
                                       (,inner-updater-fn i v2 (,updater-fn v1 ,stobj-name)))
                                :hints (("Goal" :in-theory (enable ,updater-fn ,inner-updater-fn))))
                               (defthm ,(pack$ updater-fn '-of- inner-resize-fn)
                                 (equal (,updater-fn v (,inner-resize-fn i ,stobj-name))
                                        (,inner-resize-fn i (,updater-fn v ,stobj-name)))
                                :hints (("Goal" :in-theory (enable ,updater-fn ,inner-resize-fn)))))))
                    (interaction-theorems-for-array-field (rest all-field-infos) (+ 1 other-field-num) stobj-name renaming inner-field-num inner-updater-fn inner-resize-fn)))))))))

;; Returns (mv theorems function-names helper-theorem-names).
(defun theorems-for-defstobj-field (field-info field-num stobj-name top-recognizer renaming all-field-infos state)
  (declare (xargs :mode :program ;because of translate-declaration-to-guard-gen
                  :stobjs state))
  (let* ((name (if (consp field-info)
                   (car field-info)
                 ;; the entire arg is the field name:
                 field-info))
         (recognizer (defstobj-fnname name :recognizer :scalar renaming)) ; same for all kinds of fields
         (keyword-value-list (if (consp field-info) (cdr field-info) nil))
         (type (assoc-keyword-with-default :type keyword-value-list t))
         (type-kind (if (consp type) (car type) type)))
    (cond
     ((eq 'array type-kind) ; ex: (array integer (10000))
      (let* ((initial-value (assoc-keyword-with-default :initially keyword-value-list nil))
             (resizable (assoc-keyword-with-default :resizable keyword-value-list nil))
             (element-type (cadr type))
             (element-type-pred (type-spec-to-name element-type 'element-type))
             (parenthesized-length (caddr type))
             (length-item (car parenthesized-length)) ; todo: what if ill-formed? ; this may be a number or the name of a defined constant
             (nil-obviously-satisfies-element-typep (and (not (eq 'element-type element-type-pred)) ; todo: perhaps use the result of translate-declaration-to-guard-gen here?
                                                         (nil-satisfies-predp element-type-pred state)))
             ;; is (nth n l) here okay (not a variable)?
             (type-claim-for-nth-n-l (translate-declaration-to-guard-gen element-type '(nth n l) t nil))
             (length-fn (defstobj-fnname name :length :array renaming))
             (resize-fn (defstobj-fnname name :resize :array renaming))
             (accessor-fn (defstobj-fnname name :accessor :array renaming))
             (updater-fn (defstobj-fnname name :updater :array renaming))
             ;; todo: suppress these if they are 't:
             ;; TODO: For scalar fields, when do we want to phrase things in terms of the RECOGNIZER?
             ;; If the type is (satisfies ...), RECOGNIZER is likely unnecessary.
             (type-claim-for-default-value (translate-declaration-to-guard-gen element-type 'default-value t nil))
             (type-claim-for-val (translate-declaration-to-guard-gen element-type 'val t nil))
             (type-claim-for-v (translate-declaration-to-guard-gen element-type 'v t nil))
             ;; TODO: Is the type is not a trivial alias of another type, we might want to keep it closed up?:
             (type-claim-for-accessor (translate-declaration-to-guard-gen element-type `(,accessor-fn i ,stobj-name) t nil))
             )
        (mv `(;; Helper theorem:
              (defthm ,(pack$ recognizer '-of-make-list-ac)
                (implies (,recognizer acc)
                         (,recognizer (make-list-ac n ',initial-value acc)))
                ;; TODO: Tighten this theory, but note that we need to be able to show that the initial value satisfies the element predicate:
                :hints (("Goal" :in-theory (enable ,recognizer
                                                   make-list-ac
                                                   (:i make-list-ac)
                                                   )
                         :induct (make-list-ac n ',initial-value acc))))

              ;; Helper theorem:
              (defthm ,(pack$ recognizer '-of-update-nth)
                (implies (and (,recognizer l)
                              (natp key)
                              (< key (len l))
                              ,type-claim-for-val)
                         (,recognizer (update-nth key val l)))
                :hints (("Goal" :induct (update-nth key val l)
                         :in-theory '(,recognizer
                                      (:COMPOUND-RECOGNIZER NATP-COMPOUND-RECOGNIZER)
                                      (:COMPOUND-RECOGNIZER ZP-COMPOUND-RECOGNIZER)
                                      (:DEFINITION LEN)
                                      (:DEFINITION NATP)
                                      (:DEFINITION NOT)
                                      (:DEFINITION UPDATE-NTH)
                                      (:EXECUTABLE-COUNTERPART <)
                                      (:EXECUTABLE-COUNTERPART CDR)
                                      (:EXECUTABLE-COUNTERPART CONSP)
                                      (:EXECUTABLE-COUNTERPART INTEGERP)
                                      (:EXECUTABLE-COUNTERPART LEN)
                                      (:EXECUTABLE-COUNTERPART NOT)
                                      ;(:EXECUTABLE-COUNTERPART TAU-SYSTEM)
                                      (:EXECUTABLE-COUNTERPART ZP)
                                      (:INDUCTION UPDATE-NTH)
                                      (:REWRITE CAR-CONS)
                                      (:REWRITE CDR-CONS)))))

              ;; Updating the array field preserves well-formedness:
              (defthm ,(pack$ top-recognizer '-of- updater-fn)
                (implies (and (,top-recognizer ,stobj-name)
                              (< i (,length-fn ,stobj-name))
                              (natp i)
                              ,type-claim-for-v)
                         (,top-recognizer (,updater-fn i v ,stobj-name)))
                :hints (("Goal" :in-theory (enable ,top-recognizer ,updater-fn ,length-fn ,recognizer))))

              ;; Updating an element doesn't affect the length:
              (defthm ,(pack$ length-fn '-of- updater-fn)
                (implies (and (< i (,length-fn ,stobj-name))
                              (natp i))
                         (equal (,length-fn (,updater-fn i v ,stobj-name))
                                (,length-fn ,stobj-name)))
                :hints (("Goal" :in-theory (enable ,length-fn ,updater-fn))))

              (local
               (defthm ,(pack$ accessor-fn '-when-not-natp)
                 (implies (not (natp i))
                          (equal (,accessor-fn i ,stobj-name)
                                 (,accessor-fn 0 ,stobj-name)))
                 :hints (("Goal" :in-theory (enable ,accessor-fn)))))

              (local
               (defthm ,(pack$ updater-fn '-when-not-natp)
                 (implies (not (natp i))
                          (equal (,updater-fn i v ,stobj-name)
                                 (,updater-fn 0 v ,stobj-name)))
                 :hints (("Goal" :in-theory (enable ,updater-fn)))))

              ;; First read-over-write rule:
              (defthm ,(pack$ accessor-fn '-of- updater-fn '-same)
                (equal (,accessor-fn i (,updater-fn i v ,stobj-name))
                       v)
                :hints (("Goal" :in-theory (enable ,accessor-fn ,length-fn ,updater-fn))))

              ;; Second read-over-write rule:
              (defthm ,(pack$ accessor-fn '-of- updater-fn '-diff)
                (implies (not (equal (nfix i1) (nfix i2)))
                         (equal (,accessor-fn i1 (,updater-fn i2 v ,stobj-name))
                                (,accessor-fn i1 ,stobj-name)))
                :hints (("Goal" :in-theory (enable ,accessor-fn ,length-fn ,updater-fn))))

              ;; Third read-over-write rule.  Disabled, since it can cause case splits:
              (defthmd ,(pack$ accessor-fn '-of- updater-fn '-split)
                (equal (,accessor-fn i1 (,updater-fn i2 v ,stobj-name))
                       (if (equal (nfix i1) (nfix i2))
                           v
                         (,accessor-fn i1 ,stobj-name))))

              ;; First write-over-write rule:
              (defthm ,(pack$ updater-fn '-of- updater-fn '-same)
                (equal (,updater-fn i v1 (,updater-fn i v2 ,stobj-name))
                       (,updater-fn i v1 ,stobj-name))
                :hints (("Goal" :in-theory (enable ,updater-fn))))

              ;; Second write-over-write rule:
              (defthm ,(pack$ updater-fn '-of- updater-fn '-diff)
                (implies (and (syntaxp (not (term-order i1 i2))) ; i2 is a smaller term than i1
                              (not (equal (nfix i1) (nfix i2))))
                         (equal (,updater-fn i1 v1 (,updater-fn i2 v2 ,stobj-name))
                                (,updater-fn i2 v2 (,updater-fn i1 v1 ,stobj-name))))
                :hints (("Goal" :in-theory (enable ,updater-fn))))

              ;; Third write-over-write rule:
              (defthm ,(pack$ updater-fn '-of- updater-fn '-split)
                (implies (syntaxp (not (term-order i1 i2))) ; i2 is a smaller term than i1
                         (equal (,updater-fn i1 v1 (,updater-fn i2 v2 ,stobj-name))
                                (if (equal (nfix i1) (nfix i2))
                                    (,updater-fn i1 v1 ,stobj-name)
                                  (,updater-fn i2 v2 (,updater-fn i1 v1 ,stobj-name)))))
                :hints (("Goal" :in-theory (enable ,updater-fn))))

              ;;  Fourth write-over-write rule (special case when the values are the same):
              (defthm ,(pack$ updater-fn '-of- updater-fn '-same-values)
                (implies (syntaxp (not (term-order i1 i2))) ; i2 is a smaller term than i1
                         (equal (,updater-fn i1 v (,updater-fn i2 v ,stobj-name))
                                (,updater-fn i2 v (,updater-fn i1 v ,stobj-name))))
                :hints (("Goal" :in-theory (enable ,updater-fn))))

              ,@(and (not (equal element-type t)) ; rewrite rules would be illegal
                     `(;; Helper theorem, disabled since may be hung on a common function:
                       (defthmd ,(pack$ element-type-pred '-of-nth-when- recognizer)
                         (implies (and (,recognizer l)
                                       ,@(and (not nil-obviously-satisfies-element-typep) ; some hyps can be dropped if nil satisfies the element recognizer
                                              `((natp n)
                                                (< n (len l)))))
                                  ,type-claim-for-nth-n-l)
                         :hints (("Goal" :in-theory (enable (:d len) (:i nth) ,recognizer))))

                       ;; The accessor gives an element of the right type:
                       (defthm ,(pack$ element-type-pred '-of- accessor-fn)
                         (implies (and (,top-recognizer ,stobj-name)
                                       ,@(and (not nil-obviously-satisfies-element-typep) ; some hyps can be dropped if nil satisfies the element recognizer
                                              `((natp i)
                                                (< i (,length-fn ,stobj-name)))))
                                  ,type-claim-for-accessor)
                         :hints (("Goal"
                                  :use (:instance ,(pack$ element-type-pred '-of-nth-when- recognizer)
                                                  (n i)
                                                  (l (nth ,field-num ,stobj-name)))
                                  :in-theory (e/d (,top-recognizer ,accessor-fn ,length-fn)
                                                  (,(pack$ element-type-pred '-of-nth-when- recognizer))))))))

              ,@(if resizable
                     `(;; Helper theorem:
                       (defthm ,(pack$ recognizer '-of-resize-list)
                         (implies (and (,recognizer lst)
                                       ,type-claim-for-default-value ; todo: can we compute this?
                                       )
                                  (,recognizer (resize-list lst n default-value)))
                         :hints (("Goal" :in-theory (enable resize-list ,recognizer)
                                  :induct (resize-list lst n default-value))))

                       ;; Resizing the array field preserves well-formedness:
                       (defthm ,(pack$ top-recognizer '-of- resize-fn)
                         (implies (,top-recognizer ,stobj-name)
                                  (,top-recognizer (,resize-fn i ,stobj-name)))
                         :hints (("Goal" :in-theory (enable ,resize-fn ,top-recognizer))))

                       ;; Resizing sets the length as expected:
                       (defthm ,(pack$ length-fn '-of- resize-fn)
                         (equal (,length-fn (,resize-fn i ,stobj-name))
                                (nfix i))
                         :hints (("Goal" :in-theory (enable ,length-fn ,resize-fn))))

                       ;; TODO: Make safe versions that don't case split:
                       ;; Resizing may or may not affect reading an element:
                       (defthm ,(pack$ accessor-fn '-of- resize-fn)
                         (implies (and (natp i) ; move hyps to conclusion?
                                       (natp new-size))
                                  (equal (,accessor-fn i (,resize-fn new-size ,stobj-name))
                                         (if (< i new-size)
                                             (if (< i (,length-fn ,stobj-name))
                                                 (,accessor-fn i ,stobj-name)
                                               ',initial-value)
                                           nil)))
                         :hints (("Goal" :in-theory (enable ,accessor-fn ,resize-fn ,length-fn))))

                       ;; TODO: Make safe versions that don't case split:
                       (defthm ,(pack$ resize-fn '-of- updater-fn)
                         (implies (and (natp i) ; move hyps to conclusion?
                                       (natp new-size)
                                       (< i (,length-fn ,stobj-name)))
                                  (equal (,resize-fn new-size (,updater-fn i v ,stobj-name))
                                         (if (< i new-size)
                                             (,updater-fn i v (,resize-fn new-size ,stobj-name))
                                           (,resize-fn new-size ,stobj-name))))
                         :hints (("Goal" :in-theory (enable ,updater-fn ,resize-fn ,length-fn)))))
                  `(;; The length function returns a constant (since the array is not resizable).
                    ;; This may help if the rule below is disabled.
                    (defthm ,(pack$ length-fn '-linear)
                      (implies (,top-recognizer ,stobj-name)
                               (equal (,length-fn ,stobj-name)
                                      ,length-item))
                      :rule-classes :linear
                      :hints (("Goal" :in-theory (enable ,length-fn))))

                    ;; Not clear whether this should be enabled by default, as these are 2 ways to talk about the same quantity.
                    (defthm ,(pack$ length-fn '-becomes-constant) ; improve name?
                      (implies (,top-recognizer ,stobj-name)
                               (equal (,length-fn ,stobj-name)
                                      ,length-item)))))
              ,@(interaction-theorems-for-array-field all-field-infos 0 stobj-name renaming field-num updater-fn resize-fn)
              )
            ;; names:
            (list recognizer accessor-fn updater-fn length-fn resize-fn)
            ;; helpers:
            `(,(pack$ recognizer '-of-make-list-ac)
              (:e ,recognizer))
            )))
     ((eq 'hash-table type-kind)
      (prog2$ (cw "NOTE: Hash table fields are not yet supported by defstobj+.~%")
              (mv nil
                  (list recognizer)
                  `((:e ,recognizer))
                  )))
     ((eq 'stobj-table type-kind)
      (prog2$ (cw "NOTE: Stobj table fields are not yet supported by defstobj+.~%")
              (mv nil
                  nil ;; (list recognizer)
                  nil
                  )))
     (t ;must be a scalar type (possibly TYPE is t)
      (let* (;; (initial-value (assoc-keyword-with-default :initially keyword-value-list nil))
             (field-type-name (type-spec-to-name type 'field-type))
             (accessor-fn (defstobj-fnname name :accessor :scalar renaming))
             (updater-fn (defstobj-fnname name :updater :scalar renaming))
             ;; todo: suppress these if they are 't:
             ;; (type-claim-for-val (translate-declaration-to-guard-gen element-type 'val t nil))
             (type-claim-for-v (translate-declaration-to-guard-gen type 'v t nil))
             (type-claim-for-accessor (translate-declaration-to-guard-gen type `(,accessor-fn ,stobj-name) t nil))
             )
        (mv `(;; Updating the scalar field preserves well-formedness:
              (defthm ,(pack$ top-recognizer '-of- updater-fn)
                (implies (and (,top-recognizer ,stobj-name)
                              ,type-claim-for-v)
                         (,top-recognizer (,updater-fn v ,stobj-name)))
                :hints (("Goal" :in-theory (enable ,top-recognizer ,updater-fn ,recognizer))))

              ;; Read-over-write rule:
              ;; proof uses nth-update-nth, which is built in
              (defthm ,(pack$ accessor-fn '-of- updater-fn)
                (equal (,accessor-fn (,updater-fn v ,stobj-name))
                       v)
                :hints (("Goal" :in-theory (enable ,updater-fn ,accessor-fn))))

              ;; Write-over-write rule:
              (defthm ,(pack$ updater-fn '-of- updater-fn)
                (equal (,updater-fn v2 (,updater-fn v1 ,stobj-name))
                       (,updater-fn v2 ,stobj-name))
                :hints (("Goal" :in-theory (enable ,updater-fn))))

              ;; The accessor of the scalar field returns a value of the appropriate type:
              ,@(and (not (equal type t)) ; rewrite rule would be illegal
                     `((defthm ,(pack$ field-type-name '-of- accessor-fn)
                         (implies (,top-recognizer ,stobj-name)
                                  ,type-claim-for-accessor)
                         :hints (("Goal" :in-theory (enable ,top-recognizer ,accessor-fn ,recognizer))))))

              ,@(interaction-theorems-for-scalar-field all-field-infos 0 stobj-name renaming field-num updater-fn)
              )
            (list recognizer accessor-fn updater-fn)
            `((:e ,recognizer))))))))

;; Returns (mv theorems function-names helper-theorem-names).
(defun theorems-and-names-for-defstobj-fields (field-infos field-num stobj-name top-recognizer renaming all-field-infos theorems-acc names-acc helper-theorem-names-acc state)
  (declare (xargs :mode :program
                  :stobjs state))
  (if (endp field-infos)
      (mv (reverse theorems-acc) (reverse names-acc) (reverse helper-theorem-names-acc))
    (mv-let (theorems names helper-theorem-names)
      (theorems-for-defstobj-field (first field-infos) field-num stobj-name top-recognizer renaming all-field-infos state)
      (theorems-and-names-for-defstobj-fields (rest field-infos)
                                              (+ 1 field-num)
                                              stobj-name top-recognizer renaming all-field-infos
                                              (append (reverse theorems) ; since the acc will get reversed at the very end
                                                      theorems-acc)
                                              (append (reverse names) ; since the acc will get reversed at the very end
                                                      names-acc)
                                              (append (reverse helper-theorem-names) ; since the acc will get reversed at the very end
                                                      helper-theorem-names-acc)
                                              state))))

;; Returns an event
;; Args may include the field info, :inline, :renaming, etc.
(defun defstobj+-fn (stobj-name args state)
  (declare (xargs :mode :program
                  :stobjs state))
  (mv-let (field-infos keyword-value-list)
    (split-keyword-args args)
    (let* ((renaming (cadr (assoc-keyword :renaming keyword-value-list)))
           ;; Make the renaming into an alist:
           ;; (renaming (pairlis$ (strip-cars renaming) (strip-cadrs renaming)))
           (top-recognizer (defstobj-fnname stobj-name :recognizer :top renaming))
           (creator (defstobj-fnname stobj-name :creator :top renaming)))
      (mv-let (theorems-for-fields names-for-fields helper-theorem-names) ; the names-for-fields include recognizers, accessors, updaters, etc.
        (theorems-and-names-for-defstobj-fields field-infos 0 stobj-name top-recognizer renaming field-infos nil nil nil state)
        `(encapsulate ()
           (local (include-book "kestrel/lists-light/resize-list" :dir :system))
           (local (include-book "kestrel/lists-light/make-list-ac" :dir :system))
           (local (include-book "kestrel/lists-light/update-nth" :dir :system))
           (local (include-book "kestrel/lists-light/nth" :dir :system))
           ;; (local (include-book "kestrel/lists-light/len" :dir :system))

           (defstobj ,stobj-name ,@args)

           (local (in-theory (disable
                              ;; Prevents making huge lists of copies of the default value:
                              make-list-ac
                              (:executable-counterpart make-list-ac)
                              len nth)))

           ;; Disable all names introduced by defstobj:
           (in-theory (disable ,top-recognizer ,creator ,@names-for-fields
                               (:e ,creator) ; can prevent creation of a potentially large array
                               ))

           ,@theorems-for-fields

           (local (defthm len-of-cons-for-defstobj+
                    (equal (len (cons x y))
                           (+ 1 (len y)))
                    :hints (("Goal" :in-theory '(len cdr-cons)))))

           ;; Has to come after the theorems-for-fields, since this needs rules about MAKE-LIST-AC.
           ;; The stobj creation function returns a well-formed stobj:
           (defthm ,(pack$ top-recognizer '-of- creator)
             (,top-recognizer (,creator))
             :hints (("Goal" :in-theory '(,top-recognizer
                                          ,creator
                                          ,@helper-theorem-names
                                          len-of-cons-for-defstobj+
                                          (:definition length)
                                          (:rewrite len-of-make-list-ac)
                                          (:rewrite nth-of-cons-constant-version)
                                          ;(:rewrite nth-0-cons) ; built in
                                          (:executable-counterpart nfix)
                                          (:executable-counterpart zp)
                                          (:executable-counterpart len))))))))))

;; A replacement for defstobj (except for certain unhandled features -- see
;; todos above) that disables most stobj-related functions and proves various
;; theorems about them.
(defmacro defstobj+ (name &rest args)
  `(make-event (defstobj+-fn ',name ',args state)))
