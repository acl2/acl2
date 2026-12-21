; JVM methods, including the method-info structure
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "JVM")

;; This book deals with our representation of JVM methods.
;; These structures are created by the class-file-parser.

;; (include-book "fields") ;for field-idp
(include-book "instructions")

;(include-book "method-designator-strings") ;todo merge into this book?
;(include-book "kestrel/sequences/defforall" :dir :system)
(include-book "kestrel/alists-light/lookup-eq" :dir :system) ; todo: just include the def?
(local (include-book "kestrel/alists-light/lookup-equal" :dir :system))
(local (include-book "kestrel/arithmetic-light/types" :dir :system))

(local (in-theory (disable strip-cars)))

(local
 (defthm keyword-listp-forward-to-true-listp
   (implies (acl2::keyword-listp x)
            (true-listp x))
   :hints (("Goal" :in-theory (enable acl2::keyword-listp)))))

(local
 (defthm keyword-listp-forward-to-eqlable-listp
   (implies (acl2::keyword-listp x)
            (eqlable-listp x))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable acl2::keyword-listp)))))

(in-theory (disable ;acl2::member-of-cons
                    ;acl2::subsetp-car-member
                    member-EQUAL)) ;for speed


;; Note that method-namep is defined in instructions.lisp


;compare program counters
(defund pc< (pc1 pc2) (declare (xargs :guard (and (pcp pc1) (pcp pc2)))) (< pc1 pc2))
(defund pc<= (pc1 pc2) (declare (xargs :guard (and (pcp pc1) (pcp pc2)))) (<= pc1 pc2))

;fixme replace the uses of + with something better like inc-pc?
(defthm pcp-of-+
  (implies (and (pcp pc1)
                (pcp pc2))
           (pcp (+ pc1 pc2)))
  :hints (("Goal" :in-theory (enable pcp))))

;these aren't true as stated, if the offset is too negative...
;; (defthm pcp-of-+-offset-version1
;;   (implies (and (pc-offsetp pc1)
;;                 (pcp pc2))
;;            (pcp (+ pc1 pc2)))
;;   :hints (("Goal" :in-theory (enable pcp))))

;; (defthm pcp-of-+-offset-version2
;;   (implies (and (pcp pc1)
;;                 (pc-offsetp pc2))
;;            (pcp (+ pc1 pc2)))
;;   :hints (("Goal" :in-theory (enable pcp))))

;fixme replace the uses of + with something better like inc-pc?
(defthm pcp-of-+-2
  (implies (and (inst-lengthp pc1)
                (pcp pc2))
           (pcp (+ pc1 pc2)))
  :hints (("Goal" :in-theory (enable pcp))))

(defthm pcp-of-+-2-ALT
  (implies (and (inst-lengthp pc1)
                (pcp pc2))
           (pcp (+ pc2 pc1)))
  :hints (("Goal" :in-theory (enable pcp))))

;; These end a basic block but not necessarily the whole method
(defconst *basic-block-enders*
  '(:return :areturn :ireturn :freturn :dreturn :lreturn
    :athrow
    :goto :goto_w
    :lookupswitch :tableswitch
    :ret ; legacy
    ;; todo: uncomment?:
    ;; :jsr :jsr_w ; legacy
    ))

;fixme check that relative jumps are in bounds (or at least don't go negative, which may be enough for now to show the PC is a natp)
;; PROGRAM is a list of (<pc> . <inst>) pairs
;; VALID-PCS is all the valid PCs in the current method (allowable jump targets)
;; todo: check that the last inst is a return?
(defund method-programp-aux (program next-pc valid-pcs)
  (declare (xargs :guard (and (pcp next-pc)
                              (true-listp valid-pcs)
                              (all-pcp valid-pcs))
                  :guard-hints (("Goal" :in-theory (enable pcp acl2::acl2-numberp-when-natp)))))
  (if (atom program)
      (null program)
    (let* ((entry (first program)))
      (and (consp entry)
           (let* ((pc (car entry))
                  (inst (cdr entry)))
             (and (equal pc next-pc)
                  (instructionp inst)
                  (jvm-instruction-okayp inst pc valid-pcs)
                  (if (consp (rest program))
                      ;; Is there are more instructions, we may or may not be
                      ;; at a basic-block-ender (we might be at the end of the
                      ;; basic block, but another basic block might come next):
                      t
                    ;; If there are no more instructions, we must be at a basic-block-ender:
                    (member-eq (instruction-opcode inst) *basic-block-enders*))
                  (method-programp-aux (rest program) (+ (inst-len inst) next-pc) valid-pcs)))))))

(defthm alistp-when-method-programp-aux
  (implies (method-programp-aux program next-pc valid-pcs)
           (alistp program))
  :hints (("Goal" :in-theory (enable method-programp-aux alistp))))

;rename!
(defthm integer-listp-of-strip-cars-when-method-programp-aux
  (implies (and (method-programp-aux program next-pc valid-pcs)
                (pcp next-pc))
           (all-pcp (strip-cars program)))
  :hints (("Goal" :in-theory (enable method-programp-aux strip-cars all-pcp))))

(local (include-book "kestrel/lists-light/member-equal" :dir :system))

(local
 (defthm method-programp-aux-key-property
   (implies (and (method-programp-aux program first-pc valid-pcs)
                 (member-equal pc (strip-cars program))
                 (not (member-equal (instruction-opcode (lookup-eq pc program)) *basic-block-enders*)))
            (member-equal (+ pc (inst-len (lookup-equal pc program)))
                          (strip-cars program)))
   :hints (("Goal" :induct (method-programp-aux program first-pc valid-pcs)
                   :expand ((strip-cars (cdr program))
                            (method-programp-aux program (car (car program))
                                                    valid-pcs)
                            (member-equal pc (strip-cars program))
                            (strip-cars program))
                   :in-theory (enable method-programp-aux ;lookup-equal assoc-equal ;jvm-instruction-okayp
                                      strip-cars
                                      )))))

;; (thm
;;  (implies (and (method-programp-aux program start-pc valid-pcs)
;;                (member-equal pc (strip-cars program)))
;;           (<= (caar program) pc))
;;  :hints (("Goal" :in-theory (enable method-programp-aux strip-cars))))

(defund ascendingp (vals)
  (declare (xargs :guard (integer-listp vals)))
  (if (endp vals)
      t
    (if (endp (rest vals))
        t
      (and (< (first vals) (first (rest vals)))
           (ascendingp (rest vals))))))

(defthm ascendingp-of-strip-cars-when-method-programp-aux
  (implies (method-programp-aux program start-pc valid-pcs)
           (ascendingp (strip-cars program)))
  :hints (("Goal" :expand (method-programp-aux (cdr program)
                                               (+ (car (car program))
                                                  (inst-len (cdr (car program))))
                                               valid-pcs)
                  :in-theory (enable method-programp-aux ascendingp strip-cars))))

(defthm jvm-instruction-okayp-of-lookup-equal-when-method-programp-aux
  (implies (and (method-programp-aux program start-pc valid-pcs)
                (<= start-pc pc)
                (member-equal pc (strip-cars program)))
           (jvm-instruction-okayp (lookup-equal pc program) pc valid-pcs))
  :hints (("Goal" :in-theory (enable method-programp-aux lookup-equal strip-cars))))

(defthm instructionp-of-lookup-equal-when-method-programp-aux
  (implies (and (method-programp-aux program start-pc valid-pcs)
                (<= start-pc pc)
                (member-equal pc (strip-cars program)))
           (instructionp (lookup-equal pc program)))
  :hints (("Goal" :in-theory (enable method-programp-aux lookup-equal strip-cars))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;todo: constrain to only apply to non-native methods?  should always be preceded by a check?
;; Recognizes the code for a method, a non-empty sequence of (<pc> . <inst>) pairs.
(defund method-programp (program)
  (declare (xargs :guard t))
  (and (consp program) ; the program cannot be empty
       (alistp program) ; needed for strip-cars ; todo: separate out the valid-pcs check from the rest?
       (let ((valid-pcs (strip-cars program)))
         (and (all-pcp valid-pcs) ; for the guard of method-programp-aux
              ;; the first instruction should be at PC 0:
              (method-programp-aux program 0 valid-pcs)))))

;; lets us show the next instruction is in the program
(defthm method-programp-key-property
  (implies (and (method-programp program)
                (member-equal pc (strip-cars program))
                (not (member-equal (instruction-opcode (lookup-eq pc program)) *basic-block-enders*)))
           (member-equal (+ pc (inst-len (lookup-eq pc program)))
                         (strip-cars program)))
  :hints (("Goal" :in-theory (enable method-programp))))

(defthm instructionp-of-lookup-equal-when-method-programp
  (implies (and (method-programp program)
                (natp pc) ;drop?
                (member-equal pc (strip-cars program)))
           (instructionp (lookup-equal pc program)))
  :hints (("Goal" :in-theory (enable method-programp))))

;todo: slow?
(defthm alistp-when-method-programp
  (implies (method-programp program)
           (alistp program))
  :hints (("Goal" :in-theory (enable method-programp alistp))))

(defthmd eqlable-listp-when-all-pcp
  (implies (all-pcp pcs)
           (equal (eqlable-listp pcs)
                  (true-listp pcs)))
  :hints (("Goal" :in-theory (enable eqlable-listp all-pcp))))

(defthm eqlable-listp-of-strip-cars-when-method-programp
  (implies (method-programp program)
           (eqlable-listp (strip-cars program)))
  :hints (("Goal" :in-theory (e/d (method-programp eqlable-listp-when-all-pcp)
                                  (integer-listp-of-strip-cars-when-method-programp-aux)))))

(defthm all-pcp-of-strip-cars-when-method-programp
  (implies (method-programp program)
           (all-pcp (strip-cars program)))
  :hints (("Goal" :in-theory (enable method-programp all-pcp))))

(local
 (defthm eqlable-alistp-when-alistp-and-all-pcp-of-strip-cars
   (implies (and (alistp x)
                 (all-pcp (strip-cars x)))
            (eqlable-alistp x))
   :hints (("Goal" :in-theory (enable all-pcp strip-cars)))))

(defthm eqlable-alistp-when-method-programp
  (implies (method-programp x)
           (eqlable-alistp x))
  :hints (("Goal" :in-theory (enable method-programp))))

(defun get-pcs-from-program (program)
  (declare (xargs :guard (method-programp program)))
  (strip-cars program))

(defun empty-program ()
  (declare (xargs :guard t))
  '((0 :return)))

(defthm method-programp-of-empty-program
  (method-programp (empty-program)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun exception-table-entryp (entry)
  (declare (xargs :guard t))
  (and (= 4 (len entry))
       (pcp (first entry)) ;"from" ;todo: check that this is a valid PC in the method
       (pcp (second entry)) ;"to" ;todo: check that this is a valid PC in the method
       (pcp (third entry)) ;"target" ;todo: check that this is a valid PC in the method
       (or (eq :any (fourth entry))
           (class-namep (fourth entry))) ;exception "type"
       ))

(defun all-exception-table-entryp (x)
  (declare (xargs :guard t))
  (if (atom x)
      t
      (and (jvm::exception-table-entryp (first x))
           (all-exception-table-entryp (rest x)))))

(defund exception-tablep (table)
  (declare (xargs :guard t))
  (and (true-listp table)
       (all-exception-table-entryp table)))

(defund local-variable-table-entryp (entry)
  (declare (xargs :guard t))
  (and (true-listp entry)
       (eql 5 (len entry))
       (let ((index (nth 0 entry))
             (start-pc (nth 1 entry))
             (end-pc (nth 2 entry))
             (name (nth 3 entry))
             (type (nth 4 entry)))
         (and (natp index)
              (pcp start-pc)
              (or (eql -1 end-pc) ;for empty range that starts at 0
                  (pcp end-pc))
              (stringp name)
              (typep type)))))

(defun all-local-variable-table-entryp (x)
  (declare (xargs :guard t))
  (if (atom x)
      t
      (and (jvm::local-variable-table-entryp (first x))
           (all-local-variable-table-entryp (rest x)))))

(defthm local-variable-table-entryp-of-car
  (implies (all-local-variable-table-entryp entries)
           (equal (jvm::local-variable-table-entryp (car entries))
                  (consp entries)))
  :hints (("Goal" :in-theory (enable all-local-variable-table-entryp))))

(defthm all-local-variable-table-entryp-of-remove-equal
  (implies (all-local-variable-table-entryp entries)
           (all-local-variable-table-entryp (remove-equal entry entries)))
  :hints (("Goal" :in-theory (enable remove-equal all-local-variable-table-entryp))))

(defthm all-local-variable-table-entryp-of-revappend
  (implies (and (all-local-variable-table-entryp entries)
                (all-local-variable-table-entryp acc))
           (all-local-variable-table-entryp (revappend entries acc)))
  :hints (("Goal" :in-theory (enable all-local-variable-table-entryp))))

(defthm all-local-variable-table-entryp-of-reverse
  (implies (all-local-variable-table-entryp entries)
           (all-local-variable-table-entryp (acl2::reverse entries)))
  :hints (("Goal" :in-theory (enable acl2::reverse))))

(defund local-variable-tablep (table)
  (declare (xargs :guard t))
  (and (true-listp table)
       (all-local-variable-table-entryp table)))

(defthm local-variable-tablep-of-cdr
  (implies (local-variable-tablep table)
           (local-variable-tablep (cdr table)))
  :hints (("Goal" :in-theory (enable local-variable-tablep))))

(defthm local-variable-tablep-forward-to-true-listp
  (implies (local-variable-tablep table)
           (true-listp table))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable local-variable-tablep))))

;returns (list name type) for the local, or nil
(defund lookup-in-local-variable-table (localnum pc local-variable-table)
  (declare (xargs :guard (and (local-variable-tablep local-variable-table)
                              (natp localnum)
                              (natp pc))
                  :guard-hints (("Goal" :in-theory (enable local-variable-tablep
                                                           local-variable-table-entryp)))))
  (if (endp local-variable-table)
      nil
    (let* ((entry (first local-variable-table))
           (slot (nth 0 entry))
           (start-pc (nth 1 entry))
           (end-pc (nth 2 entry))
           (name (nth 3 entry))
           (type (nth 4 entry)))
      (if (and (eql localnum slot)
               (<= start-pc pc)
               (<= pc end-pc))
          (list name type)
        (lookup-in-local-variable-table localnum pc (rest local-variable-table))))))

(defthm stringp-of-car-of-lookup-in-local-variable-table
  (implies (and (local-variable-tablep local-variable-table)
                (lookup-in-local-variable-table localnum pc local-variable-table))
           (stringp (car (lookup-in-local-variable-table localnum pc local-variable-table))))
  :hints (("Goal" :in-theory (enable local-variable-tablep
                                     lookup-in-local-variable-table
                                     local-variable-table-entryp))))

;;The keys in the method-info alist must be in this list:
(defconst *method-info-keys*
  '(:access-flags
    ;; info from the descriptor:
    :parameter-types
    :return-type
    ;; attributes (or portions thereof):
    :program ;; part of the Code attribute, rename this to :code?
    :max-locals ;; part of the Code attribute
    :exception-table ;; part of the Code attribute
    :line-number-table
    :local-variable-table
    ))

;recognizer for a well formed method-info object
(defund method-infop (method-info)
  (declare (xargs :guard t))
  (and (alistp method-info)
       (acl2::subsetp-eq (strip-cars method-info) *method-info-keys*)
       (let ((access-flags (lookup-eq :access-flags method-info)))
         (and (acl2::keyword-listp access-flags)
              (acl2::no-duplicatesp access-flags)
              (acl2::subsetp-eq access-flags '(:acc_public
                                               :acc_private
                                               :acc_protected
                                               :acc_static
                                               :acc_final
                                               :acc_synchronized
                                               :acc_bridge
                                               :acc_varargs
                                               :acc_native
                                               :acc_abstract
                                               :acc_strict
                                               :acc_synthetic))
              ;; The program is a well-formed program iff the method is not native or abstract (in either case, it would have no program).
              (if (and (not (member-eq :acc_native access-flags))
                       (not (member-eq :acc_abstract access-flags)))
                  (method-programp (lookup-eq :program method-info))
                (eq :no-program  (lookup-eq :program method-info)))
              (return-typep (lookup-eq :return-type method-info))
              (true-listp (lookup-eq :parameter-types method-info))
              (all-typep (lookup-eq :parameter-types method-info))
              (let ((max-locals (lookup-eq :max-locals method-info)))
                (or (not max-locals) (natp max-locals)))
              (local-variable-tablep (lookup-equal :local-variable-table method-info))
              ;; fixme something about the line-number-table
              (exception-tablep (lookup-eq :exception-table method-info))))))

;nil should not be a method-info, so that we can use it to indicate failure (failure to look up a method's info)
(defthm not-method-infop-of-nil
  (not (method-infop nil)))

(defthm method-infop-forward-to-true-listp
  (implies (method-infop method-info)
           (true-listp method-info))
  :rule-classes ((:forward-chaining))
  :hints (("Goal" :in-theory (enable method-infop))))

(defthm method-infop-forward-to-true-listp-of-lookup-eq
  (implies (method-infop method-info)
           (true-listp (lookup-equal :access-flags method-info)))
  :rule-classes ((:forward-chaining))
  :hints (("Goal" :in-theory (enable method-infop))))

(defthm method-infop-forward-to-alistp
  (implies (method-infop method-info)
           (alistp method-info))
  :rule-classes ((:forward-chaining))
  :hints (("Goal" :in-theory (enable method-infop))))

(defthmd alistp-when-method-infop
  (implies (method-infop method-info)
           (alistp method-info))
  :hints (("Goal" :in-theory (enable method-infop))))

(defthm exception-tablep-of-lookup-equal-of-exception-table
  (implies (method-infop method-info)
           (exception-tablep (lookup-equal :exception-table method-info)))
  :hints (("Goal" :in-theory (enable method-infop))))

(defund method-access-flags (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (lookup-eq :access-flags method-info))

(defthm true-listp-of-method-access-flags-forward
  (implies (method-infop method-info)
           (true-listp (method-access-flags method-info)))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable method-infop method-access-flags))))

;; TODO: bool-fix these?

(defun method-publicp (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (member-eq :acc_public (method-access-flags method-info)))

(defun method-privatep (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (member-eq :acc_private (method-access-flags method-info)))

(defun method-protectedp (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (member-eq :acc_protected (method-access-flags method-info)))

(defun method-synchronizedp (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (member-eq :acc_synchronized (method-access-flags method-info)))

(defun method-staticp (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (member-eq :acc_static (method-access-flags method-info)))

(defun method-nativep (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (member-eq :acc_native (method-access-flags method-info)))

(defun method-abstractp (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (member-eq :acc_abstract (method-access-flags method-info)))

(defund method-program (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (lookup-eq :program method-info))

(defthm method-program-of-acons
  (equal (method-program (acons key val alist))
         (if (equal key :program)
             val
           (method-program alist)))
  :hints (("Goal" :in-theory (enable method-program))))

(defun exception-table (method-info)
  (declare (xargs :guard (method-infop method-info)))
  (lookup-eq :exception-table method-info))

(defthm method-programp-of-method-program
  (implies (and (method-infop method-info)
                (not (method-nativep method-info))
                (not (method-abstractp method-info)))
           (method-programp (method-program method-info)))
  :hints (("Goal" :in-theory (enable method-infop method-program method-access-flags))))

;this could/should include a method-id?
;a method "designator" is everything we need to uniquely designate a method by "name" (i.e., its class name, method name, and string descriptor)
(defund method-designatorp (obj)
  (declare (xargs :guard t))
  (and (equal 3 (len obj))
       (true-listp obj)
       (class-namep (first obj))
       (method-namep (second obj))
       (method-descriptorp (third obj))))

(defund make-method-designator (class-name method-name method-descriptor)
  (declare (xargs :guard t)) ;fixme do better?
  (list class-name method-name method-descriptor))

(defthm method-designatorp-of-make-method-designator
  (equal (method-designatorp (make-method-designator class-name method-name method-descriptor))
         (and (class-namep class-name)
              (method-namep method-name)
              (method-descriptorp method-descriptor)))
  :hints (("Goal" :in-theory (enable method-designatorp make-method-designator))))

(defthm method-designatorp-forward-to-length-claim
  (implies (method-designatorp method-designator)
           (equal 3 (len method-designator)))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable method-designatorp))))

(defthm class-namep-of-car-when-method-designatorp
  (implies (method-designatorp x)
           (class-namep (car x)))
  :hints (("Goal" :in-theory (enable method-designatorp))))

(defthm method-namep-of-cadr-when-method-designatorp
  (implies (method-designatorp x)
           (method-namep (cadr x)))
  :hints (("Goal" :in-theory (enable method-designatorp))))

;todo: make named accesors for these
(defthm method-descriptorp-of-caddr-when-method-designatorp
  (implies (method-designatorp x)
           (method-descriptorp (caddr x)))
  :hints (("Goal" :in-theory (enable method-designatorp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;Make a dummy method with the given program.  Makes it static so we don't have
;to provide an instance.
(defun make-dummy-method-info (program)
  (declare (xargs :guard t)) ;todo
  `((:access-flags . (:acc_static))
    (:program . ,program)
    ;(:parameter-types . nil) ;todo: think about this (the parameter types are used for much) hmmm.  we could move them and the return type to a meta-data section of the method-info (also the local variable table and line number table -- the jvm model doesn't use any of that for anything important)
    (:return-type . :void) ;i guess this is okay
    (:max-locals . 0)
    ;(:local-variable-table . nil)
    ;(:line-number-table . nil)
    ;(:exception-table . nil)
    ))

(defthm method-infop-of-make-dummy-method-info
  (implies (method-programp program)
           (method-infop (make-dummy-method-info program)))
  :hints (("Goal" :in-theory (enable method-infop strip-cars))))

(defthm true-listp-of-lookup-equal-of-parameter-type-when-method-infop
  (implies (method-infop method-info)
           (true-listp (lookup-equal :parameter-types method-info)))
  :hints (("Goal" :in-theory (enable method-infop))))

(defthm all-typep-of-lookup-equal-of-parameter-type-when-method-infop
  (implies (method-infop method-info)
           (all-typep (lookup-equal :parameter-types method-info)))
  :hints (("Goal" :in-theory (enable method-infop))))

(defthm local-variable-tablep-of-lookup-equal-of-parameter-type-when-method-infop
  (implies (method-infop method-info)
           (local-variable-tablep (lookup-equal :local-variable-table method-info)))
  :hints (("Goal" :in-theory (enable method-infop))))
