; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../loans")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the states of borrow checking and of the operations on them.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Which kinds of loans conflict with which kinds of accesses.

(defun conflicts (access)
  (list (loan-kind-conflicts-p (loan-kind-shared) access)
        (loan-kind-conflicts-p (loan-kind-mut) access)
        (loan-kind-conflicts-p (loan-kind-reserved) access)
        (loan-kind-conflicts-p (loan-kind-guard) access)))

(assert! (equal (conflicts (access-kind-read)) '(nil t nil nil)))
(assert! (equal (conflicts (access-kind-reserve)) '(nil t t nil)))
(assert! (equal (conflicts (access-kind-activate)) '(t t t t)))
(assert! (equal (conflicts (access-kind-write)) '(t t t t)))
(assert! (equal (conflicts (access-kind-move)) '(t t t nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A small borrow checker, to test the operations on programs.
; A program is a list of these statements:
;
; (:param X TYPE INDEX)   a parameter that is a name; the index is
;                         that of the first of the caller's origins in it
; (:let X TYPE EXPR)      let mut X: TYPE = EXPR;
; (:set PLACE EXPR)       PLACE = EXPR;
; (:use PLACE)            let _y = PLACE;, which copies the value
; (:activate PLACE)       a call, for which PLACE was reserved
; (:end X)                the end of the storage of X
; (:if STMTS STMTS X ...) if c { STMTS } else { STMTS },
;                         after which the locals X ... are used
;                         with the values that they have there
; (:loop STMTS)           while c { STMTS }
;
; The expressions are (:int), (:shared PLACE), (:mut PLACE), (:guard PLACE),
; (:reserved PLACE), (:copy PLACE), and (:move PLACE).
; A place is a list of the name of a local and of steps:
; :deref, :index, a number for a field, and (:element I).
; The types are :u8, (:ref TYPE), (:mut TYPE), (:array TYPE),
; (:tuple TYPE ...), and :struct for a struct that is not Copy.
;
; The value of an expression is put in a temporary,
; whose origins then flow into those of the place.
; A variable of this checker is (X TYPE ORIGINS),
; with the origins of the references in its type.
; The rules are those of Polonius.

(program)

(mutual-recursion
 (defun test-type (type)
   (cond ((eq type :u8) (type-integer (integer-type-u8)))
         ((eq type :struct) (type-struct "T"))
         (t (case (car type)
              (:ref (make-type-reference :mut nil
                                         :type (test-type (cadr type))))
              (:mut (make-type-reference :mut t
                                         :type (test-type (cadr type))))
              (:array (make-type-array :type (test-type (cadr type))
                                       :length 2))
              (otherwise (type-tuple (test-type-list (cdr type))))))))
 (defun test-type-list (types)
   (if (endp types)
       nil
     (cons (test-type (car types))
           (test-type-list (cdr types))))))

(defun type-and-origins-after (step type origins)
  (type-case
   type
   :reference (mv type.type (cdr origins))
   :array (mv type.type origins)
   :tuple (mv (nth step type.elements)
              (nthcdr (type-list-references (take step type.elements))
                      origins))
   :otherwise (mv (type-integer (integer-type-u8)) origins)))

; The steps of a place, its type, the origins of its references,
; the origins of the references through which a borrow of the place goes,
; and whether one of these references is shared.
; What comes before a shared reference does not matter for the borrow.

(defun walk-steps (steps type origins through sharedp)
  (if (endp steps)
      (mv nil type origins through sharedp)
    (b* ((step (car steps))
         ((mv next-type next-origins)
          (type-and-origins-after step type origins))
         (derefp (eq step :deref))
         (shared-deref-p (and derefp
                              (not (type-reference->mut type))))
         (next-through (cond (shared-deref-p (list (car origins)))
                             (derefp (cons (car origins) through))
                             (t through)))
         ((mv next-steps type origins through sharedp)
          (walk-steps (cdr steps)
                      next-type
                      next-origins
                      next-through
                      (or sharedp shared-deref-p)))
         (static-step
          (cond (derefp (static-step-dereference))
                ((eq step :index) (static-step-any-element))
                ((natp step) (static-step-part (pointer-step-field step)))
                (t (static-step-part (pointer-step-element (cadr step)))))))
      (mv (cons static-step next-steps) type origins through sharedp))))

(defun test-variable (name)
  (make-stack-variable-local :name name :node nil))

(defun walk-place (place vars)
  (b* ((var (assoc-equal (car place) vars))
       ((mv steps type origins through sharedp)
        (walk-steps (cdr place) (cadr var) (caddr var) nil nil)))
    (mv (make-static-place :variable (test-variable (car place))
                           :steps steps)
        type
        origins
        through
        sharedp)))

(defconst *temporary* (stack-variable-temporary nil))

; No type in these tests has more references than this.

(defconst *temporary-origins* (stack-variable-origins *temporary* 0 5))

; These give an error or nil, and the new state.

(defun check-access (place kind shallow st)
  (b* ((access (make-place-access :place place :kind kind :shallow shallow)))
    (mv (if (borrow-state-access-allowed-p access st) nil :caller)
        (borrow-state-access access st))))

(defun check-use (place kind st)
  (b* (((when (borrow-state-lost-p (static-place->variable place) st))
        (mv :lost st))
       ((when (borrow-state-moved-p place st)) (mv :moved st)))
    (check-access place kind nil st)))

(defun add-flows-from (origins to st)
  (if (endp origins)
      st
    (add-flows-from (cdr origins)
                    to
                    (borrow-state-add-flow (car origins) to st))))

(defun check-borrow (place access loan mutual vars st)
  (b* (((mv place type origins through sharedp) (walk-place place vars))
       ((mv error st) (check-use place access st))
       ((when error) (mv error st))
       (loan (make-loan-borrow :place place :kind loan))
       (st (if sharedp
               st
             (borrow-state-add-loan (car *temporary-origins*) loan st)))
       (st (add-flows-from through (car *temporary-origins*) st))
       (flows (type-flows type origins (cdr *temporary-origins*) mutual)))
    (mv nil
        (borrow-state-add-type-flows flows (borrow-rules-polonius) st))))

(defun check-value (place access vars st)
  (b* (((mv place type origins & &) (walk-place place vars))
       ((mv error st) (check-use place access st))
       ((when error) (mv error st))
       (flows (type-flows type origins *temporary-origins* nil))
       (st (borrow-state-add-type-flows flows (borrow-rules-polonius) st)))
    (mv nil
        (if (access-kind-case access :move)
            (borrow-state-move place st)
          st))))

(defun check-expression (expr vars st)
  (b* ((place (cadr expr))
       (read (access-kind-read))
       (write (access-kind-write))
       (reserve (access-kind-reserve)))
    (case (car expr)
      (:int (mv nil st))
      (:shared (check-borrow place read (loan-kind-shared) nil vars st))
      (:guard (check-borrow place read (loan-kind-guard) nil vars st))
      (:mut (check-borrow place write (loan-kind-mut) t vars st))
      (:reserved (check-borrow place reserve (loan-kind-reserved) t vars st))
      (:copy (check-value place read vars st))
      (otherwise (check-value place (access-kind-move) vars st)))))

(defun check-assignment (place newp expr vars st)
  (b* (((mv error st) (check-expression expr vars st))
       ((when error) (mv error st))
       (wholep (endp (cdr place)))
       ((mv place type origins & &) (walk-place place vars))
       (var (static-place->variable place))
       ((when (and (not wholep)
                   (borrow-state-lost-p var st)))
        (mv :lost st))
       ((unless (borrow-state-assignable-p place st)) (mv :moved st))
       ((mv error st) (if newp
                          (mv nil st)
                        (check-access place (access-kind-write) t st)))
       ((when error) (mv error st))
       ((when (borrow-state-lost-p *temporary* st)) (mv :lost st))
       (st (if wholep
               (borrow-state-renew-variable var st)
             (borrow-state-renew-place place st)))
       (flows (type-flows type *temporary-origins* origins nil))
       (st (borrow-state-add-type-flows flows (borrow-rules-polonius) st))
       (st (borrow-state-renew-variable *temporary* st)))
    (mv (if (borrow-state-caller-valid-p st) nil :caller)
        st)))

(defun caller-origins-from (index count)
  (if (zp count)
      nil
    (cons (origin-caller index)
          (caller-origins-from (1+ index) (1- count)))))

(defun local-origins (names)
  (if (endp names)
      nil
    (append (stack-variable-origins (test-variable (car names)) 0 5)
            (local-origins (cdr names)))))

; These also give the variables in scope after the statements.

(mutual-recursion

 (defun check-statement (stmt vars st)
   (case (car stmt)
     (:param
      (b* (((list name type index) (cdr stmt))
           (origins (caller-origins-from index 5))
           (var (list name (test-type type) origins)))
        (mv nil (cons var vars) st)))
     (:let
      (b* (((list name type expr) (cdr stmt))
           (origins (stack-variable-origins (test-variable name) 0 5))
           (vars (cons (list name (test-type type) origins) vars))
           ((mv error st) (check-assignment (list name) t expr vars st)))
        (mv error vars st)))
     (:set
      (b* (((list place expr) (cdr stmt))
           ((mv error st) (check-assignment place nil expr vars st)))
        (mv error vars st)))
     (:use
      (b* (((mv place & & & &) (walk-place (cadr stmt) vars))
           ((mv error st) (check-use place (access-kind-read) st)))
        (mv error vars st)))
     (:activate
      (b* (((mv place & & & &) (walk-place (cadr stmt) vars))
           ((mv error &) (check-access place (access-kind-activate) nil st)))
        (mv error vars (borrow-state-activate place st))))
     (:end
      (b* ((var (test-variable (cadr stmt)))
           (place (static-place-of-variable var))
           ((mv error st) (check-access place (access-kind-write) t st)))
        (mv error vars (borrow-state-renew-variable var st))))
     (:if
      (b* (((list* stmts1 stmts2 names) (cdr stmt))
           ((mv error1 & st1) (check-statements stmts1 vars st))
           ((mv error2 & st2) (check-statements stmts2 vars st))
           (live (set::mergesort (local-origins names))))
        (mv (or error1 error2)
            vars
            (borrow-state-combine live
                                  (borrow-rules-polonius)
                                  (borrow-state-join st1 st2)))))
     (otherwise
      (b* (((mv error st) (check-loop (cadr stmt) vars st)))
        (mv error vars st)))))

 (defun check-statements (stmts vars st)
   (b* (((when (endp stmts)) (mv nil vars st))
        ((mv error vars st) (check-statement (car stmts) vars st))
        ((when error) (mv error vars st)))
     (check-statements (cdr stmts) vars st)))

 (defun check-loop (stmts vars st)
   (b* (((mv error & st1) (check-statements stmts vars st))
        ((when error) (mv error st1))
        ((when (borrow-state-included-p st1 st)) (mv nil st)))
     (check-loop stmts vars (borrow-state-join st st1)))))

; The result is :ok, or the first error:
; :lost for the use of a lost variable, :moved for that of a moved place,
; and :caller for a conflict with what the caller has.
; The references are those in the types of the parameters.

(defun check-program (references stmts)
  (b* (((mv error & &)
        (check-statements stmts nil (borrow-state-initial references))))
    (or error :ok)))

(logic)

(defmacro check (result &rest stmts)
  `(assert! (equal (check-program 0 ',stmts) ,result)))

(defmacro check-function (references result &rest stmts)
  `(assert! (equal (check-program ,references ',stmts) ,result)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The results below are those of rustc 1.87.0 and 1.100.0
; with Polonius (-Zpolonius=legacy), where nothing else is said.

; The example in the documentation of the loans,
; with the use of q, and without it.

(defconst *example*
  '((:let "a" :u8 (:int))
    (:let "b" :u8 (:int))
    (:let "p" (:ref :u8) (:shared ("a")))
    (:let "q" (:ref :u8) (:copy ("p")))
    (:let "r" (:mut (:ref :u8)) (:mut ("p")))
    (:set ("r" :deref) (:shared ("b")))
    (:set ("a") (:int))
    (:set ("p") (:shared ("b")))
    (:use ("p" :deref))))

(assert! (equal (check-program 0 *example*) :ok))

(assert! (equal (check-program 0 (append *example* '((:use ("q" :deref)))))
                :lost))

;;;;;;;;;;;;;;;;;;;;

; Conflicts.

; let r = &a; a = 2; *r
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:set ("a") (:int))
       (:use ("r" :deref)))

; let r = &a; let s = &a; *r
(check :ok
       (:let "a" :u8 (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:let "s" (:ref :u8) (:shared ("a")))
       (:use ("r" :deref)))

; let r = &mut a; let y = a; *r
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:use ("a"))
       (:use ("r" :deref)))

; let r = &mut t.0; t.1 = 2; *r
(check :ok
       (:let "t" (:tuple :u8 :u8) (:int))
       (:let "r" (:mut :u8) (:mut ("t" 0)))
       (:set ("t" 1) (:int))
       (:use ("r" :deref)))

; r = { let x = 5; &x }; *r
(check :lost
       (:let "r" (:ref :u8) (:int))
       (:let "x" :u8 (:int))
       (:set ("r") (:shared ("x")))
       (:end "x")
       (:use ("r" :deref)))

; let r = &a; a = 2; r = &b; *r
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:set ("a") (:int))
       (:set ("r") (:shared ("b")))
       (:use ("r" :deref)))

; A variable is lost as a whole:
; let t = (&a, &b); a = 2; *t.1
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:let "s" (:ref :u8) (:shared ("b")))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:set ("t" 0) (:copy ("r")))
       (:set ("t" 1) (:copy ("s")))
       (:set ("a") (:int))
       (:use ("t" 1 :deref)))

; but what was copied out of it is not:
; let t = (&a, &b); let q = t.1; a = 2; *q
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:let "s" (:ref :u8) (:shared ("b")))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:set ("t" 0) (:copy ("r")))
       (:set ("t" 1) (:copy ("s")))
       (:let "q" (:ref :u8) (:copy ("t" 1)))
       (:set ("a") (:int))
       (:use ("q" :deref)))

; The elements of an array have one origin:
; let t = [&a, &b]; let [_, q] = t; a = 2; *q
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:array (:ref :u8)) (:int))
       (:set ("t" :index) (:shared ("a")))
       (:set ("t" :index) (:shared ("b")))
       (:let "q" (:ref :u8) (:copy ("t" (:element 1))))
       (:set ("a") (:int))
       (:use ("q" :deref)))

; Assigning a part of a lost variable uses the variable:
; let t = (&a, 1); a = 2; t.0 = &b
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) :u8) (:int))
       (:set ("t" 0) (:shared ("a")))
       (:set ("a") (:int))
       (:set ("t" 0) (:shared ("b"))))

;;;;;;;;;;;;;;;;;;;;

; Flows.

; let r2 = r1; let rr = &mut r1; *rr = &b; b = 3; *r2
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r1" (:ref :u8) (:shared ("a")))
       (:let "r2" (:ref :u8) (:copy ("r1")))
       (:let "rr" (:mut (:ref :u8)) (:mut ("r1")))
       (:set ("rr" :deref) (:shared ("b")))
       (:set ("b") (:int))
       (:use ("r2" :deref)))

; let r2 = r1; r1 = &b; b = 3; *r2
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r1" (:ref :u8) (:shared ("a")))
       (:let "r2" (:ref :u8) (:copy ("r1")))
       (:set ("r1") (:shared ("b")))
       (:set ("b") (:int))
       (:use ("r2" :deref)))

; let r2 = t.0; t.0 = &b; b = 3; *r2
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) :u8) (:int))
       (:set ("t" 0) (:shared ("a")))
       (:let "r2" (:ref :u8) (:copy ("t" 0)))
       (:set ("t" 0) (:shared ("b")))
       (:set ("b") (:int))
       (:use ("r2" :deref)))

; The flow is only from what is copied:
; let r1 = r0; let rr = &mut r1; *rr = &b; b = 3; *r0
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r0" (:ref :u8) (:shared ("a")))
       (:let "r1" (:ref :u8) (:copy ("r0")))
       (:let "rr" (:mut (:ref :u8)) (:mut ("r1")))
       (:set ("rr" :deref) (:shared ("b")))
       (:set ("b") (:int))
       (:use ("r0" :deref)))

; Under a shared reference there is no flow back:
; let q = { let r = &p; *r }; p = &b; *q
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "p" (:ref :u8) (:shared ("a")))
       (:let "r" (:ref (:ref :u8)) (:shared ("p")))
       (:let "q" (:ref :u8) (:copy ("r" :deref)))
       (:end "r")
       (:set ("p") (:shared ("b")))
       (:set ("b") (:int))
       (:use ("q" :deref)))

; let rr = &mut t.1; *rr = &b; b = 3; *t.1
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:let "rr" (:mut (:ref :u8)) (:mut ("t" 1)))
       (:set ("rr" :deref) (:shared ("b")))
       (:set ("b") (:int))
       (:use ("t" 1 :deref)))

; let rr = &mut t.1; *rr = &b; let q = t.0; b = 3; *q
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:let "rr" (:mut (:ref :u8)) (:mut ("t" 1)))
       (:set ("rr" :deref) (:shared ("b")))
       (:let "q" (:ref :u8) (:copy ("t" 0)))
       (:set ("b") (:int))
       (:use ("q" :deref)))

; Each element of a tuple has its own origin, also when the tuple is copied:
; let t = (&a, &b); let u = t; let q = u.1; b = 3; *q, and with a = 3
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:set ("t" 0) (:shared ("a")))
       (:set ("t" 1) (:shared ("b")))
       (:let "u" (:tuple (:ref :u8) (:ref :u8)) (:copy ("t")))
       (:let "q" (:ref :u8) (:copy ("u" 1)))
       (:set ("b") (:int))
       (:use ("q" :deref)))
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:set ("t" 0) (:shared ("a")))
       (:set ("t" 1) (:shared ("b")))
       (:let "u" (:tuple (:ref :u8) (:ref :u8)) (:copy ("t")))
       (:let "q" (:ref :u8) (:copy ("u" 1)))
       (:set ("a") (:int))
       (:use ("q" :deref)))

; let rr = &mut t; (*rr).1 = &b; let q = t.1; b = 3; *q, and with t.0
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:let "rr" (:mut (:tuple (:ref :u8) (:ref :u8))) (:mut ("t")))
       (:set ("rr" :deref 1) (:shared ("b")))
       (:let "q" (:ref :u8) (:copy ("t" 1)))
       (:set ("b") (:int))
       (:use ("q" :deref)))
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:ref :u8) (:ref :u8)) (:int))
       (:let "rr" (:mut (:tuple (:ref :u8) (:ref :u8))) (:mut ("t")))
       (:set ("rr" :deref 1) (:shared ("b")))
       (:let "q" (:ref :u8) (:copy ("t" 0)))
       (:set ("b") (:int))
       (:use ("q" :deref)))

; The flows for the type (&u8, &mut [&u8; 2], & &u8),
; from the origins 0 to 4 of p into those of q.

(defconst *p* (make-stack-variable-local :name "p" :node nil))

(defconst *q* (make-stack-variable-local :name "q" :node nil))

(defun p (index)
  (make-origin-variable :variable *p* :index index))

(defun q (index)
  (make-origin-variable :variable *q* :index index))

(assert! (equal (type-flows (test-type '(:tuple (:ref :u8)
                                                (:mut (:array (:ref :u8)))
                                                (:ref (:ref :u8))))
                            (stack-variable-origins *p* 0 5)
                            (stack-variable-origins *q* 0 5)
                            nil)
                (list (type-flow (p 0) (q 0) nil)
                      (type-flow (p 1) (q 1) nil)
                      (type-flow (p 2) (q 2) t)
                      (type-flow (p 3) (q 3) nil)
                      (type-flow (p 4) (q 4) nil))))

; With the essential rules, a flow in one direction gives the loans of now
; and is not recorded; one in both directions is recorded in both.

(assert! (b* ((loan (loan-caller 0))
              (essential (borrow-rules-essential))
              (st (borrow-state-add-loan (p 0) loan (borrow-state-empty)))
              (st1 (borrow-state-add-type-flow (type-flow (p 0) (q 0) nil)
                                               essential
                                               st))
              (st2 (borrow-state-add-type-flow (type-flow (p 0) (q 0) t)
                                               essential
                                               st)))
           (and (set::in (origin-loan (q 0) loan) (borrow-state->loans st1))
                (equal (borrow-state->flows st1) nil)
                (set::in (origin-loan (q 0) loan) (borrow-state->loans st2))
                (set::in (origin-flow (p 0) (q 0)) (borrow-state->flows st2))
                (set::in (origin-flow (q 0) (p 0))
                         (borrow-state->flows st2)))))

; Combining goes through a chain of origins in any order:
; the flows from q into p, from p to r, and from r into s
; give the one from q to s if p and r are live.

(assert! (b* ((r (origin-caller 1))
              (s (origin-caller 2))
              (flows (set::mergesort (list (origin-flow (q 0) (p 0))
                                           (origin-flow (p 0) r)
                                           (origin-flow r s))))
              (st (change-borrow-state (borrow-state-empty) :flows flows))
              (rules (borrow-rules-polonius))
              (both (borrow-state-combine (set::mergesort (list (p 0) r))
                                          rules
                                          st))
              (one (borrow-state-combine (list (p 0)) rules st)))
           (and (set::in (origin-flow (q 0) s) (borrow-state->flows both))
                (set::in (origin-flow (q 0) r) (borrow-state->flows one))
                (not (set::in (origin-flow (q 0) s)
                              (borrow-state->flows one))))))

; A loan that is given to an origin also goes to those into which it flows.

(assert! (b* ((loan (make-loan-borrow
                     :place (static-place-of-variable
                             (make-stack-variable-local :name "a" :node nil))
                     :kind (loan-kind-shared)))
              (st (borrow-state-add-flow (p 0) (q 0) (borrow-state-empty)))
              (st (borrow-state-add-loan (p 0) loan st)))
           (and (set::in (origin-loan (p 0) loan) (borrow-state->loans st))
                (set::in (origin-loan (q 0) loan) (borrow-state->loans st)))))

;;;;;;;;;;;;;;;;;;;;

; Borrows through references.

; let p = &mut *r; *r = 1; *p
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "p" (:mut :u8) (:mut ("r" :deref)))
       (:set ("r" :deref) (:int))
       (:use ("p" :deref)))

; let p = &mut *r; a = 1; *p
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "p" (:mut :u8) (:mut ("r" :deref)))
       (:set ("a") (:int))
       (:use ("p" :deref)))

; let p = &mut *r; r = &mut b; *r = 1; *p
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "p" (:mut :u8) (:mut ("r" :deref)))
       (:set ("r") (:mut ("b")))
       (:set ("r" :deref) (:int))
       (:use ("p" :deref)))

; let p = &mut *t.0; t.0 = &mut b; *t.0 = 1; *p
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:tuple (:mut :u8) :u8) (:int))
       (:set ("t" 0) (:mut ("a")))
       (:let "p" (:mut :u8) (:mut ("t" 0 :deref)))
       (:set ("t" 0) (:mut ("b")))
       (:set ("t" 0 :deref) (:int))
       (:use ("p" :deref)))

; let p = &mut *t[0]; t[0] = &mut b; *t[0] = 1; *p
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "t" (:array (:mut :u8)) (:int))
       (:set ("t" :index) (:mut ("a")))
       (:let "p" (:mut :u8) (:mut ("t" :index :deref)))
       (:set ("t" :index) (:mut ("b")))
       (:set ("t" :index :deref) (:int))
       (:use ("p" :deref)))

; let p = { let r = &mut a; &mut *r }; *p
(check :ok
       (:let "a" :u8 (:int))
       (:let "p" (:mut :u8) (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:set ("p") (:mut ("r" :deref)))
       (:end "r")
       (:use ("p" :deref)))

; let p = { let mut r = &mut a; let rr = &mut r; &mut **rr }; *p
(check :lost
       (:let "a" :u8 (:int))
       (:let "p" (:mut :u8) (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "rr" (:mut (:mut :u8)) (:mut ("r")))
       (:set ("p") (:mut ("rr" :deref :deref)))
       (:end "rr")
       (:end "r")
       (:use ("p" :deref)))

; let p = { let r = &a; let rr = &r; &**rr }; *p
(check :ok
       (:let "a" :u8 (:int))
       (:let "p" (:ref :u8) (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:let "rr" (:ref (:ref :u8)) (:shared ("r")))
       (:set ("p") (:shared ("rr" :deref :deref)))
       (:end "rr")
       (:end "r")
       (:use ("p" :deref)))

;;;;;;;;;;;;;;;;;;;;

; Moves.

; let r = &mut a; let s = r; *r
(check :moved
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "s" (:mut :u8) (:move ("r")))
       (:use ("r" :deref)))

; let r = &mut a; let p = &mut *r; let s = r; *p
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "p" (:mut :u8) (:mut ("r" :deref)))
       (:let "s" (:mut :u8) (:move ("r")))
       (:use ("p" :deref)))

; let r = &mut a; let s = r; r = &mut b; *r; *s
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "s" (:mut :u8) (:move ("r")))
       (:set ("r") (:mut ("b")))
       (:use ("r" :deref))
       (:use ("s" :deref)))

; let x = t.0; let y = t.1;
(check :ok
       (:let "t" (:tuple :struct :struct) (:int))
       (:let "x" :struct (:move ("t" 0)))
       (:let "y" :struct (:move ("t" 1))))

; let x = t.0; let y = t;
(check :moved
       (:let "t" (:tuple :struct :struct) (:int))
       (:let "x" :struct (:move ("t" 0)))
       (:let "y" (:tuple :struct :struct) (:move ("t"))))

; let x = t.0; t.0 = T(3); let y = t;
(check :ok
       (:let "t" (:tuple :struct :struct) (:int))
       (:let "x" :struct (:move ("t" 0)))
       (:set ("t" 0) (:int))
       (:let "y" (:tuple :struct :struct) (:move ("t"))))

; let x = t; t.0 = T(3);
(check :moved
       (:let "t" (:tuple :struct :struct) (:int))
       (:let "x" (:tuple :struct :struct) (:move ("t")))
       (:set ("t" 0) (:int)))

; let [x, _] = a; let [_, y] = a;
(check :ok
       (:let "a" (:array :struct) (:int))
       (:let "x" :struct (:move ("a" (:element 0))))
       (:let "y" :struct (:move ("a" (:element 1)))))

; let [x, _] = a; let y = &a[1];
(check :moved
       (:let "a" (:array :struct) (:int))
       (:let "x" :struct (:move ("a" (:element 0))))
       (:let "y" (:ref :struct) (:shared ("a" :index))))

; let [x, _] = a; a[1] = T(3);
(check :moved
       (:let "a" (:array :struct) (:int))
       (:let "x" :struct (:move ("a" (:element 0))))
       (:set ("a" :index) (:int)))

; let [x, _] = a; a = [T(1), T(2)]; let z = a;
(check :ok
       (:let "a" (:array :struct) (:int))
       (:let "x" :struct (:move ("a" (:element 0))))
       (:set ("a") (:int))
       (:let "z" (:array :struct) (:move ("a"))))

;;;;;;;;;;;;;;;;;;;;

; Borrows that are arguments.

; f(r, *r)
(check :ok
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "arg" (:mut :u8) (:reserved ("r" :deref)))
       (:use ("r" :deref))
       (:activate ("r" :deref))
       (:use ("arg" :deref)))

; f(r, *r = 3)
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "arg" (:mut :u8) (:reserved ("r" :deref)))
       (:set ("r" :deref) (:int))
       (:activate ("r" :deref))
       (:use ("arg" :deref)))

; f(r, r), for two mutable parameters, and for a mutable and a shared one
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "arg1" (:mut :u8) (:reserved ("r" :deref)))
       (:let "arg2" (:mut :u8) (:reserved ("r" :deref)))
       (:activate ("r" :deref))
       (:use ("arg1" :deref)))
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "arg1" (:mut :u8) (:reserved ("r" :deref)))
       (:let "arg2" (:ref :u8) (:shared ("r" :deref)))
       (:activate ("r" :deref))
       (:use ("arg2" :deref)))

; let s = &*r; f(r, *s), and f(r, s)
(check :ok
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "s" (:ref :u8) (:shared ("r" :deref)))
       (:let "arg" (:mut :u8) (:reserved ("r" :deref)))
       (:use ("s" :deref))
       (:activate ("r" :deref))
       (:use ("arg" :deref)))
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "s" (:ref :u8) (:shared ("r" :deref)))
       (:let "arg" (:mut :u8) (:reserved ("r" :deref)))
       (:activate ("r" :deref))
       (:use ("s" :deref)))

; After the call the loan is mutable:
; let s = g(r); let y = *r; *s, where g returns its argument
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:mut :u8) (:mut ("a")))
       (:let "arg" (:mut :u8) (:reserved ("r" :deref)))
       (:activate ("r" :deref))
       (:let "s" (:mut :u8) (:move ("arg")))
       (:use ("r" :deref))
       (:use ("s" :deref)))

;;;;;;;;;;;;;;;;;;;;

; What a guard protects.

; match *a { 1 if { *a = 2; true } => ... }
(check :lost
       (:let "a" :u8 (:int))
       (:let "guard" (:ref :u8) (:guard ("a")))
       (:set ("a") (:int))
       (:use ("guard" :deref)))

; match a { 1 if { let r = &a; true } => ... }
(check :ok
       (:let "a" :u8 (:int))
       (:let "guard" (:ref :u8) (:guard ("a")))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:use ("guard" :deref)))

; The parts of the place are not protected.
(check :ok
       (:let "a" (:tuple :u8 :u8) (:int))
       (:let "guard" (:ref (:tuple :u8 :u8)) (:guard ("a")))
       (:set ("a" 1) (:int))
       (:use ("guard" :deref)))

;;;;;;;;;;;;;;;;;;;;

; Branches and loops.

; if c { q = &b; } else { r = q; } b = 3; *r
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "q" (:ref :u8) (:shared ("a")))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:if ((:set ("q") (:shared ("b"))))
            ((:set ("r") (:copy ("q")))))
       (:set ("b") (:int))
       (:use ("r" :deref)))

; if c { r = &b; } else { } b = 3; *r
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:if ((:set ("r") (:shared ("b"))))
            ())
       (:set ("b") (:int))
       (:use ("r" :deref)))

; if c { a = 2; } *r
(check :lost
       (:let "a" :u8 (:int))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:if ((:set ("a") (:int)))
            ())
       (:use ("r" :deref)))

; if c { let u = t; } let y = t;
(check :moved
       (:let "t" :struct (:int))
       (:if ((:let "u" :struct (:move ("t"))))
            ())
       (:let "y" :struct (:move ("t"))))

; if c { q = *pp; } else { r = q; } *pp = &b; b = 3; *r
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "p" (:ref :u8) (:shared ("a")))
       (:let "q" (:ref :u8) (:shared ("a")))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:let "pp" (:mut (:ref :u8)) (:mut ("p")))
       (:if ((:set ("q") (:copy ("pp" :deref))))
            ((:set ("r") (:copy ("q")))))
       (:set ("pp" :deref) (:shared ("b")))
       (:set ("b") (:int))
       (:use ("r" :deref)))

; if c { q = &b; } else { r = q; } b = 3; *r
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "q" (:ref :u8) (:shared ("a")))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:if ((:set ("q") (:shared ("b"))))
            ((:set ("r") (:copy ("q"))))
            "r")
       (:set ("b") (:int))
       (:use ("r" :deref)))

; The same where q is used after the if:
; then r has the loan of b in Polonius, although no run gives it to r.
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "q" (:ref :u8) (:shared ("a")))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:if ((:set ("q") (:shared ("b"))))
            ((:set ("r") (:copy ("q"))))
            "q" "r")
       (:use ("q" :deref))
       (:set ("b") (:int))
       (:use ("r" :deref)))

; while c { r = q; q = *pp; } *pp = &b; b = 3; *r
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "p" (:ref :u8) (:shared ("a")))
       (:let "q" (:ref :u8) (:shared ("a")))
       (:let "r" (:ref :u8) (:shared ("a")))
       (:let "pp" (:mut (:ref :u8)) (:mut ("p")))
       (:loop ((:set ("r") (:copy ("q")))
               (:set ("q") (:copy ("pp" :deref)))))
       (:set ("pp" :deref) (:shared ("b")))
       (:set ("b") (:int))
       (:use ("r" :deref)))

; while c { let y = *p; p = &a; a = 2; }
(check :lost
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "p" (:ref :u8) (:shared ("b")))
       (:loop ((:use ("p" :deref))
               (:set ("p") (:shared ("a")))
               (:set ("a") (:int)))))

; while c { p = &a; let y = *p; a = 2; }
(check :ok
       (:let "a" :u8 (:int))
       (:let "b" :u8 (:int))
       (:let "p" (:ref :u8) (:shared ("b")))
       (:loop ((:set ("p") (:shared ("a")))
               (:use ("p" :deref))
               (:set ("a") (:int)))))

; while c { let u = t; }
(check :moved
       (:let "t" :struct (:int))
       (:loop ((:let "u" :struct (:move ("t")))
               (:end "u"))))

;;;;;;;;;;;;;;;;;;;;

; What the caller has.

; fn f(x: &mut u8) { let p = &mut *x; *x = 1; *p }
(check-function 1
                :lost
                (:param "x" (:mut :u8) 0)
                (:let "p" (:mut :u8) (:mut ("x" :deref)))
                (:set ("x" :deref) (:int))
                (:use ("p" :deref)))

; fn f(x: &mut &u8) { let b = 1; *x = &b; ...
(check-function 2
                :caller
                (:param "x" (:mut (:ref :u8)) 0)
                (:let "b" :u8 (:int))
                (:set ("x" :deref) (:shared ("b"))))

; fn f(mut x: &u8) { let b = 1; x = &b; ...
(check-function 1
                :caller
                (:param "x" (:ref :u8) 0)
                (:let "b" :u8 (:int))
                (:set ("x") (:shared ("b"))))

; fn f(x: &u8) { let mut y = x; let b = 1; y = &b; *y }
(check-function 1
                :ok
                (:param "x" (:ref :u8) 0)
                (:let "y" (:ref :u8) (:copy ("x")))
                (:let "b" :u8 (:int))
                (:set ("y") (:shared ("b")))
                (:use ("y" :deref)))

; fn f(x: &mut &u8, y: &u8) { *x = y; ...
(check-function 3
                :caller
                (:param "x" (:mut (:ref :u8)) 0)
                (:param "y" (:ref :u8) 2)
                (:set ("x" :deref) (:copy ("y"))))

; fn f(mut x: &mut (u8, u8)) { x = &mut *x; }
(check-function 1
                :ok
                (:param "x" (:mut (:tuple :u8 :u8)) 0)
                (:set ("x") (:mut ("x" :deref)))
                (:use ("x" :deref 0)))

; fn f(x: &mut (u8, u8)) -> &mut u8 { let p = &mut (*x).0; (*x).0 = 1; p }
(check-function 1
                :caller
                (:param "result" (:mut :u8) 0)
                (:param "x" (:mut (:tuple :u8 :u8)) 0)
                (:set ("result") (:mut ("x" :deref 0)))
                (:set ("x" :deref 0) (:int)))

; fn f(x: &mut (u8, u8)) -> &mut u8 { let p = &mut (*x).0; (*x).1 = 1; p }
(check-function 1
                :ok
                (:param "result" (:mut :u8) 0)
                (:param "x" (:mut (:tuple :u8 :u8)) 0)
                (:set ("result") (:mut ("x" :deref 0)))
                (:set ("x" :deref 1) (:int)))
