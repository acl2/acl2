; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The induction suggested by a do$ term used the bodies of its quoted LAMBDA
; objects as the tests, substitutions and measure of the induction scheme
; without checking that they are terms.  A malformed quote such as (quote 5 6),
; which parts of the prover read differently, or a LAMBDA application whose
; body has a free variable, which the induction substitution does not reach,
; could thus get into the scheme.  Each of the three must-fail forms below
; proved nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; The test of the scheme was (equal i (quote 5 6)), and the substitution left i
; unchanged.  So the only clauses were the two measure clauses, both with the
; hypothesis (not (equal i 5)); type-set proved one and tau the other.

(must-fail
 (encapsulate
   ()
   (defthm malformed-quote-lemma
     (not (equal i 5))
     :hints
     (("Goal"
       :induct
       (do$ '(lambda (alist) (acl2-count (cdr (assoc-eq-safe 'i alist))))
            (list (cons 'i i))
            '(lambda (alist)
               (if (equal (cdr (assoc-eq-safe 'i alist)) (quote 5 6))
                   (cons 'nil
                         (cons 'nil
                               (cons (cons (cons 'i
                                                 (cdr (assoc-eq-safe
                                                       'i alist)))
                                           'nil)
                                     'nil)))
                 (cons 'nil
                       (cons 'nil
                             (cons (cons (cons 'i
                                               (cdr (assoc-eq-safe 'i alist)))
                                         'nil)
                                   'nil)))))
            '(lambda (alist) (cons 'nil (cons 'nil (cons alist 'nil))))
            '(nil)
            '(nil))))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance malformed-quote-lemma (i 5))))
     :rule-classes nil)))

; The measure contained a LAMBDA application whose body has the free variable
; i.  The substitution of (+ 1 i) for i did not reach that i, but
; beta-reduction read it as the goal's i, so the measure clause for the step
; that never terminates became (l< 0 1).

(must-fail
 (encapsulate
   ()
   (defthm open-lambda-lemma
     (not (natp i))
     :hints
     (("Goal"
       :induct
       (do$ '(lambda (alist)
               ((lambda (x) (binary-+ '1 (binary-+ i (unary-- x))))
                (cdr (assoc-eq-safe 'i alist))))
            (list (cons 'i i))
            '(lambda (alist)
               (if (natp (cdr (assoc-eq-safe 'i alist)))
                   (cons 'nil
                         (cons 'nil
                               (cons (cons (cons 'i
                                                 (binary-+
                                                  '1
                                                  (cdr (assoc-eq-safe
                                                        'i alist))))
                                           'nil)
                                     'nil)))
                 (cons ':return
                       (cons 'nil
                             (cons (cons (cons 'i
                                               (cdr (assoc-eq-safe 'i alist)))
                                         'nil)
                                   'nil)))))
            '(lambda (alist) (cons 'nil (cons 'nil (cons alist 'nil))))
            '(nil)
            '(nil))))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance open-lambda-lemma (i 0))))
     :rule-classes nil)))

; The same malformed quote as in the first example, but in the scheme of an
; :induction rule, so that neither the goal nor its hint mentions do$.

(must-fail
 (encapsulate
   ()
   (defthm malformed-quote-induction-rule
     t
     :rule-classes
     ((:induction
       :pattern (equal x y)
       :scheme
       (do$ '(lambda (alist) (acl2-count (cdr (assoc-eq-safe 'i alist))))
            (list (cons 'i x))
            '(lambda (alist)
               (if (equal (cdr (assoc-eq-safe 'i alist)) (quote 5 6))
                   (cons 'nil
                         (cons 'nil
                               (cons (cons (cons 'i
                                                 (cdr (assoc-eq-safe
                                                       'i alist)))
                                           'nil)
                                     'nil)))
                 (cons 'nil
                       (cons 'nil
                             (cons (cons (cons 'i
                                               (cdr (assoc-eq-safe 'i alist)))
                                         'nil)
                                   'nil)))))
            '(lambda (alist) (cons 'nil (cons 'nil (cons alist 'nil))))
            '(nil)
            '(nil)))))
   (defthm malformed-quote-rule-lemma
     (not (equal i 5))
     :hints (("Goal" :induct t))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance malformed-quote-rule-lemma (i 5))))
     :rule-classes nil)))

; Do$ induction still works when the LAMBDA bodies are terms.

(defun dec-to-zero (i)
  (if (zp i)
      0
    (dec-to-zero (- i 1))))

(defthm dec-to-zero-is-zero
  (equal (dec-to-zero i) 0)
  :hints
  (("Goal"
    :induct
    (do$ '(lambda (alist) (acl2-count (cdr (assoc-eq-safe 'i alist))))
         (list (cons 'i i))
         '(lambda (alist)
            (if (zp (cdr (assoc-eq-safe 'i alist)))
                (cons ':return
                      (cons 'nil
                            (cons (cons (cons 'i
                                              (cdr (assoc-eq-safe 'i alist)))
                                        'nil)
                                  'nil)))
              (cons 'nil
                    (cons 'nil
                          (cons (cons (cons 'i
                                            (binary-+
                                             '-1
                                             (cdr (assoc-eq-safe 'i alist))))
                                      'nil)
                                'nil)))))
         '(lambda (alist) (cons 'nil (cons 'nil (cons alist 'nil))))
         '(nil)
         '(nil)))))
