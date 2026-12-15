; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The induction suggested by a do$ term replaced each (cdr (assoc-eq-safe 'x
; alist)) by x, and used each key 'x of the alist as a formal, without checking
; that x is a legal variable.  A string key such as "S" thus became a
; "variable" whose copies are equal but not eq, so the induction substitution
; (which uses eq) changed only some of them; and a key such as '(quote 5 6)
; became the malformed term (quote 5 6), which parts of the prover read
; differently.  Each of the three must-fail forms below proved nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; A string key.  The measure conjecture, in which only one of the two copies of
; "S" was substituted, was
; (l< (lex-fix (if (equal "S" (+ 1 "S")) 1 0))
;     (lex-fix (if (equal "S" "S") 1 0))).

(must-fail
 (encapsulate
   ()
   (defthm string-key-lemma
     (equal x y)
     :hints
     (("Goal"
       :induct
       (do$ '(lambda (alist)
               (if (equal (cdr (assoc-eq-safe '"S" alist))
                          (cdr (assoc-eq-safe 'j alist)))
                   '1
                 '0))
            (list (cons '"S" '0)
                  (cons 'j (cdr (assoc-eq-safe '"S" alist))))
            '(lambda (alist)
               (cons 'nil
                     (cons 'nil
                           (cons (cons (cons '"S"
                                             (cdr (assoc-eq-safe '"S" alist)))
                                       (cons (cons 'j
                                                   (binary-+
                                                    '1
                                                    (cdr (assoc-eq-safe
                                                          'j alist))))
                                             'nil))
                                 'nil))))
            '(lambda (alist) (cons 'nil (cons 'nil (cons alist 'nil))))
            '(nil)
            '(nil))))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance string-key-lemma (x 0) (y 1))))
     :rule-classes nil)))

; A reference to the key '(quote 5 6) in the body.  The test of the induction
; scheme became (equal i (quote 5 6)), which type-set and tau read differently.

(must-fail
 (encapsulate
   ()
   (defthm quote-key-in-body-lemma
     (not (equal i 5))
     :hints
     (("Goal"
       :induct
       (do$ '(lambda (alist) (acl2-count (cdr (assoc-eq-safe 'i alist))))
            (list (cons 'i i))
            '(lambda (alist)
               (if (equal (cdr (assoc-eq-safe 'i alist))
                          (cdr (assoc-eq-safe '(quote 5 6) alist)))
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
     :hints (("Goal" :use (:instance quote-key-in-body-lemma (i 5))))
     :rule-classes nil)))

; A reference to the key '(quote 5 6) in the alist argument of do$, which
; became the malformed actual (quote 5 6) for j.

(must-fail
 (encapsulate
   ()
   (defthm quote-key-in-alist-lemma
     (not (equal i 5))
     :hints
     (("Goal"
       :induct
       (do$ '(lambda (alist) (acl2-count (cdr (assoc-eq-safe 'i alist))))
            (list (cons 'i i)
                  (cons 'j (cdr (assoc-eq-safe '(quote 5 6) alist))))
            '(lambda (alist)
               (if (equal (cdr (assoc-eq-safe 'i alist))
                          (cdr (assoc-eq-safe 'j alist)))
                   (cons 'nil
                         (cons 'nil
                               (cons (cons (cons 'i
                                                 (cdr (assoc-eq-safe
                                                       'i alist)))
                                           (cons (cons 'j
                                                       (cdr (assoc-eq-safe
                                                             'j alist)))
                                                 'nil))
                                     'nil)))
                 (cons 'nil
                       (cons 'nil
                             (cons (cons (cons 'i
                                               (cdr (assoc-eq-safe 'i alist)))
                                         (cons (cons 'j
                                                     (cdr (assoc-eq-safe
                                                           'j alist)))
                                               'nil))
                                   'nil)))))
            '(lambda (alist) (cons 'nil (cons 'nil (cons alist 'nil))))
            '(nil)
            '(nil))))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance quote-key-in-alist-lemma (i 5))))
     :rule-classes nil)))

; Do$ induction still works for an alist whose keys are legal variables.

(defun count-down (i)
  (if (zp i)
      0
    (+ 1 (count-down (- i 1)))))

(defthm count-down-is-identity
  (implies (natp i)
           (equal (count-down i) i))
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
