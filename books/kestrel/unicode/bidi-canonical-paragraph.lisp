; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-canonical-equivalence")
(include-book "bidi-insertion-theorem")

(local (include-book "bidi-insertion-display"))
(local (include-book "bidi-insertion-lists"))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable fix nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems of the book
; bidi-canonical-theorem.lisp, which includes it locally.
;
; It proves that a paragraph is displayed in canonically equivalent ways
; before and after it is put in Normalization Form D (NFD),
; under the conditions of that book
; (see bidi-arrange-paragraph-of-nfd at the end).
; The paragraph is taken to the NFD form in two steps.
;
; First each code point is replaced by its canonical decomposition
; (see decompose).  The first code point of the decomposition
; takes the place of the code point, and the others are inserted after it:
; the levels and the order of display of the other characters stay the same,
; and the code points of the decomposition are displayed one after the other
; (see bidi-insertion-display.lisp).
; The canonical decomposition of the text as displayed does not change.
;
; Then the code points are put in canonical order (see canonical-order),
; which exchanges two non-starters next to each other.
; Each of those is displayed right after the one before it,
; so the text as displayed changes by the same exchange,
; and its canonical order does not change.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Canonical order.

; Put a list of code points in canonical order
; in front of a list that is in canonical order.

(local
 (define co-onto ((cps code-point-listp)
                  (ordered code-point-listp)
                  (ver versionp))
   :returns (new-cps code-point-listp)
   (b* (((when (endp cps)) (code-point-list-fix ordered))
        (cp (code-point-fix (car cps)))
        (rest (co-onto (cdr cps) ordered ver)))
     (if (equal (canonical-combining-class cp ver) 0)
         (cons cp rest)
       (canonical-order-insert cp rest ver)))
   :verify-guards nil
   :hooks nil))

(defrulel canonical-order-of-append-in-terms-of-co-onto
  (equal (canonical-order (append cps1 cps2) ver)
         (co-onto cps1 (canonical-order cps2 ver) ver))
  :induct (len cps1)
  :enable (canonical-order co-onto len))

(defrulel co-onto-of-cons
  (equal (co-onto (cons cp cps) ordered ver)
         (if (equal (canonical-combining-class cp ver) 0)
             (cons (code-point-fix cp) (co-onto cps ordered ver))
           (canonical-order-insert cp (co-onto cps ordered ver) ver)))
  :enable co-onto)

(defrulel co-onto-when-not-consp
  (implies (not (consp cps))
           (equal (co-onto cps ordered ver)
                  (code-point-list-fix ordered)))
  :enable co-onto)

(defrulel code-point-list-fix-when-not-consp-local
  (implies (not (consp x))
           (equal (code-point-list-fix x)
                  nil))
  :enable code-point-list-fix)

(defrulel co-onto-of-code-point-list-fix
  (equal (co-onto (code-point-list-fix cps) ordered ver)
         (co-onto cps ordered ver))
  :induct (len cps)
  :enable (co-onto len))

(defrulel co-onto-of-canonical-order-insert
  (implies (not (equal (canonical-combining-class cp ver) 0))
           (equal (co-onto (canonical-order-insert cp cps ver) ordered ver)
                  (canonical-order-insert cp (co-onto cps ordered ver) ver)))
  :induct (canonical-order-insert cp cps ver)
  :enable (canonical-order-insert
           co-onto
           canonical-order-insert-of-canonical-order-insert))

(defrulel co-onto-of-canonical-order
  (equal (co-onto (canonical-order cps ver) ordered ver)
         (co-onto cps ordered ver))
  :induct (canonical-order cps ver)
  :enable (canonical-order co-onto))

; The canonical order of two lists, one after the other,
; depends only on the canonical order of each.

(defruled canonical-order-of-append-of-canonical-order-arg1
  (equal (canonical-order (append (canonical-order cps1 ver) cps2) ver)
         (canonical-order (append cps1 cps2) ver)))

(defruled canonical-order-of-append-of-canonical-order-arg2
  (equal (canonical-order (append cps1 (canonical-order cps2 ver)) ver)
         (canonical-order (append cps1 cps2) ver)))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule L4 on lists.

(defrulel bidi-mirror-chars-of-cons
  (equal (bidi-mirror-chars (cons char shown) ver)
         (cons (bidi-mirror-char char ver)
               (bidi-mirror-chars shown ver)))
  :enable bidi-mirror-chars)

(defrulel bidi-mirror-chars-when-not-consp
  (implies (not (consp shown))
           (equal (bidi-mirror-chars shown ver)
                  nil))
  :enable bidi-mirror-chars)

(defrulel bidi-mirror-chars-of-append
  (equal (bidi-mirror-chars (append x y) ver)
         (append (bidi-mirror-chars x ver) (bidi-mirror-chars y ver)))
  :induct (len x)
  :enable len)

(defrulel bidi-mirror-char-of-mark
  (implies (bidi-combining-mark-p cp ver)
           (equal (bidi-mirror-char (make-bidi-shown-char :code-point cp
                                                          :level level)
                                    ver)
                  (code-point-fix cp)))
  :enable bidi-mirror-char)

(defrulel decomposition-when-undecomposable-p-local
  (implies (undecomposable-p cp nil ver)
           (equal (decomposition cp nil ver)
                  (list (code-point-fix cp))))
  :enable decomposition-when-undecomposable-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A paragraph as displayed, in terms of its order of display.

(local
 (define para-levels ((cps code-point-listp)
                      (dir paragraph-direction-p)
                      (ver versionp))
   :returns (levels nat-listp)
   (b* ((chars (code-points-to-bidi-chars cps ver)))
     (bidi-paragraph-all-levels chars
                                (bidi-paragraph-embedding-level chars dir)))
   :hooks nil))

(defrulel true-listp-of-para-levels
  (true-listp (para-levels cps dir ver))
  :rule-classes (:rewrite :type-prescription)
  :use nat-listp-of-para-levels
  :disable nat-listp-of-para-levels)

(defrulel len-of-para-levels
  (equal (len (para-levels cps dir ver))
         (len cps))
  :enable para-levels)

(defrulel bidi-arrange-paragraph-in-terms-of-pos-display
  (implies (code-point-listp cps)
           (equal (bidi-arrange-paragraph cps dir ver)
                  (pos-shown (pos-display cps (para-levels cps dir ver) ver)
                             cps
                             (para-levels cps dir ver))))
  :enable (bidi-arrange-paragraph para-levels))

(defrulel code-points-to-bidi-chars-of-insert-after-nth
  (equal (code-points-to-bidi-chars (insert-after-nth j c cps) ver)
         (insert-after-nth j
                           (code-point-bidi-char c ver)
                           (code-points-to-bidi-chars cps ver)))
  :induct (insert-after-nth j c cps)
  :enable (insert-after-nth code-points-to-bidi-chars))

(defrulel nth-of-code-points-to-bidi-chars
  (implies (< (nfix n) (len cps))
           (equal (nth n (code-points-to-bidi-chars cps ver))
                  (code-point-bidi-char (nth n cps) ver)))
  :induct (nth n cps)
  :enable (nth code-points-to-bidi-chars len))

(defrulel code-points-to-bidi-chars-of-update-nth
  (implies (< (nfix n) (len cps))
           (equal (code-points-to-bidi-chars (update-nth n d cps) ver)
                  (update-nth n
                              (code-point-bidi-char d ver)
                              (code-points-to-bidi-chars cps ver))))
  :induct (update-nth n d cps)
  :enable (update-nth code-points-to-bidi-chars len))

(defrulel para-levels-of-insert-after-nth
  (implies (and (natp j)
                (< j (len cps))
                (bidi-char-mark-base-p (code-point-bidi-char (nth j cps) ver))
                (bidi-char-insertable-p
                 (code-point-bidi-char c ver)
                 (code-point-bidi-char (nth j cps) ver)))
           (equal (para-levels (insert-after-nth j c cps) dir ver)
                  (dup-nth j (para-levels cps dir ver))))
  :enable (para-levels
           bidi-paragraph-embedding-level-of-mark-insertion
           bidi-paragraph-all-levels-of-mark-insertion))

(defrulel para-levels-of-update-nth
  (implies (and (natp j)
                (< j (len cps))
                (equal (code-point-bidi-char d ver)
                       (code-point-bidi-char (nth j cps) ver)))
           (equal (para-levels (update-nth j d cps) dir ver)
                  (para-levels cps dir ver)))
  :enable para-levels)

(defrulel decompose-of-cons
  (equal (decompose (cons cp cps) compat ver)
         (append (decomposition cp compat ver)
                 (decompose cps compat ver)))
  :enable decompose)

(defrulel decompose-when-not-consp
  (implies (not (consp cps))
           (equal (decompose cps compat ver)
                  nil))
  :enable decompose)

(defrulel code-points-to-bidi-chars-of-append
  (equal (code-points-to-bidi-chars (append x y) ver)
         (append (code-points-to-bidi-chars x ver)
                 (code-points-to-bidi-chars y ver)))
  :induct (len x)
  :enable (code-points-to-bidi-chars len))

(defrulel code-points-to-bidi-chars-when-not-consp
  (implies (not (consp cps))
           (equal (code-points-to-bidi-chars cps ver)
                  nil))
  :enable code-points-to-bidi-chars)

(defrulel code-points-to-bidi-chars-of-cons
  (equal (code-points-to-bidi-chars (cons cp cps) ver)
         (cons (code-point-bidi-char cp ver)
               (code-points-to-bidi-chars cps ver)))
  :enable code-points-to-bidi-chars)

(defrulel nth-of-cons-local
  (equal (nth n (cons a x))
         (if (zp n)
             a
           (nth (- n 1) x)))
  :enable nth)

(defrulel insert-after-nth-of-len-and-append
  (equal (insert-after-nth (len u) y (append u (cons x w)))
         (append u (list* x y w)))
  :induct (len u)
  :enable (insert-after-nth len))

(defrulel update-nth-of-len-and-append
  (equal (update-nth (len u) y (append u (cons x w)))
         (append u (cons y w)))
  :induct (len u)
  :enable (update-nth len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Exchanging two non-starters next to each other.

; A non-starter of class NSM is, to the algorithm,
; a nonspacing mark that is not a bracket.

(defrulel code-point-bidi-char-when-nonspacing-mark
  (implies (equal (bidi-class-kind (code-point-bidi-class cp ver))
                  :nonspacing-mark)
           (equal (code-point-bidi-char cp ver)
                  (make-bidi-char :class (bidi-class-nonspacing-mark)
                                  :bracket (bidi-bracket-role-none))))
  :enable (code-point-bidi-char
           bidi-class-fix-when-nonspacing-mark
           bidi-bracket-role-fix-when-none)
  :use code-point-bidi-class-when-bracket-role)

; Two non-starters of different classes can be put in either order.

(defrulel canonical-order-insert-commutes
  (implies (and (not (equal (canonical-combining-class a ver) 0))
                (not (equal (canonical-combining-class b ver) 0))
                (not (equal (canonical-combining-class a ver)
                            (canonical-combining-class b ver))))
           (equal (canonical-order-insert b
                                          (canonical-order-insert a z ver)
                                          ver)
                  (canonical-order-insert a
                                          (canonical-order-insert b z ver)
                                          ver)))
  :rule-classes ((:rewrite :loop-stopper ((a b))))
  :cases ((< (canonical-combining-class a ver)
             (canonical-combining-class b ver)))
  :use ((:instance canonical-order-insert-of-canonical-order-insert
                   (cp1 a)
                   (cp2 b)
                   (cps z))
        (:instance canonical-order-insert-of-canonical-order-insert
                   (cp1 b)
                   (cp2 a)
                   (cps z))))

; The canonical order of the canonical decomposition
; of a paragraph as displayed.

(local
 (define para-image ((cps code-point-listp)
                     (dir paragraph-direction-p)
                     (ver versionp))
   :returns (image code-point-listp)
   (canonical-order (decompose (bidi-mirror-chars
                                (bidi-arrange-paragraph cps dir ver)
                                ver)
                               nil
                               ver)
                    ver)
   :hooks nil))

; Exchanging the two code points at the position after U and the next one
; in the characters displayed at positions
; where the two positions are next to each other
; does not change the canonical order.

(defrulel swap-image-of-pos-expand
  (implies (and (nat-listp ps)
                (equal (nth (+ 1 (len u)) levels) (nth (len u) levels))
                (not (starter-p a ver))
                (not (starter-p b ver))
                (not (equal (canonical-combining-class a ver)
                            (canonical-combining-class b ver)))
                (undecomposable-p a nil ver)
                (undecomposable-p b nil ver))
           (equal (canonical-order
                   (decompose (bidi-mirror-chars
                               (pos-shown (pos-expand ps (len u) nil)
                                          (append u (list* b a w))
                                          levels)
                               ver)
                              nil
                              ver)
                   ver)
                  (canonical-order
                   (decompose (bidi-mirror-chars
                               (pos-shown (pos-expand ps (len u) nil)
                                          (append u (list* a b w))
                                          levels)
                               ver)
                              nil
                              ver)
                   ver)))
  :induct (len ps)
  :enable (len pos-twin starter-p)
  :disable (nth-of-dup-nth nth-of-insert-after-nth)
  :expand ((pos-expand ps (len u) nil)))

; The paragraph with the two code points exchanged
; has the same levels and the same order of display.

(defrulel para-levels-of-nonspacing-pair
  (implies (and (equal (bidi-class-kind (code-point-bidi-class a ver))
                       :nonspacing-mark)
                (equal (bidi-class-kind (code-point-bidi-class b ver))
                       :nonspacing-mark))
           (equal (para-levels (append u (list* a b w)) dir ver)
                  (dup-nth (len u)
                           (para-levels (append u (cons a w)) dir ver))))
  :enable (bidi-char-mark-base-p bidi-char-insertable-p)
  :use (:instance para-levels-of-insert-after-nth
                  (j (len u))
                  (c b)
                  (cps (append u (cons a w)))))

(defrulel para-levels-of-nonspacing-change
  (implies (and (equal (bidi-class-kind (code-point-bidi-class a ver))
                       :nonspacing-mark)
                (equal (bidi-class-kind (code-point-bidi-class b ver))
                       :nonspacing-mark))
           (equal (para-levels (append u (cons b w)) dir ver)
                  (para-levels (append u (cons a w)) dir ver)))
  :rule-classes nil
  :enable para-levels)

(defrulel pos-display-of-mark-change
  (implies (and (bidi-combining-mark-p a ver)
                (bidi-combining-mark-p b ver))
           (equal (pos-display (append u (cons b w)) levels ver)
                  (pos-display (append u (cons a w)) levels ver)))
  :rule-classes nil
  :use (:instance pos-display-of-update-nth
                  (j (len u))
                  (d b)
                  (cps (append u (cons a w)))))

(defrulel pos-display-of-mark-pair
  (implies (and (bidi-combining-mark-p b ver)
                (nat-listp levels)
                (equal (len levels) (+ 1 (len u) (len w))))
           (equal (pos-display (append u (list* a b w))
                               (dup-nth (len u) levels)
                               ver)
                  (pos-expand (pos-display (append u (cons a w)) levels ver)
                              (len u)
                              nil)))
  :use (:instance pos-display-of-insert-after-nth
                  (j (len u))
                  (c b)
                  (cps (append u (cons a w)))))

(defrulel para-image-of-swap
  (implies (and (code-point-listp u)
                (code-point-listp w)
                (code-point-p a)
                (code-point-p b)
                (not (starter-p a ver))
                (not (starter-p b ver))
                (not (equal (canonical-combining-class a ver)
                            (canonical-combining-class b ver)))
                (equal (bidi-class-kind (code-point-bidi-class a ver))
                       :nonspacing-mark)
                (equal (bidi-class-kind (code-point-bidi-class b ver))
                       :nonspacing-mark)
                (undecomposable-p a nil ver)
                (undecomposable-p b nil ver))
           (equal (para-image (append u (list* b a w)) dir ver)
                  (para-image (append u (list* a b w)) dir ver)))
  :enable para-image
  :use (para-levels-of-nonspacing-change
        (:instance pos-display-of-mark-change
                   (levels (para-levels (append u (cons a w)) dir ver)))
        (:instance swap-image-of-pos-expand
                   (ps (pos-display (append u (cons a w))
                                    (para-levels (append u (cons a w))
                                                 dir
                                                 ver)
                                    ver))
                   (levels (dup-nth (len u)
                                    (para-levels (append u (cons a w))
                                                 dir
                                                 ver))))))

;;;;;;;;;;;;;;;;;;;;

; Canonical ordering does not change the canonical order of the paragraph
; as displayed.

(local
 (define swap-ok ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (and (undecomposable-p cp nil ver)
        (or (starter-p cp ver)
            (equal (bidi-class-kind (code-point-bidi-class cp ver))
                   :nonspacing-mark)))
   :hooks (:fix)))

(local
 (std::deflist swap-ok-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (swap-ok x ver)))

(defrulel swap-ok-listp-of-code-point-list-fix
  (equal (swap-ok-listp (code-point-list-fix cps) ver)
         (swap-ok-listp cps ver))
  :induct (len cps)
  :enable len)

(defrulel swap-ok-listp-of-canonical-order-insert
  (implies (and (swap-ok cp ver)
                (swap-ok-listp cps ver))
           (swap-ok-listp (canonical-order-insert cp cps ver) ver))
  :induct (canonical-order-insert cp cps ver)
  :enable canonical-order-insert)

(defrulel swap-ok-listp-of-canonical-order
  (implies (swap-ok-listp cps ver)
           (swap-ok-listp (canonical-order cps ver) ver))
  :induct (canonical-order cps ver)
  :enable canonical-order)

(local
 (defun insert-induct (c u v ver)
   (if (endp v)
       (list c u)
     (if (and (not (equal (canonical-combining-class (car v) ver) 0))
              (< (canonical-combining-class (car v) ver)
                 (canonical-combining-class c ver)))
         (insert-induct c (append u (list (car v))) (cdr v) ver)
       (list c u v)))))

(defrulel para-image-of-canonical-order-insert
  (implies (and (code-point-listp u)
                (code-point-listp v)
                (code-point-p c)
                (not (starter-p c ver))
                (swap-ok c ver)
                (swap-ok-listp v ver))
           (equal (para-image (append u (canonical-order-insert c v ver))
                              dir
                              ver)
                  (para-image (append u (cons c v)) dir ver)))
  :induct (insert-induct c u v ver)
  :enable (canonical-order-insert swap-ok starter-p)
  :expand ((canonical-order-insert c v ver)))

(local
 (defun order-induct (u w)
   (if (endp w)
       (list u w)
     (order-induct (append u (list (car w))) (cdr w)))))

(defrulel para-image-of-canonical-order
  (implies (and (code-point-listp u)
                (code-point-listp w)
                (swap-ok-listp w ver))
           (equal (para-image (append u (canonical-order w ver)) dir ver)
                  (para-image (append u w) dir ver)))
  :induct (order-induct u w)
  :enable (canonical-order swap-ok starter-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Replacing a code point by its canonical decomposition.

; A list with elements inserted after position J.

(local
 (define ins-list ((j natp) ys (x true-listp))
   (append (take (+ 1 (lnfix j)) x)
           ys
           (nthcdr (+ 1 (lnfix j)) x))
   :verify-guards nil
   :hooks nil))

(defrulel insert-after-nth-of-append-at-end
  (implies (consp a)
           (equal (insert-after-nth (+ -1 (len a)) y (append a b))
                  (append a (cons y b))))
  :induct (len a)
  :enable (insert-after-nth len))

(defrulel insert-after-nth-of-ins-list
  (implies (and (natp j)
                (< j (len x)))
           (equal (insert-after-nth j y (ins-list j ys x))
                  (ins-list j (cons y ys) x)))
  :enable ins-list
  :use (:instance insert-after-nth-of-append-at-end
                  (a (take (+ 1 j) x))
                  (b (append ys (nthcdr (+ 1 j) x)))))

(defruledl ins-list-when-consp
  (implies (and (consp ys)
                (natp j)
                (< j (len x)))
           (equal (ins-list j ys x)
                  (insert-after-nth j (car ys) (ins-list j (cdr ys) x))))
  :use (:instance insert-after-nth-of-ins-list
                  (y (car ys))
                  (ys (cdr ys))))

(defrulel ins-list-of-nil
  (implies (and (true-listp x)
                (natp j)
                (< j (len x)))
           (equal (ins-list j nil x)
                  x))
  :enable ins-list)

(defrulel nth-of-ins-list-same
  (implies (and (natp j)
                (< j (len x)))
           (equal (nth j (ins-list j ys x))
                  (nth j x)))
  :enable ins-list)

(defrulel len-of-ins-list
  (implies (and (natp j)
                (< j (len x)))
           (equal (len (ins-list j ys x))
                  (+ (len x) (len ys))))
  :enable ins-list)

; The levels with the level at position J repeated M more times.

(local
 (define levels-ins ((j natp) (m natp) (levels true-listp))
   (append (take (+ 1 (lnfix j)) levels)
           (repeat m (nth j levels))
           (nthcdr (+ 1 (lnfix j)) levels))
   :verify-guards nil
   :hooks nil))

(defrulel dup-nth-of-levels-ins
  (implies (and (natp j)
                (natp m)
                (< j (len levels)))
           (equal (dup-nth j (levels-ins j m levels))
                  (levels-ins j (+ 1 m) levels)))
  :enable (levels-ins dup-nth-is-insert-after-nth repeat)
  :use (:instance insert-after-nth-of-append-at-end
                  (a (take (+ 1 j) levels))
                  (b (append (repeat m (nth j levels))
                             (nthcdr (+ 1 j) levels)))
                  (y (nth j levels))))

(defrulel levels-ins-of-zero
  (implies (and (true-listp levels)
                (natp j)
                (< j (len levels)))
           (equal (levels-ins j 0 levels)
                  levels))
  :enable (levels-ins repeat))

(defrulel nth-of-levels-ins-same
  (implies (and (natp j)
                (< j (len levels)))
           (equal (nth j (levels-ins j m levels))
                  (nth j levels)))
  :enable levels-ins)

(defrulel len-of-levels-ins
  (implies (and (natp j)
                (< j (len levels)))
           (equal (len (levels-ins j m levels))
                  (+ (len levels) (nfix m))))
  :enable levels-ins)

(defrulel natp-of-car-when-nat-listp-local
  (implies (and (nat-listp x)
                (consp x))
           (natp (car x)))
  :rule-classes (:rewrite :type-prescription))

(defrulel nat-listp-of-repeat-local
  (implies (natp x)
           (nat-listp (repeat n x)))
  :induct (repeat n x)
  :enable repeat)

(defrulel natp-of-nth-when-nat-listp-local
  (implies (and (nat-listp x)
                (< (nfix n) (len x)))
           (natp (nth n x)))
  :induct (nth n x)
  :enable (nth len))

(defrulel nat-listp-of-take-local
  (implies (and (nat-listp x)
                (<= (nfix n) (len x)))
           (nat-listp (take n x)))
  :induct (take n x)
  :enable (take len))

(defrulel nat-listp-of-nthcdr-local
  (implies (nat-listp x)
           (nat-listp (nthcdr n x)))
  :induct (nthcdr n x)
  :enable nthcdr)

(defrulel nat-listp-of-levels-ins
  (implies (and (nat-listp levels)
                (natp j)
                (< j (len levels)))
           (nat-listp (levels-ins j m levels)))
  :enable levels-ins)

; The positions of a list after M characters are inserted after position J.

(defrulel pos-range-of-+1
  (implies (and (natp s)
                (natp n))
           (equal (pos-range s (+ 1 n))
                  (cons s (pos-range (+ 1 s) n))))
  :enable pos-range)

(defrulel pos-expand-of-pos-range-above
  (implies (and (natp s)
                (natp j)
                (< j s))
           (equal (pos-expand (pos-range s n) j flip)
                  (pos-range (+ 1 s) n)))
  :induct (pos-range s n)
  :enable pos-range)

(defrulel pos-range-of-+2
  (implies (and (natp s)
                (natp n))
           (equal (pos-range s (+ 2 n))
                  (list* s (+ 1 s) (pos-range (+ 2 s) n))))
  :expand ((pos-range s (+ 2 n))
           (pos-range (+ 1 s) (+ 1 n))))

(local
 (define pos-expand-many ((ps nat-listp) (j natp) (m natp))
   :returns (new-ps nat-listp)
   (b* (((when (endp ps)) nil)
        (rest (pos-expand-many (cdr ps) j m))
        (p (lnfix (car ps)))
        (j (lnfix j))
        (m (lnfix m)))
     (cond ((equal p j) (append (pos-range j (+ 1 m)) rest))
           ((< j p) (cons (+ p m) rest))
           (t (cons p rest))))
   :hooks nil))

(defrulel pos-expand-many-when-not-consp
  (implies (not (consp ps))
           (equal (pos-expand-many ps j m)
                  nil))
  :enable pos-expand-many)

(defrulel pos-expand-of-pos-expand-many
  (implies (and (natp j)
                (natp m))
           (equal (pos-expand (pos-expand-many ps j m) j nil)
                  (pos-expand-many ps j (+ 1 m))))
  :induct (len ps)
  :enable (pos-expand-many len pos-twin)
  :expand ((pos-expand-many ps j m)
           (pos-expand-many ps j (+ 1 m))))

(defrulel pos-expand-many-of-zero
  (equal (pos-expand-many ps j 0)
         (nat-list-fix ps))
  :induct (len ps)
  :enable (pos-expand-many len pos-range))

(defrulel pos-display-of-insert-after-nth-and-levels-ins
  (implies (and (nat-listp levels)
                (natp j)
                (natp m)
                (< j (len levels))
                (< j (len cps))
                (or (bidi-combining-mark-p c ver)
                    (not (oddp (nth j levels)))))
           (equal (pos-display (insert-after-nth j c cps)
                               (levels-ins j (+ 1 m) levels)
                               ver)
                  (pos-expand (pos-display cps (levels-ins j m levels) ver)
                              j
                              nil)))
  :use (:instance pos-display-of-insert-after-nth
                  (levels (levels-ins j m levels))))

; Inserting characters after position J, one by one from the last.

(defrulel para-of-ins-list
  (implies (and (natp j)
                (< j (len x))
                (code-point-listp x)
                (code-point-listp ys)
                (or (endp ys)
                    (bidi-char-mark-base-p
                     (code-point-bidi-char (nth j x) ver)))
                (bidi-chars-insertable-p (code-points-to-bidi-chars ys ver)
                                         (code-point-bidi-char (nth j x) ver))
                (or (bidi-combining-marks-p ys ver)
                    (not (oddp (nth j (para-levels x dir ver))))))
           (and (equal (para-levels (ins-list j ys x) dir ver)
                       (levels-ins j (len ys) (para-levels x dir ver)))
                (equal (pos-display (ins-list j ys x)
                                    (para-levels (ins-list j ys x) dir ver)
                                    ver)
                       (pos-expand-many (pos-display x
                                                     (para-levels x dir ver)
                                                     ver)
                                        j
                                        (len ys)))))
  :induct (len ys)
  :enable (len ins-list-when-consp)
  :disable insert-after-nth-of-ins-list)

; The characters displayed at a range of positions.

(defrulel cdr-of-nthcdr-local
  (equal (cdr (nthcdr n x))
         (nthcdr (+ 1 (nfix n)) x))
  :induct (nthcdr n x)
  :enable nthcdr)


(defrulel pos-shown-of-pos-range
  (implies (and (natp s)
                (natp n)
                (<= (+ s n) (len x))
                (<= (+ s n) (len levels)))
           (equal (pos-shown (pos-range s n) x levels)
                  (bidi-shown-chars (take n (nthcdr s x))
                                    (take n (nthcdr s levels)))))
  :induct (pos-range s n)
  :enable pos-range
  :expand ((:free (a b c d) (bidi-shown-chars (cons a b) (cons c d)))
           (take n (nthcdr s x))
           (take n (nthcdr s levels))))

(defrulel bidi-mirror-chars-of-bidi-shown-chars-of-repeat-len
  (equal (bidi-mirror-chars (bidi-shown-chars cps (repeat (len cps) level))
                            ver)
         (if (oddp (nfix level))
             (bidi-mirror-code-points cps ver)
           (code-point-list-fix cps)))
  :induct (len cps)
  :enable (len repeat bidi-mirror-char bidi-mirror-code-point
               bidi-mirror-code-points)
  :expand ((:free (a b c d) (bidi-shown-chars (cons a b) (cons c d)))
           (bidi-shown-chars cps nil)))

(defrulel bidi-mirror-chars-of-bidi-shown-chars-of-repeat
  (implies (equal n (len cps))
           (equal (bidi-mirror-chars (bidi-shown-chars cps (repeat n level))
                                     ver)
                  (if (oddp (nfix level))
                      (bidi-mirror-code-points cps ver)
                    (code-point-list-fix cps))))
  :use bidi-mirror-chars-of-bidi-shown-chars-of-repeat-len)

; The code points and levels after the replacement.

(defrulel nthcdr-of-append-within
  (implies (<= (nfix n) (len a))
           (equal (nthcdr n (append a b))
                  (append (nthcdr n a) b)))
  :induct (nthcdr n a)
  :enable (nthcdr len))

(defrulel nthcdr-when-len-local
  (implies (and (true-listp a)
                (equal (nfix n) (len a)))
           (equal (nthcdr n a)
                  nil))
  :induct (nthcdr n a)
  :enable (nthcdr len))

(defrulel nthcdr-of-take-at-last
  (implies (and (natp j)
                (< j (len x)))
           (equal (nthcdr j (take (+ 1 j) x))
                  (list (nth j x))))
  :induct (nthcdr j x)
  :enable (nthcdr take nth len))

(defrulel nthcdr-of-replacement
  (implies (and (natp j)
                (<= j (len cps)))
           (equal (nthcdr j (append (take j cps) dec rest))
                  (append dec rest))))

(defrulel nthcdr-of-levels-ins-same
  (implies (and (natp j)
                (< j (len levels)))
           (equal (nthcdr j (levels-ins j m levels))
                  (cons (nth j levels)
                        (append (repeat m (nth j levels))
                                (nthcdr (+ 1 j) levels)))))
  :enable levels-ins)

(defrulel nth-of-replacement-below
  (implies (and (natp p)
                (natp j)
                (< p j)
                (<= j (len cps)))
           (equal (nth p (append (take j cps) dec rest))
                  (nth p cps))))

(defrulel nth-of-levels-ins-below
  (implies (and (natp p)
                (natp j)
                (< p j)
                (< j (len levels)))
           (equal (nth p (levels-ins j m levels))
                  (nth p levels)))
  :enable levels-ins)

(defrulel nth-of-levels-ins-above
  (implies (and (natp q)
                (natp j)
                (natp m)
                (< (+ j m) q)
                (< j (len levels)))
           (equal (nth q (levels-ins j m levels))
                  (nth (- q m) levels)))
  :enable levels-ins)

; The canonical decomposition of the text as displayed
; does not change if it does not at the replaced code point.

(defrulel image-of-pos-expand-many
  (implies (and (nat-listp ps)
                (natp j)
                (< j (len cps))
                (equal (len levels) (len cps))
                (equal (decompose
                        (bidi-mirror-chars
                         (pos-shown (pos-range j (+ 1 (len ext)))
                                    (append (take j cps)
                                            (cons d0 ext)
                                            (nthcdr (+ 1 j) cps))
                                    (levels-ins j (len ext) levels))
                         ver)
                        nil
                        ver)
                       (decompose
                        (bidi-mirror-chars (pos-shown (list j) cps levels)
                                           ver)
                        nil
                        ver)))
           (equal (decompose
                   (bidi-mirror-chars
                    (pos-shown (pos-expand-many ps j (len ext))
                               (append (take j cps)
                                       (cons d0 ext)
                                       (nthcdr (+ 1 j) cps))
                               (levels-ins j (len ext) levels))
                    ver)
                   nil
                   ver)
                  (decompose (bidi-mirror-chars (pos-shown ps cps levels) ver)
                             nil
                             ver)))
  :induct (len ps)
  :enable len
  :disable (pos-shown-of-pos-range pos-range-of-+1 pos-range-of-+2)
  :expand ((pos-expand-many ps j (len ext))
           (pos-shown ps cps levels)))

; The decomposition of the code point at position J, as displayed.

(defrulel bidi-mirror-char-in-terms-of-bidi-mirror-code-point
  (equal (bidi-mirror-char (make-bidi-shown-char :code-point cp :level level)
                           ver)
         (if (oddp (nfix level))
             (bidi-mirror-code-point cp ver)
           (code-point-fix cp)))
  :enable (bidi-mirror-char bidi-mirror-code-point))

(defrulel bidi-shown-chars-of-cons-and-cons
  (equal (bidi-shown-chars (cons cp cps) (cons level levels))
         (cons (make-bidi-shown-char :code-point cp :level level)
               (bidi-shown-chars cps levels)))
  :enable bidi-shown-chars)

(defrulel bidi-mirror-code-points-of-cons
  (equal (bidi-mirror-code-points (cons cp cps) ver)
         (cons (bidi-mirror-code-point cp ver)
               (bidi-mirror-code-points cps ver)))
  :enable bidi-mirror-code-points)

(defrulel decompose-of-decomposition
  (equal (decompose (decomposition cp nil ver) nil ver)
         (decomposition cp nil ver))
  :use (:instance decompose-when-undecomposable-listp
                  (cps (decomposition cp nil ver))
                  (compat nil)))

(defrulel block-image
  (implies (and (natp j)
                (< j (len cps))
                (equal (len levels) (len cps))
                (code-point-listp cps)
                (equal (decomposition (nth j cps) nil ver) (cons d0 ext))
                (code-point-p d0)
                (code-point-listp ext)
                (undecomposable-p d0 nil ver)
                (undecomposable-listp ext nil ver)
                (or (not (oddp (nfix (nth j levels))))
                    (bidi-right-to-left-decomposition-p (nth j cps) ver)))
           (equal (decompose
                   (bidi-mirror-chars
                    (pos-shown (pos-range j (+ 1 (len ext)))
                               (append (take j cps)
                                       (cons d0 ext)
                                       (nthcdr (+ 1 j) cps))
                               (levels-ins j (len ext) levels))
                    ver)
                   nil
                   ver)
                  (decompose
                   (bidi-mirror-chars (pos-shown (list j) cps levels) ver)
                   nil
                   ver)))
  :enable bidi-right-to-left-decomposition-p
  :disable (pos-range-of-+1 pos-range-of-+2))

; The text with the code point at position J
; replaced by its canonical decomposition.

(defrulel update-nth-of-take-at-last
  (implies (and (natp j)
                (< j (len x)))
           (equal (update-nth j d (take (+ 1 j) x))
                  (append (take j x) (list d))))
  :induct (nth j x)
  :enable (nth update-nth take len))

(defrulel ins-list-of-update-nth
  (implies (and (natp j)
                (< j (len x)))
           (equal (ins-list j ys (update-nth j d x))
                  (append (take j x) (cons d ys) (nthcdr (+ 1 j) x))))
  :enable ins-list)

(defrulel para-replace-step-lemma
  (implies (and (natp j)
                (< j (len cps))
                (code-point-listp cps)
                (equal (decomposition (nth j cps) nil ver) (cons d0 ext))
                (code-point-p d0)
                (code-point-listp ext)
                (undecomposable-p d0 nil ver)
                (undecomposable-listp ext nil ver)
                (bidi-decomposition-insertable-p (nth j cps) ver)
                (or (not (oddp (nth j (para-levels cps dir ver))))
                    (bidi-right-to-left-decomposition-p (nth j cps) ver)))
           (b* ((new (append (take j cps) (cons d0 ext) (nthcdr (+ 1 j) cps))))
             (and (equal (para-levels new dir ver)
                         (levels-ins j (len ext) (para-levels cps dir ver)))
                  (equal (decompose (bidi-mirror-chars
                                     (bidi-arrange-paragraph new dir ver)
                                     ver)
                                    nil
                                    ver)
                         (decompose (bidi-mirror-chars
                                     (bidi-arrange-paragraph cps dir ver)
                                     ver)
                                    nil
                                    ver)))))
  :enable (bidi-decomposition-insertable-p
           bidi-right-to-left-decomposition-p
           max)
  :use ((:instance para-of-ins-list
                   (x (update-nth j d0 cps))
                   (ys ext))
        (:instance image-of-pos-expand-many
                   (ps (pos-display cps (para-levels cps dir ver) ver))
                   (levels (para-levels cps dir ver)))
        (:instance block-image
                   (levels (para-levels cps dir ver)))))

(defrulel para-replace-step
  (implies (and (natp j)
                (< j (len cps))
                (code-point-listp cps)
                (bidi-decomposition-insertable-p (nth j cps) ver)
                (or (not (oddp (nth j (para-levels cps dir ver))))
                    (bidi-right-to-left-decomposition-p (nth j cps) ver)))
           (b* ((full (decomposition (nth j cps) nil ver))
                (new (append (take j cps) full (nthcdr (+ 1 j) cps))))
             (and (equal (para-levels new dir ver)
                         (levels-ins j
                                     (len (cdr full))
                                     (para-levels cps dir ver)))
                  (equal (decompose (bidi-mirror-chars
                                     (bidi-arrange-paragraph new dir ver)
                                     ver)
                                    nil
                                    ver)
                         (decompose (bidi-mirror-chars
                                     (bidi-arrange-paragraph cps dir ver)
                                     ver)
                                    nil
                                    ver)))))
  :enable acl2::cons-car-cdr
  :disable para-replace-step-lemma
  :expand ((append (decomposition (nth j cps) nil ver)
                   (nthcdr (+ 1 j) cps)))
  :use (:instance para-replace-step-lemma
                  (d0 (car (decomposition (nth j cps) nil ver)))
                  (ext (cdr (decomposition (nth j cps) nil ver)))))

;;;;;;;;;;;;;;;;;;;;

; Each code point at an odd level is displayed as its decomposition is.

(local
 (define odd-ok-p ((cps code-point-listp) (levels nat-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (and (or (not (oddp (nfix (car levels))))
                (bidi-right-to-left-decomposition-p (car cps) ver))
            (odd-ok-p (cdr cps) (cdr levels) ver)))
   :verify-guards nil
   :hooks nil))

(defrulel odd-ok-p-of-cons
  (equal (odd-ok-p (cons cp cps) levels ver)
         (and (or (not (oddp (nfix (car levels))))
                  (bidi-right-to-left-decomposition-p cp ver))
              (odd-ok-p cps (cdr levels) ver)))
  :enable odd-ok-p)

(defrulel odd-ok-p-when-not-consp
  (implies (not (consp cps))
           (odd-ok-p cps levels ver))
  :enable odd-ok-p)

(defrulel odd-ok-p-of-append
  (implies (equal (len a) (len c))
           (equal (odd-ok-p (append a b) (append c d) ver)
                  (and (odd-ok-p a c ver)
                       (odd-ok-p b d ver))))
  :induct (odd-ok-p a c ver)
  :enable (odd-ok-p len))

(local
 (defun take-induct-2 (n cps levels)
   (if (zp n)
       (list n cps levels)
     (take-induct-2 (- n 1) (cdr cps) (cdr levels)))))

(defrulel odd-ok-p-of-take
  (implies (and (odd-ok-p cps levels ver)
                (<= (nfix n) (len cps)))
           (odd-ok-p (take n cps) (take n levels) ver))
  :induct (take-induct-2 n cps levels)
  :enable (odd-ok-p len)
  :expand ((take n cps) (take n levels)))

(defrulel odd-ok-p-of-nthcdr
  (implies (odd-ok-p cps levels ver)
           (odd-ok-p (nthcdr n cps) (nthcdr n levels) ver))
  :induct (take-induct-2 n cps levels)
  :enable odd-ok-p
  :disable cdr-of-nthcdr-local
  :expand ((nthcdr n cps) (nthcdr n levels)))

(defrulel odd-ok-p-at-nth
  (implies (and (odd-ok-p cps levels ver)
                (< (nfix j) (len cps))
                (oddp (nfix (nth j levels))))
           (bidi-right-to-left-decomposition-p (nth j cps) ver))
  :induct (nth-induct-2 j cps levels)
  :enable (odd-ok-p nth len)
  :prep-lemmas
  ((defun nth-induct-2 (j cps levels)
     (if (or (zp j) (endp cps))
         (list j cps levels)
       (nth-induct-2 (- j 1) (cdr cps) (cdr levels))))))

(defrulel bidi-right-to-left-decomposition-p-when-undecomposable-p
  (implies (undecomposable-p cp nil ver)
           (bidi-right-to-left-decomposition-p cp ver))
  :enable (bidi-right-to-left-decomposition-p
           bidi-mirror-code-points))

(defrulel odd-ok-p-when-undecomposable-listp
  (implies (undecomposable-listp cps nil ver)
           (odd-ok-p cps levels ver))
  :induct (odd-ok-p cps levels ver)
  :enable odd-ok-p)

(defruledl take-of-+1-in-terms-of-take
  (implies (and (natp j)
                (< j (len x)))
           (equal (take (+ 1 j) x)
                  (append (take j x) (list (nth j x)))))
  :induct (nth j x)
  :enable (take nth len))

(defruledl levels-ins-alt
  (implies (and (natp j)
                (< j (len levels)))
           (equal (levels-ins j m levels)
                  (append (take j levels)
                          (cons (nth j levels)
                                (append (repeat m (nth j levels))
                                        (nthcdr (+ 1 j) levels))))))
  :enable (levels-ins take-of-+1-in-terms-of-take))

(defrulel odd-ok-p-of-replacement
  (implies (and (odd-ok-p cps levels ver)
                (natp j)
                (< j (len cps))
                (equal (len levels) (len cps))
                (consp full)
                (undecomposable-listp full nil ver))
           (odd-ok-p (append (take j cps) full (nthcdr (+ 1 j) cps))
                     (levels-ins j (len (cdr full)) levels)
                     ver))
  :enable levels-ins-alt
  :expand ((append full (nthcdr (+ 1 j) cps)))
  :use (:instance odd-ok-p-of-append
                  (a (cdr full))
                  (b (nthcdr (+ 1 j) cps))
                  (c (repeat (len (cdr full)) (nth j levels)))
                  (d (nthcdr (+ 1 j) levels))))

;;;;;;;;;;;;;;;;;;;;

; The text with the first K code points replaced by their decompositions.

(local
 (define decompose-prefix ((k natp) (cps code-point-listp) (ver versionp))
   (append (decompose (take k cps) nil ver)
           (nthcdr k cps))
   :verify-guards nil
   :hooks nil))

(defrulel decompose-prefix-of-zero
  (implies (true-listp cps)
           (equal (decompose-prefix 0 cps ver)
                  cps))
  :enable decompose-prefix)

(defrulel decompose-prefix-of-len
  (implies (true-listp cps)
           (equal (decompose-prefix (len cps) cps ver)
                  (decompose cps nil ver)))
  :enable decompose-prefix)

(defrulel code-point-listp-of-decompose-prefix
  (implies (and (code-point-listp cps)
                (<= (nfix k) (len cps)))
           (code-point-listp (decompose-prefix k cps ver)))
  :enable decompose-prefix)

(defrulel decompose-of-take-of-+1
  (implies (and (natp k)
                (< k (len cps)))
           (equal (decompose (take (+ 1 k) cps) nil ver)
                  (append (decompose (take k cps) nil ver)
                          (decomposition (nth k cps) nil ver))))
  :use (:instance take-of-+1-in-terms-of-take (j k) (x cps)))

(defrulel nthcdr-of-append-beyond
  (implies (<= (len a) (nfix n))
           (equal (nthcdr n (append a b))
                  (nthcdr (- (nfix n) (len a)) b)))
  :induct (nthcdr n a)
  :enable (nthcdr len))

(defrulel decompose-prefix-of-+1
  (implies (and (natp k)
                (< k (len cps))
                (true-listp cps))
           (b* ((j (len (decompose (take k cps) nil ver)))
                (prefix (decompose-prefix k cps ver)))
             (equal (decompose-prefix (+ 1 k) cps ver)
                    (append (take j prefix)
                            (decomposition (nth k cps) nil ver)
                            (nthcdr (+ 1 j) prefix)))))
  :enable decompose-prefix)

(defrulel nth-of-decompose-prefix
  (implies (and (natp k)
                (< k (len cps)))
           (equal (nth (len (decompose (take k cps) nil ver))
                       (decompose-prefix k cps ver))
                  (nth k cps)))
  :enable decompose-prefix)

(defrulel len-of-decompose-prefix-bound
  (implies (and (natp k)
                (< k (len cps)))
           (< (len (decompose (take k cps) nil ver))
              (len (decompose-prefix k cps ver))))
  :rule-classes :linear
  :enable decompose-prefix)

;;;;;;;;;;;;;;;;;;;;

; Replacing the code points one by one by their decompositions.

(defrulel bidi-decomposition-insertable-p-of-nth
  (implies (and (bidi-decompositions-insertable-p cps ver)
                (< (nfix k) (len cps)))
           (bidi-decomposition-insertable-p (nth k cps) ver))
  :induct (nth k cps)
  :enable (nth len))

; The step is from K - 1 to K, and not from K to K + 1,
; so that it rewrites the conclusion of the induction step
; of the theorem PARA-DECOMPOSE-PREFIX below.

(defrulel para-decompose-prefix-step
  (implies (and (code-point-listp cps)
                (posp k)
                (<= k (len cps))
                (bidi-decomposition-insertable-p (nth (- k 1) cps) ver)
                (odd-ok-p (decompose-prefix (- k 1) cps ver)
                          (para-levels (decompose-prefix (- k 1) cps ver)
                                       dir
                                       ver)
                          ver))
           (and (odd-ok-p (decompose-prefix k cps ver)
                          (para-levels (decompose-prefix k cps ver) dir ver)
                          ver)
                (equal (decompose (bidi-mirror-chars
                                   (bidi-arrange-paragraph
                                    (decompose-prefix k cps ver)
                                    dir
                                    ver)
                                   ver)
                                  nil
                                  ver)
                       (decompose (bidi-mirror-chars
                                   (bidi-arrange-paragraph
                                    (decompose-prefix (- k 1) cps ver)
                                    dir
                                    ver)
                                   ver)
                                  nil
                                  ver))))
  :disable (decompose-prefix-of-+1
            para-replace-step
            odd-ok-p-of-replacement
            odd-ok-p-at-nth)
  :use ((:instance decompose-prefix-of-+1 (k (- k 1)))
        (:instance para-replace-step
                   (cps (decompose-prefix (- k 1) cps ver))
                   (j (len (decompose (take (- k 1) cps) nil ver))))
        (:instance odd-ok-p-at-nth
                   (cps (decompose-prefix (- k 1) cps ver))
                   (levels (para-levels (decompose-prefix (- k 1) cps ver)
                                        dir
                                        ver))
                   (j (len (decompose (take (- k 1) cps) nil ver))))
        (:instance odd-ok-p-of-replacement
                   (cps (decompose-prefix (- k 1) cps ver))
                   (levels (para-levels (decompose-prefix (- k 1) cps ver)
                                        dir
                                        ver))
                   (j (len (decompose (take (- k 1) cps) nil ver)))
                   (full (decomposition (nth (- k 1) cps) nil ver)))
        (:instance natp-of-nth-when-nat-listp-local
                   (x (para-levels (decompose-prefix (- k 1) cps ver)
                                   dir
                                   ver))
                   (n (len (decompose (take (- k 1) cps) nil ver))))))

(local
 (defun prefix-induct (k)
   (if (zp k)
       k
     (prefix-induct (- k 1)))))

(defrulel para-decompose-prefix
  (implies (and (code-point-listp cps)
                (natp k)
                (<= k (len cps))
                (bidi-decompositions-insertable-p cps ver)
                (odd-ok-p cps (para-levels cps dir ver) ver))
           (and (odd-ok-p (decompose-prefix k cps ver)
                          (para-levels (decompose-prefix k cps ver) dir ver)
                          ver)
                (equal (decompose (bidi-mirror-chars
                                   (bidi-arrange-paragraph
                                    (decompose-prefix k cps ver)
                                    dir
                                    ver)
                                   ver)
                                  nil
                                  ver)
                       (decompose (bidi-mirror-chars
                                   (bidi-arrange-paragraph cps dir ver)
                                   ver)
                                  nil
                                  ver))))
  :induct (prefix-induct k)
  :disable bidi-arrange-paragraph-in-terms-of-pos-display)

;;;;;;;;;;;;;;;;;;;;

; The levels of every character are in the order of display,
; so the condition on the characters displayed at odd levels
; is a condition on every character at an odd level.

(defrulel member-of-bidi-positions-with-level
  (implies (and (nat-listp levels)
                (natp p)
                (natp s)
                (<= s p)
                (< p (+ s (len levels))))
           (member-equal p (bidi-positions-with-level levels s)))
  :induct (bidi-positions-with-level levels s)
  :enable (bidi-positions-with-level len))

(defrulel member-of-pos-move-marks
  (implies (and (nat-listp ps)
                (nat-listp pending)
                (or (member-equal p ps)
                    (member-equal p pending)))
           (member-equal p (pos-move-marks ps pending cps levels ver)))
  :induct (pos-move-marks ps pending cps levels ver)
  :enable pos-move-marks)

(defrulel member-of-pos-display
  (implies (and (nat-listp levels)
                (natp p)
                (< p (len levels)))
           (member-equal p (pos-display cps levels ver)))
  :enable pos-display
  :use (:instance member-of-pos-move-marks
                  (ps (bidi-order-of-levels levels))
                  (pending nil)))

(defrulel right-to-left-when-member
  (implies (and (bidi-right-to-left-decompositions-p (pos-shown ps cps levels)
                                                     ver)
                (member-equal p ps)
                (natp p)
                (oddp (nfix (nth p levels))))
           (bidi-right-to-left-decomposition-p (nth p cps) ver))
  :induct (len ps)
  :enable (bidi-right-to-left-decompositions-p len))

(defrulel nthcdr-when-at-least-len-local
  (implies (and (true-listp x)
                (<= (len x) (nfix n)))
           (equal (nthcdr n x)
                  nil))
  :induct (nthcdr n x)
  :enable (nthcdr len))

(local
 (defun up-induct (s n)
   (declare (xargs :measure (nfix (- (nfix n) (nfix s)))
                   :hints (("Goal" :in-theory (enable o-p o-finp o<)))))
   (if (< (nfix s) (nfix n))
       (up-induct (+ 1 (nfix s)) n)
     s)))

(defrulel odd-ok-p-of-nthcdr-from-display
  (implies (and (code-point-listp cps)
                (nat-listp levels)
                (equal (len levels) (len cps))
                (bidi-right-to-left-decompositions-p
                 (pos-shown (pos-display cps levels ver) cps levels)
                 ver)
                (natp s))
           (odd-ok-p (nthcdr s cps) (nthcdr s levels) ver))
  :induct (up-induct s (len cps))
  :enable odd-ok-p
  :expand ((odd-ok-p (nthcdr s cps) (nthcdr s levels) ver)))

;;;;;;;;;;;;;;;;;;;;

; The two steps for a paragraph.

(defrulel para-decompose
  (implies (and (code-point-listp cps)
                (bidi-decompositions-insertable-p cps ver)
                (bidi-right-to-left-decompositions-p
                 (bidi-arrange-paragraph cps dir ver)
                 ver))
           (equal (decompose (bidi-mirror-chars
                              (bidi-arrange-paragraph (decompose cps nil ver)
                                                      dir
                                                      ver)
                              ver)
                             nil
                             ver)
                  (decompose (bidi-mirror-chars
                              (bidi-arrange-paragraph cps dir ver)
                              ver)
                             nil
                             ver)))
  :disable (para-decompose-prefix
            bidi-arrange-paragraph-in-terms-of-pos-display)
  :use ((:instance para-decompose-prefix (k (len cps)))
        (:instance odd-ok-p-of-nthcdr-from-display
                   (s 0)
                   (levels (para-levels cps dir ver)))
        bidi-arrange-paragraph-in-terms-of-pos-display))

(defrulel swap-ok-listp-when-nonspacing
  (implies (and (undecomposable-listp cps nil ver)
                (bidi-non-starters-nonspacing-p cps ver))
           (swap-ok-listp cps ver))
  :induct (len cps)
  :enable (len swap-ok))

(defrulel para-image-of-nfd
  (implies (bidi-non-starters-nonspacing-p (decompose cps nil ver) ver)
           (equal (para-image (nfd cps ver) dir ver)
                  (para-image (decompose cps nil ver) dir ver)))
  :enable nfd
  :use (:instance para-image-of-canonical-order
                  (u nil)
                  (w (decompose cps nil ver))))

;;;;;;;;;;;;;;;;;;;;

; The non-starters of a text and of its canonical order.

(defruled bidi-non-starters-nonspacing-p-of-canonical-order-insert
  (equal (bidi-non-starters-nonspacing-p
          (canonical-order-insert cp cps ver)
          ver)
         (and (or (starter-p cp ver)
                  (equal (bidi-class-kind (code-point-bidi-class cp ver))
                         :nonspacing-mark))
              (bidi-non-starters-nonspacing-p cps ver)))
  :induct (canonical-order-insert cp cps ver)
  :enable canonical-order-insert
  :prep-lemmas
  ((defrule bidi-non-starters-nonspacing-p-of-code-point-list-fix
     (equal (bidi-non-starters-nonspacing-p (code-point-list-fix cps) ver)
            (bidi-non-starters-nonspacing-p cps ver))
     :induct (len cps)
     :enable len)))

(defruled bidi-non-starters-nonspacing-p-of-canonical-order
  (equal (bidi-non-starters-nonspacing-p (canonical-order cps ver) ver)
         (bidi-non-starters-nonspacing-p cps ver))
  :induct (canonical-order cps ver)
  :enable (canonical-order
           bidi-non-starters-nonspacing-p-of-canonical-order-insert))

; The theorem for one paragraph.

(defruled bidi-arrange-paragraph-of-nfd
  (implies (and (code-point-listp cps)
                (bidi-decompositions-insertable-p cps ver)
                (bidi-right-to-left-decompositions-p
                 (bidi-arrange-paragraph cps dir ver)
                 ver)
                (bidi-non-starters-nonspacing-p (nfd cps ver) ver))
           (equal (nfd (bidi-mirror-chars
                        (bidi-arrange-paragraph (nfd cps ver) dir ver)
                        ver)
                       ver)
                  (nfd (bidi-mirror-chars
                        (bidi-arrange-paragraph cps dir ver)
                        ver)
                       ver)))
  :enable (nfd
           para-image
           bidi-non-starters-nonspacing-p-of-canonical-order)
  :disable (para-decompose para-image-of-nfd)
  :use (para-decompose para-image-of-nfd))
