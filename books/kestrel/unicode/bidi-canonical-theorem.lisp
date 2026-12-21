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

(local (include-book "bidi-canonical-paragraph"))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable fix nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-canonical-equivalence-theorem
  :parents (bidi-canonical-equivalence)
  :short "Under three conditions,
          the Unicode Bidirectional Algorithm
          displays canonically equivalent texts
          in canonically equivalent ways."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conditions are on a text,
     the direction of its paragraphs and a version of Unicode
     (see @(tsee bidi-canonical-conditions-p)):
     every non-starter of the text in Normalization Form D
     has the class @('NSM') (@('Nonspacing_Mark'));
     the canonical decomposition of each code point of the text
     is, to the algorithm, a character like the code point
     followed by characters that can be inserted after it,
     which holds of every text from Unicode 18.0.0 on
     and, before, of every text without three Balinese vowel signs;
     and every character that the algorithm displays
     at a right-to-left level
     is displayed as its canonical decomposition is,
     which holds of every character
     but the precomposed Hangul syllables and eleven others.")
   (xdoc::p
    "The algorithm displays a text that meets the conditions
     in a way canonically equivalent to the way
     it displays the text in Normalization Form D
     (see @(tsee bidi-display-of-nfd)).
     Two canonically equivalent texts
     have the same form in Normalization Form D
     (see @(tsee canonical-equivalent-p)),
     so the algorithm displays them in canonically equivalent ways
     when both meet the conditions
     (see @(tsee bidi-display-of-canonical-equivalents)).
     For each condition, there are two canonically equivalent texts
     that meet the other two conditions
     and that the algorithm does not display in canonically equivalent ways
     (see @(see bidi-canonical-conditions-needed)).")
   (xdoc::p
    "The proof goes one paragraph at a time.
     A paragraph separator is a starter
     and its own canonical decomposition
     (see @(see bidi-paragraph-separators-of-canonical-decompositions)),
     so the paragraphs of the text in Normalization Form D
     are the paragraphs of the text, each in Normalization Form D.")
   (xdoc::p
    "In a paragraph, each code point is first replaced
     by its canonical decomposition.
     By the second condition,
     the code points of the decomposition get the level of the code point,
     and the other characters keep their levels
     (see @(tsee bidi-decomposition-insertable-p)).
     At an even level, rules L2 and L3 display
     the code points of the decomposition one after the other
     where they displayed the code point.
     At an odd level, by the third condition,
     the code points of the decomposition after the first
     are combining marks, which rules L2 and L3 also display that way,
     and the canonical decomposition of what rule L4
     puts in the place of the code point
     is the canonical decomposition of what it puts
     in the places of the code points of the decomposition
     (see @(tsee bidi-right-to-left-decomposition-p)).")
   (xdoc::p
    "Then the code points are put in canonical order,
     which exchanges two non-starters next to each other.
     By the first condition, both have the class @('NSM'),
     and neither is a bracket,
     so the algorithm sees the same characters
     and gives every character the same level.
     Both are combining marks that rule L4 does not change
     (see @(see bidi-non-starters-are-marks)),
     so the text as displayed changes
     by the same exchange of two code points next to each other,
     which does not change its form in Normalization Form D.")
   (xdoc::p
    "The proof is in the books
     @('bidi-insertion-display') (rules L2 and L3 on a paragraph
     into which a character is inserted),
     @('bidi-canonical-paragraph') (a paragraph)
     and @('bidi-canonical-theorem') (a text)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-canonical-conditions-p ((cps code-point-listp)
                                     (direction paragraph-direction-p)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check the conditions under which the Unicode Bidirectional Algorithm
          displays a text in a way canonically equivalent
          to the way it displays the text in Normalization Form D."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conditions are three.")
   (xdoc::ol
    (xdoc::li
     "Every non-starter of the text in Normalization Form D
      has the bidirectional class @('NSM') (@('Nonspacing_Mark'))
      (see @(tsee bidi-non-starters-nonspacing-p)).
      Canonically equivalent texts,
      which have the same form in Normalization Form D,
      meet this condition or not together.")
    (xdoc::li
     "The canonical decomposition of each code point of the text
      is, to the algorithm, a character like the code point
      followed by characters that can be inserted after it
      (see @(tsee bidi-decompositions-insertable-p)).
      This holds of every text from Unicode 18.0.0 on,
      and before of every text that has none of
      the Balinese vowel signs U+1B3B, U+1B3D and U+1B43
      (see @(see bidi-decompositions-insertable)).")
    (xdoc::li
     "Every character that the algorithm displays
      at a right-to-left level
      is displayed as its canonical decomposition is
      (see @(tsee bidi-right-to-left-decompositions-p)):
      it is not a precomposed Hangul syllable
      nor one of eleven other code points
      (see @(see bidi-right-to-left-decomposition-exceptions)).")))
  (and (bidi-non-starters-nonspacing-p (nfd cps ver) ver)
       (bidi-decompositions-insertable-p cps ver)
       (bidi-right-to-left-decompositions-p (bidi-arrange cps direction ver)
                                            ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Canonical order does not move anything across a starter.

(defrulel canonical-order-insert-of-append-of-starter
  (implies (and (starter-p s ver)
                (code-point-listp y)
                (code-point-p s)
                (code-point-listp z))
           (equal (canonical-order-insert c (append y (cons s z)) ver)
                  (append (canonical-order-insert c y ver) (cons s z))))
  :induct (canonical-order-insert c y ver)
  :enable (canonical-order-insert starter-p)
  :expand ((:free (a b) (canonical-order-insert c (cons a b) ver))
           (canonical-order-insert c nil ver)))

(defrulel canonical-order-of-append-of-starter
  (implies (and (starter-p s ver)
                (code-point-listp u)
                (code-point-p s)
                (code-point-listp v))
           (equal (canonical-order (append u (cons s v)) ver)
                  (append (canonical-order u ver)
                          (cons s (canonical-order v ver)))))
  :induct (canonical-order u ver)
  :enable (canonical-order starter-p)
  :expand ((canonical-order (cons s v) ver)))

;;;;;;;;;;;;;;;;;;;;

; Paragraph separators.

(local
 (define separator-p ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (equal (bidi-class-kind (code-point-bidi-class cp ver))
          :paragraph-separator)
   :hooks (:fix)))

(local
 (std::deflist no-separators-p (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (not (separator-p x ver))))

(defrulel bidi-paragraph-length-when-no-separators-p
  (implies (no-separators-p cps ver)
           (equal (bidi-paragraph-length (code-points-to-bidi-chars cps ver))
                  (len cps)))
  :induct (len cps)
  :enable (len separator-p code-point-bidi-char)
  :expand ((code-points-to-bidi-chars cps ver)
           (:free (a b) (bidi-paragraph-length (cons a b)))
           (bidi-paragraph-length nil)))

(defrulel bidi-paragraph-length-of-append-of-separator
  (implies (and (no-separators-p a ver)
                (separator-p b ver))
           (equal (bidi-paragraph-length
                   (code-points-to-bidi-chars (append a (cons b r)) ver))
                  (+ 1 (len a))))
  :induct (len a)
  :enable (len separator-p code-point-bidi-char)
  :expand ((:free (x y) (code-points-to-bidi-chars (cons x y) ver))
           (:free (x y) (bidi-paragraph-length (cons x y)))))

; The first paragraph of a text: the text, if it has no separator;
; otherwise the code points before the first separator and the separator.

(defrulel bidi-paragraph-length-cases
  (b* ((n (bidi-paragraph-length (code-points-to-bidi-chars cps ver))))
    (or (and (no-separators-p cps ver)
             (equal n (len cps)))
        (and (< 0 n)
             (<= n (len cps))
             (separator-p (nth (- n 1) cps) ver)
             (no-separators-p (take (- n 1) cps) ver))))
  :rule-classes nil
  :induct (len cps)
  :enable (len separator-p code-point-bidi-char nth fix)
  :expand ((code-points-to-bidi-chars cps ver)
           (:free (a b) (bidi-paragraph-length (cons a b)))
           (bidi-paragraph-length nil)
           (take (bidi-paragraph-length
                  (code-points-to-bidi-chars (cdr cps) ver))
                 cps)))

; No canonical decomposition of a code point that is not a separator
; has a separator, and canonical order keeps the code points.

(defrulel no-separators-p-when-subsetp-of-decomposition
  (implies (and (not (separator-p cp ver))
                (subsetp-equal x (decomposition cp nil ver)))
           (no-separators-p x ver))
  :induct (len x)
  :enable (len separator-p subsetp-equal)
  :hints (("Subgoal *1/1"
           :use (:instance paragraph-separator-when-in-decomposition
                           (c (car x))))))

(defrulel decompose-of-cons
  (equal (decompose (cons cp cps) compat ver)
         (append (decomposition cp compat ver)
                 (decompose cps compat ver)))
  :enable decompose)

(defrulel no-separators-p-of-decompose
  (implies (no-separators-p cps ver)
           (no-separators-p (decompose cps nil ver) ver))
  :induct (len cps)
  :enable (len decompose)
  :hints (("Subgoal *1/1"
           :use (:instance no-separators-p-when-subsetp-of-decomposition
                           (cp (car cps))
                           (x (decomposition (car cps) nil ver))))))

(defrulel no-separators-p-of-canonical-order-insert
  (implies (and (not (separator-p cp ver))
                (no-separators-p cps ver))
           (no-separators-p (canonical-order-insert cp cps ver) ver))
  :induct (canonical-order-insert cp cps ver)
  :enable canonical-order-insert
  :prep-lemmas
  ((defrule no-separators-p-of-code-point-list-fix
     (equal (no-separators-p (code-point-list-fix cps) ver)
            (no-separators-p cps ver))
     :induct (len cps)
     :enable len)))

(defrulel no-separators-p-of-canonical-order
  (implies (no-separators-p cps ver)
           (no-separators-p (canonical-order cps ver) ver))
  :induct (canonical-order cps ver)
  :enable canonical-order)

(defrulel no-separators-p-of-nfd
  (implies (no-separators-p cps ver)
           (no-separators-p (nfd cps ver) ver))
  :enable nfd)

; The paragraphs of a text in Normalization Form D.

(defrulel nfd-of-append-of-separator
  (implies (and (code-point-listp a)
                (code-point-p b)
                (separator-p b ver))
           (equal (nfd (append a (cons b r)) ver)
                  (append (nfd a ver) (cons b (nfd r ver)))))
  :enable (nfd separator-p))

(defrulel true-listp-when-code-point-listp-local
  (implies (code-point-listp x)
           (true-listp x)))

(defrulel nthcdr-when-at-least-len
  (implies (and (true-listp x)
                (<= (len x) (nfix n)))
           (equal (nthcdr n x)
                  nil))
  :induct (nthcdr n x)
  :enable (nthcdr len nfix)
  :disable acl2::nthcdr-of-cdr)

(defrulel nfd-when-not-consp
  (implies (not (consp cps))
           (equal (nfd cps ver)
                  nil))
  :enable (nfd decompose canonical-order))

(defrulel bidi-arrange-when-not-consp
  (implies (not (consp cps))
           (equal (bidi-arrange cps dir ver)
                  nil))
  :enable bidi-arrange)

(defrulel consp-of-canonical-order-insert
  (consp (canonical-order-insert cp cps ver))
  :expand ((canonical-order-insert cp cps ver)))

(defrulel consp-of-canonical-order
  (equal (consp (canonical-order cps ver))
         (consp cps))
  :expand ((canonical-order cps ver)))

(defrulel consp-of-nfd
  (equal (consp (nfd cps ver))
         (consp cps))
  :enable nfd)

(defrulel nthcdr-of-append-beyond
  (implies (<= (len a) (nfix n))
           (equal (nthcdr n (append a b))
                  (nthcdr (- (nfix n) (len a)) b)))
  :induct (nthcdr n a)
  :enable (nthcdr len)
  :disable acl2::nthcdr-of-cdr)

(defrulel bidi-arrange-of-nfd-of-append-of-separator
  (implies (and (code-point-listp a)
                (code-point-p b)
                (code-point-listp r)
                (no-separators-p a ver)
                (separator-p b ver))
           (equal (bidi-arrange (nfd (append a (cons b r)) ver) dir ver)
                  (append (bidi-arrange-paragraph (append (nfd a ver) (list b))
                                                  dir
                                                  ver)
                          (bidi-arrange (nfd r ver) dir ver))))
  :expand ((bidi-arrange (append (nfd a ver) (cons b (nfd r ver))) dir ver)))

(local
 (defun dec-induct (n x)
   (if (or (zp n)
           (endp x))
       (list n x)
     (dec-induct (- n 1) (cdr x)))))

(defruledl split-at-nth
  (implies (and (posp n)
                (<= n (len x))
                (true-listp x))
           (equal (append (take (- n 1) x) (cons (nth (- n 1) x) (nthcdr n x)))
                  x))
  :induct (dec-induct n x)
  :enable (nth take nthcdr len)
  :disable acl2::nthcdr-of-cdr)

(defruledl take-as-append
  (implies (and (posp n)
                (<= n (len x)))
           (equal (take n x)
                  (append (take (- n 1) x) (list (nth (- n 1) x)))))
  :induct (dec-induct n x)
  :enable (nth take len))

(defrulel bidi-arrange-of-nfd-split
  (implies (and (code-point-listp cps)
                (consp cps))
           (b* ((n (bidi-paragraph-length (code-points-to-bidi-chars cps ver))))
             (equal (bidi-arrange (nfd cps ver) dir ver)
                    (append (bidi-arrange-paragraph (nfd (take n cps) ver)
                                                    dir
                                                    ver)
                            (bidi-arrange (nfd (nthcdr n cps) ver) dir ver)))))
  :use (bidi-paragraph-length-cases
        (:instance bidi-arrange-of-nfd-of-append-of-separator
                   (a (take (+ -1 (bidi-paragraph-length
                                   (code-points-to-bidi-chars cps ver)))
                            cps))
                   (b (nth (+ -1 (bidi-paragraph-length
                                  (code-points-to-bidi-chars cps ver)))
                           cps))
                   (r (nthcdr (bidi-paragraph-length
                               (code-points-to-bidi-chars cps ver))
                              cps)))
        (:instance split-at-nth
                   (n (bidi-paragraph-length
                       (code-points-to-bidi-chars cps ver)))
                   (x cps))
        (:instance take-as-append
                   (n (bidi-paragraph-length
                       (code-points-to-bidi-chars cps ver)))
                   (x cps)))
  :expand ((bidi-arrange (nfd cps ver) dir ver)))

;;;;;;;;;;;;;;;;;;;;

; The conditions, paragraph by paragraph.

(defrulel bidi-right-to-left-decompositions-p-of-append
  (equal (bidi-right-to-left-decompositions-p (append x y) ver)
         (and (bidi-right-to-left-decompositions-p x ver)
              (bidi-right-to-left-decompositions-p y ver)))
  :induct (len x)
  :enable (bidi-right-to-left-decompositions-p len))

(defrulel bidi-non-starters-nonspacing-p-of-decompose-of-take-and-nthcdr
  (implies (and (bidi-non-starters-nonspacing-p (decompose cps nil ver) ver)
                (true-listp cps)
                (<= (nfix n) (len cps)))
           (and (bidi-non-starters-nonspacing-p (decompose (take n cps) nil ver)
                                                ver)
                (bidi-non-starters-nonspacing-p (decompose (nthcdr n cps)
                                                           nil
                                                           ver)
                                                ver)))
  :use (:instance decompose-of-append
                  (cps1 (take n cps))
                  (cps2 (nthcdr n cps))
                  (compat nil)))

(defrulel bidi-mirror-chars-of-append
  (equal (bidi-mirror-chars (append x y) ver)
         (append (bidi-mirror-chars x ver) (bidi-mirror-chars y ver)))
  :induct (len x)
  :enable (bidi-mirror-chars len))

;;;;;;;;;;;;;;;;;;;;

; The form in Normalization Form D of two texts one after the other
; depends only on the forms of the two texts.

(local
 (defun nfd-append (x y ver)
   (canonical-order (append x y) ver)))

(local (in-theory (disable nfd-append)))

(defrulel nfd-of-append
  (equal (nfd (append x y) ver)
         (nfd-append (nfd x ver) (nfd y ver) ver))
  :enable (nfd
           nfd-append
           canonical-order-of-append-of-canonical-order-arg1
           canonical-order-of-append-of-canonical-order-arg2))

(defrulel bidi-non-starters-nonspacing-p-of-nfd
  (equal (bidi-non-starters-nonspacing-p (nfd cps ver) ver)
         (bidi-non-starters-nonspacing-p (decompose cps nil ver) ver))
  :enable (nfd bidi-non-starters-nonspacing-p-of-canonical-order))

;;;;;;;;;;;;;;;;;;;;

; The theorem for a text, paragraph by paragraph.

(defrulel nfd-of-bidi-display-of-nfd-lemma
  (implies (and (code-point-listp cps)
                (bidi-decompositions-insertable-p cps ver)
                (bidi-right-to-left-decompositions-p (bidi-arrange cps dir ver)
                                                     ver)
                (bidi-non-starters-nonspacing-p (nfd cps ver) ver))
           (equal (nfd (bidi-display (nfd cps ver) dir ver) ver)
                  (nfd (bidi-display cps dir ver) ver)))
  :induct (bidi-arrange cps dir ver)
  :enable (bidi-display
           (:induction bidi-arrange)
           bidi-arrange-paragraph-of-nfd)
  :expand ((bidi-arrange cps dir ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule bidi-display-of-nfd
  :short "The Unicode Bidirectional Algorithm displays
          a text that meets the conditions
          in a way canonically equivalent to the way
          it displays the text in Normalization Form D."
  (implies (bidi-canonical-conditions-p cps direction ver)
           (canonical-equivalent-p (bidi-display (nfd cps ver) direction ver)
                                   (bidi-display cps direction ver)
                                   ver))
  :enable (bidi-canonical-conditions-p canonical-equivalent-p)
  :use (:instance nfd-of-bidi-display-of-nfd-lemma
                  (cps (code-point-list-fix cps))
                  (dir direction)))

(defrule bidi-display-of-canonical-equivalents
  :short "The Unicode Bidirectional Algorithm displays
          two canonically equivalent texts that meet the conditions
          in canonically equivalent ways."
  (implies (and (canonical-equivalent-p x y ver)
                (bidi-canonical-conditions-p x direction ver)
                (bidi-canonical-conditions-p y direction ver))
           (canonical-equivalent-p (bidi-display x direction ver)
                                   (bidi-display y direction ver)
                                   ver))
  :enable canonical-equivalent-p
  :disable bidi-display-of-nfd
  :use ((:instance bidi-display-of-nfd (cps x))
        (:instance bidi-display-of-nfd (cps y))))
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-canonical-conditions-needed
  :short "For each condition, two canonically equivalent texts
          that meet the other two conditions
          and that the Unicode Bidirectional Algorithm
          does not display in canonically equivalent ways."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorem below says which of the conditions of
     @(tsee bidi-canonical-conditions-p),
     in their order there,
     the texts of four examples meet,
     with the paragraph direction of each example.
     Each example has two canonically equivalent texts
     that the algorithm does not display in canonically equivalent ways:
     in every version for three of them,
     and in Unicode 16.0.0 and 17.0.0 for the Balinese texts.")
   (xdoc::ul
    (xdoc::li
     "The first condition:
      the texts of @(see bidi-display-of-canonical-equivalents-example)
      meet the other two and not this one,
      since U+1D165 is a non-starter of class @('L').")
    (xdoc::li
     "The second condition:
      the texts of @(see bidi-balinese-canonical-equivalents-example)
      meet the other two,
      and the one with U+1B3B meets this one
      only from Unicode 18.0.0 on.")
    (xdoc::li
     "The third condition:
      the texts of @(see bidi-hangul-canonical-equivalents-example)
      and those of @(see bidi-mirroring-of-canonical-equivalents-example)
      meet the other two,
      and the one with U+AC00 and the one with U+2224
      do not meet this one.")))

  (defrulel bidi-canonical-conditions-of-examples-at-version-fix
    (flet ((conditions (cps direction ver)
             (list (bidi-non-starters-nonspacing-p (nfd cps ver) ver)
                   (bidi-decompositions-insertable-p cps ver)
                   (bidi-right-to-left-decompositions-p
                    (bidi-arrange cps direction ver)
                    ver))))
      (b* ((ver (version-fix ver))
           (ltr (paragraph-direction-left-to-right))
           (rtl (paragraph-direction-right-to-left))
           (v18 (version<= (version-v18.0.0) ver)))
        (and (equal (conditions '(#x05D0 #x05D1 #x1D165 #x0323) ltr ver)
                    '(nil t t))
             (equal (conditions '(#x05D0 #x05D1 #x0323 #x1D165) ltr ver)
                    '(nil t t))
             (equal (conditions '(#x05D0 #x1B3B) rtl ver)
                    (list t v18 t))
             (equal (conditions '(#x05D0 #x1B3A #x1B35) rtl ver)
                    '(t t t))
             (equal (conditions '(#x202E #xAC00) ltr ver)
                    '(t t nil))
             (equal (conditions '(#x202E #x1100 #x1161) ltr ver)
                    '(t t t))
             (equal (conditions '(#x05D0 #x2224 #x05D1) ltr ver)
                    '(t t nil))
             (equal (conditions '(#x05D0 #x2223 #x0338 #x05D1) ltr ver)
                    '(t t t)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-canonical-conditions-of-examples
    (flet ((conditions (cps direction ver)
             (list (bidi-non-starters-nonspacing-p (nfd cps ver) ver)
                   (bidi-decompositions-insertable-p cps ver)
                   (bidi-right-to-left-decompositions-p
                    (bidi-arrange cps direction ver)
                    ver))))
      (b* ((ltr (paragraph-direction-left-to-right))
           (rtl (paragraph-direction-right-to-left))
           (v18 (version<= (version-v18.0.0) ver)))
        (and (equal (conditions '(#x05D0 #x05D1 #x1D165 #x0323) ltr ver)
                    '(nil t t))
             (equal (conditions '(#x05D0 #x05D1 #x0323 #x1D165) ltr ver)
                    '(nil t t))
             (equal (conditions '(#x05D0 #x1B3B) rtl ver)
                    (list t v18 t))
             (equal (conditions '(#x05D0 #x1B3A #x1B35) rtl ver)
                    '(t t t))
             (equal (conditions '(#x202E #xAC00) ltr ver)
                    '(t t nil))
             (equal (conditions '(#x202E #x1100 #x1161) ltr ver)
                    '(t t t))
             (equal (conditions '(#x05D0 #x2224 #x05D1) ltr ver)
                    '(t t nil))
             (equal (conditions '(#x05D0 #x2223 #x0338 #x05D1) ltr ver)
                    '(t t t)))))
    :rule-classes nil
    :use bidi-canonical-conditions-of-examples-at-version-fix))
