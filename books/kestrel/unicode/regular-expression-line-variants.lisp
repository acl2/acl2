; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "regular-expressions")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regular-expression-line-variants
  :parents (regular-expression-boundaries nonconforming-behavior)
  :short "The line boundaries of regular expression engines
          that have fewer line terminators than [UTS #18]."
  :long
  (xdoc::topstring
   (xdoc::p
    "These definitions are of a behavior
     that is not what a Unicode specification asks for
     (see @(see nonconforming-behavior)).
     [UTS #18, Section 1.6] asks that the start and the end of a line
     be recognized at each of the newline sequences,
     which have seven code points:
     those boundaries are @(tsee regular-expression-start-of-line)
     and @(tsee regular-expression-end-of-line).
     An engine that does not meet that requirement
     has fewer line terminators.
     Here are two such sets:
     U+000A LINE FEED (LF) alone;
     and the sequence U+000D U+000A (CRLF) with each of the two alone.
     See @(see unicode-coverage), under the programming languages,
     for an implementation that has them.")
   (xdoc::p
    "Each boundary is a regular expression
     that is made as those of @(see regular-expression-boundaries),
     and each has a theorem of the positions at which it matches:
     see @(see regular-expression-line-variant-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An implementation that is known to have these line boundaries
; is the Rust crate regex: with its flag m, a line ends with U+000A alone;
; with its flags m and R, with U+000D U+000A, U+000D or U+000A.
; The file README.md describes the comparison (section "Validation").

(define regular-expression-start-of-lf-line ()
  :returns (regex regular-expression-p)
  :short "The regular expression that matches the empty stretch
          at the start of a line,
          when only U+000A LINE FEED (LF) ends a line."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, at the start of the text and after U+000A."))
  (regular-expression-alt
   (regular-expression-start-of-text)
   (regular-expression-preceded-by (character-class-of-code-point #x000A))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-end-of-lf-line ()
  :returns (regex regular-expression-p)
  :short "The regular expression that matches the empty stretch
          at the end of a line,
          when only U+000A LINE FEED (LF) ends a line."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, at the end of the text and before U+000A."))
  (regular-expression-alt
   (regular-expression-end-of-text)
   (regular-expression-followed-by (character-class-of-code-point #x000A))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-start-of-crlf-line ()
  :returns (regex regular-expression-p)
  :short "The regular expression that matches the empty stretch
          at the start of a line, when a line ends with
          U+000D CARRIAGE RETURN (CR) followed by U+000A LINE FEED (LF),
          or with one of the two alone."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, at the start of the text, after U+000A,
     and after U+000D if U+000A does not follow it."))
  (regular-expression-alt*
   (regular-expression-start-of-text)
   (regular-expression-preceded-by (character-class-of-code-point #x000A))
   (regular-expression-concat
    (regular-expression-preceded-by
     (character-class-of-code-point #x000D))
    (regular-expression-not-followed-by
     (character-class-of-code-point #x000A)))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-end-of-crlf-line ()
  :returns (regex regular-expression-p)
  :short "The regular expression that matches the empty stretch
          at the end of a line, when a line ends with
          U+000D CARRIAGE RETURN (CR) followed by U+000A LINE FEED (LF),
          or with one of the two alone."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, at the end of the text, before U+000D,
     and before U+000A if U+000D does not precede it."))
  (regular-expression-alt*
   (regular-expression-end-of-text)
   (regular-expression-followed-by (character-class-of-code-point #x000D))
   (regular-expression-concat
    (regular-expression-followed-by
     (character-class-of-code-point #x000A))
    (regular-expression-not-preceded-by
     (character-class-of-code-point #x000D)))))

;;;;;;;;;;;;;;;;;;;;

(defrulel code-point-fix-upper-bound
  (<= (code-point-fix x) #x10FFFF)
  :rule-classes :linear
  :use (:instance lemma (x (code-point-fix x)))
  :prep-lemmas
  ((defrule lemma
     (implies (code-point-p x)
              (<= x #x10FFFF))
     :rule-classes nil
     :enable code-point-p)))

(defrulel member-equal-of-singleton
  (iff (member-equal x (list y))
       (equal x y))
  :enable member-equal)

(defsection regular-expression-line-variant-theorems
  :short "The positions at which the line boundaries
          with fewer line terminators match."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each matches only empty stretches, inside the text.
     When only U+000A ends a line,
     the start of a line is the position 0 and each position after U+000A,
     and the end of a line is the length of the text
     and each position before U+000A.
     When U+000D U+000A, U+000D and U+000A end a line,
     the same holds with the two code points,
     but for the position between U+000D and U+000A,
     which is neither a start nor an end."))

  (defrule regular-expression-match-p-of-regular-expression-start-of-lf-line
    (equal (regular-expression-match-p (regular-expression-start-of-lf-line)
                                       cps start end ver)
           (b* ((start (nfix start))
                (before (code-point-fix (nth (- start 1) cps))))
             (and (equal start (nfix end))
                  (<= start (len cps))
                  (or (equal start 0)
                      (equal before #x000A)))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-start-of-lf-line
             regular-expression-not-preceded-by
             regular-expression-not-followed-by
             character-class-contains-p
             character-class-ranges
             code-point-in-ranges-p
             code-point-in-range-p
             nfix)
    :disable (member-equal-of-regular-expression-match-ends
              (:e regular-expression-start-of-lf-line))
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-end-of-lf-line
    (equal (regular-expression-match-p (regular-expression-end-of-lf-line)
                                       cps start end ver)
           (b* ((start (nfix start))
                (at (code-point-fix (nth start cps))))
             (and (equal start (nfix end))
                  (<= start (len cps))
                  (or (equal start (len cps))
                      (equal at #x000A)))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-end-of-lf-line
             regular-expression-not-preceded-by
             regular-expression-not-followed-by
             character-class-contains-p
             character-class-ranges
             code-point-in-ranges-p
             code-point-in-range-p
             nfix)
    :disable (member-equal-of-regular-expression-match-ends
              (:e regular-expression-end-of-lf-line))
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-start-of-crlf-line
    (equal (regular-expression-match-p (regular-expression-start-of-crlf-line)
                                       cps start end ver)
           (b* ((start (nfix start))
                (before (code-point-fix (nth (- start 1) cps)))
                (at (code-point-fix (nth start cps))))
             (and (equal start (nfix end))
                  (<= start (len cps))
                  (or (equal start 0)
                      (equal before #x000A)
                      (and (equal before #x000D)
                           (not (and (< start (len cps))
                                     (equal at #x000A))))))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-start-of-crlf-line
             regular-expression-not-preceded-by
             regular-expression-not-followed-by
             character-class-contains-p
             character-class-ranges
             code-point-in-ranges-p
             code-point-in-range-p
             nfix)
    :disable (member-equal-of-regular-expression-match-ends
              (:e regular-expression-start-of-crlf-line))
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-end-of-crlf-line
    (equal (regular-expression-match-p (regular-expression-end-of-crlf-line)
                                       cps start end ver)
           (b* ((start (nfix start))
                (before (code-point-fix (nth (- start 1) cps)))
                (at (code-point-fix (nth start cps))))
             (and (equal start (nfix end))
                  (<= start (len cps))
                  (or (equal start (len cps))
                      (equal at #x000D)
                      (and (equal at #x000A)
                           (not (and (< 0 start)
                                     (equal before #x000D))))))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-end-of-crlf-line
             regular-expression-not-preceded-by
             regular-expression-not-followed-by
             character-class-contains-p
             character-class-ranges
             code-point-in-ranges-p
             code-point-in-range-p
             nfix)
    :disable (member-equal-of-regular-expression-match-ends
              (:e regular-expression-end-of-crlf-line))
    :cases ((<= (nfix start) (len cps)))))
