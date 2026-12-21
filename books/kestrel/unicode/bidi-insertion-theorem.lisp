; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-insertion")
(include-book "bidi-display")

(local (include-book "bidi-insertion-paragraph"))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-mark-insertion
  :parents (bidirectional-algorithm)
  :short "A nonspacing mark inserted after a character of a paragraph
          gets the level of that character,
          and the other characters keep their levels."
  :long
  (xdoc::topstring
   (xdoc::p
    "A nonspacing mark, of class @('NSM') (@('Nonspacing_Mark')),
     takes the class of the character before it [UAX #9, rule W1].
     The theorems below say that,
     when characters can be inserted after a character
     (see @(tsee bidi-char-mark-base-p))
     and the inserted character is one that can be inserted
     (see @(tsee bidi-char-insertable-p)),
     the inserted character gets the level of the character before it,
     and the other characters keep their levels.
     The paragraph embedding level does not change (rules P2 and P3),
     and the levels of the paragraph are the levels without the insertion
     with the level of the character before the inserted one repeated
     (see @(tsee dup-nth)).
     This holds of the levels that rules X1 to I2 give
     (see @(tsee bidi-paragraph-levels))
     and of the levels with those of the characters that rule X9 removes
     (see @(tsee bidi-paragraph-all-levels)).")
   (xdoc::p
    "The proof follows the rules of the algorithm,
     in the books @('bidi-insertion-sequence')
     (rules W1 to I2 on an isolating run sequence),
     @('bidi-insertion-runs') (the isolating run sequences of a paragraph)
     and @('bidi-insertion-paragraph') (the other rules)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled bidi-paragraph-embedding-level-of-mark-insertion
  (implies (and (natp n)
                (< n (len chars))
                (bidi-char-mark-base-p (nth n chars))
                (bidi-char-insertable-p char (nth n chars)))
           (equal (bidi-paragraph-embedding-level
                   (insert-after-nth n char chars)
                   direction)
                  (bidi-paragraph-embedding-level chars direction)))
  :use bidi-paragraph-embedding-level-of-insert-after-nth)

(defruled bidi-paragraph-levels-of-mark-insertion
  (implies (and (natp n)
                (< n (len chars))
                (bidi-char-mark-base-p (nth n chars))
                (bidi-char-insertable-p char (nth n chars)))
           (equal (bidi-paragraph-levels (insert-after-nth n char chars)
                                         paragraph-level)
                  (dup-nth n (bidi-paragraph-levels chars paragraph-level))))
  :use bidi-paragraph-levels-of-insert-after-nth)

(defruled bidi-paragraph-all-levels-of-mark-insertion
  (implies (and (natp n)
                (< n (len chars))
                (natp paragraph-level)
                (bidi-char-mark-base-p (nth n chars))
                (bidi-char-insertable-p char (nth n chars)))
           (equal (bidi-paragraph-all-levels (insert-after-nth n char chars)
                                             paragraph-level)
                  (dup-nth n (bidi-paragraph-all-levels chars
                                                        paragraph-level))))
  :use bidi-paragraph-all-levels-of-insert-after-nth)
