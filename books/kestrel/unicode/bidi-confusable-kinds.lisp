; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-skeleton")
(include-book "confusable-kinds")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-confusable-kinds
  :parents (confusable-detection)
  :short "The three classes of confusable strings,
          for every string and each direction of the paragraph."
  :long
  (xdoc::topstring
   (xdoc::p
    "Unicode Security Mechanisms [UTS #39, Section 4]
     defines single-script, mixed-script and whole-script confusables
     with the relation of confusable strings, without qualification
     (see @(see confusable-kinds)).
     That relation is defined for every string:
     two strings are confusable
     when they are confusable for a paragraph from left to right
     (see @(see bidirectional-skeleton)).
     The functions of @(see confusable-kinds)
     are defined with @(tsee confusable-p),
     whose guard requires lists
     with no character that can make text be displayed from right to left
     (see @(tsee right-to-left-free-p)).")
   (xdoc::p
    "The functions here are defined with @(tsee bidi-confusable-p):
     they have no such guard, and they take a direction of the paragraph.
     For the direction from left to right,
     they are the three classes of the specification, for every string.
     For lists with no character
     that can make text be displayed from right to left,
     and a direction that is not from right to left,
     they are the functions of @(see confusable-kinds):
     the theorems that say so are with the functions.
     For each direction,
     the three classes relate to each other
     as the classes of the specification do:
     two strings that are confusable for a direction
     are single-script confusables or mixed-script confusables
     for that direction, and not both;
     and whole-script confusables for a direction
     are mixed-script confusables for that direction."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-single-script-confusable-p ((cps1 code-point-listp)
                                         (cps2 code-point-listp)
                                         (direction paragraph-direction-p)
                                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two lists of code points are single-script confusables
          for a direction of the paragraph, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that they are confusable for the direction
     (see @(tsee bidi-confusable-p))
     and that their resolved script sets have an element in common
     [UTS #39, Section 4].
     For the direction from left to right,
     these are the single-script confusables of the specification."))
  (and (bidi-confusable-p cps1 cps2 direction ver)
       (script-sets-intersect-p (resolved-script-set cps1 ver)
                                (resolved-script-set cps2 ver)))
  :hooks (:fix)

  ///

  (defrule bidi-single-script-confusable-p-when-right-to-left-free-p
    (implies (and (right-to-left-free-p cps1 ver)
                  (right-to-left-free-p cps2 ver)
                  (not (equal (paragraph-direction-kind direction)
                              :right-to-left)))
             (equal (bidi-single-script-confusable-p cps1 cps2 direction ver)
                    (single-script-confusable-p cps1 cps2 ver)))
    :enable single-script-confusable-p))

;;;;;;;;;;;;;;;;;;;;

(define bidi-mixed-script-confusable-p ((cps1 code-point-listp)
                                        (cps2 code-point-listp)
                                        (direction paragraph-direction-p)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two lists of code points are mixed-script confusables
          for a direction of the paragraph, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that they are confusable for the direction
     (see @(tsee bidi-confusable-p))
     and that their resolved script sets have no element in common
     [UTS #39, Section 4].
     For the direction from left to right,
     these are the mixed-script confusables of the specification."))
  (and (bidi-confusable-p cps1 cps2 direction ver)
       (not (script-sets-intersect-p (resolved-script-set cps1 ver)
                                     (resolved-script-set cps2 ver))))
  :hooks (:fix)

  ///

  (defrule bidi-mixed-script-confusable-p-when-right-to-left-free-p
    (implies (and (right-to-left-free-p cps1 ver)
                  (right-to-left-free-p cps2 ver)
                  (not (equal (paragraph-direction-kind direction)
                              :right-to-left)))
             (equal (bidi-mixed-script-confusable-p cps1 cps2 direction ver)
                    (mixed-script-confusable-p cps1 cps2 ver)))
    :enable mixed-script-confusable-p))

;;;;;;;;;;;;;;;;;;;;

(define bidi-whole-script-confusable-p ((cps1 code-point-listp)
                                        (cps2 code-point-listp)
                                        (direction paragraph-direction-p)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two lists of code points are whole-script confusables
          for a direction of the paragraph, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that they are mixed-script confusables
     for the direction
     and that each of them is single-script
     [UTS #39, Section 4].
     For the direction from left to right,
     these are the whole-script confusables of the specification."))
  (and (bidi-mixed-script-confusable-p cps1 cps2 direction ver)
       (single-script-p cps1 ver)
       (single-script-p cps2 ver))
  :hooks (:fix)

  ///

  (defrule bidi-whole-script-confusable-p-when-right-to-left-free-p
    (implies (and (right-to-left-free-p cps1 ver)
                  (right-to-left-free-p cps2 ver)
                  (not (equal (paragraph-direction-kind direction)
                              :right-to-left)))
             (equal (bidi-whole-script-confusable-p cps1 cps2 direction ver)
                    (whole-script-confusable-p cps1 cps2 ver)))
    :enable whole-script-confusable-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-confusable-kinds-theorems
  :short "How the three classes of confusable strings
          relate to each other, for each direction of the paragraph."

  (defruled bidi-confusable-p-in-terms-of-kinds
    (equal (bidi-confusable-p cps1 cps2 direction ver)
           (or (bidi-single-script-confusable-p cps1 cps2 direction ver)
               (bidi-mixed-script-confusable-p cps1 cps2 direction ver)))
    :enable (bidi-single-script-confusable-p
             bidi-mixed-script-confusable-p))

  (defrule
    not-bidi-mixed-script-confusable-p-when-bidi-single-script-confusable-p
    (implies (bidi-single-script-confusable-p cps1 cps2 direction ver)
             (not (bidi-mixed-script-confusable-p cps1 cps2 direction ver)))
    :enable (bidi-single-script-confusable-p
             bidi-mixed-script-confusable-p))

  (defrule bidi-mixed-script-confusable-p-when-bidi-whole-script-confusable-p
    (implies (bidi-whole-script-confusable-p cps1 cps2 direction ver)
             (bidi-mixed-script-confusable-p cps1 cps2 direction ver))
    :enable bidi-whole-script-confusable-p))
