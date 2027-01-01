; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-explicit-levels")

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-closed-classes
  :parents (isolate-insertion-theorem)
  :short "Paragraphs whose embeddings, overrides and isolates
          end in the paragraph, and whose white space at the end
          is outside them."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the definitions of two conditions on an atom
     of a line of source code,
     for the theorems about the equivalent isolate insertion
     (see @(tsee isolate-insertion-conditions-p)).
     Both are about the atom displayed alone, as a paragraph,
     and about what rules X1 to X8
     of the Unicode Bidirectional Algorithm do with it
     (see @(tsee bidi-explicit-levels)).
     The paragraph is given as the list
     of the bidirectional classes of its characters.")
   (xdoc::p
    "The first condition is that the paragraph is closed
     (see @(tsee bidi-closed-classes-p)).
     The rules find no character
     of the class @('B') (Paragraph Separator);
     they find each character that starts
     an embedding, an override or an isolate
     at the embedding level 119 or lower;
     each @('PDI') closes an isolate that started in the paragraph;
     and no isolate is open at the end of the paragraph.
     The highest explicit level is 125 [UAX #9, BD2],
     and a character that starts an embedding, an override
     or an isolate raises the level by one or two.
     So the levels of a closed paragraph go up to 121 at most,
     and the same text can be four levels higher,
     inside the isolates of the equivalent isolate insertion,
     without an overflow [UAX #9, rules X2 to X5c].")
   (xdoc::p
    "The second condition is on the white space
     and the isolate formatting characters at the end of the paragraph,
     where only such characters
     and characters that rule X9 removes follow them:
     their explicit level is the paragraph embedding level
     (see @(tsee bidi-white-end-at-level-p)).
     Rule L1 gives that level to those characters
     when the paragraph is displayed alone [UAX #9, rule L1]."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-class-initiator-p ((class bidi-class-p))
  :returns (yes/no booleanp)
  :short "Check if a bidirectional class is that of a character
          that starts an embedding, an override or an isolate."
  :long
  (xdoc::topstring
   (xdoc::p
    "The classes are @('LRE'), @('RLE'), @('LRO'), @('RLO'),
     @('LRI'), @('RLI') and @('FSI')
     [UAX #9, Sections 2.1, 2.2 and 2.4]."))
  (bidi-class-case class
                   :left-to-right-embedding t
                   :right-to-left-embedding t
                   :left-to-right-override t
                   :right-to-left-override t
                   :left-to-right-isolate t
                   :right-to-left-isolate t
                   :first-strong-isolate t
                   :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-explicit-closed-p ((classes bidi-class-listp)
                                (st explicit-state-p))
  :returns (yes/no booleanp)
  :short "Check that rules X2 to X8, from a state,
          find a list of classes closed."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules are applied to the classes of the list in turn,
     from the state (see @(tsee bidi-explicit-step)).
     The result is true if:")
   (xdoc::ul
    (xdoc::li
     "No class is @('B') (Paragraph Separator).")
    (xdoc::li
     "When a class is that of a character that starts
      an embedding, an override or an isolate
      (see @(tsee bidi-class-initiator-p)),
      the embedding level of the state is 119 or lower.")
    (xdoc::li
     "When a class is @('PDI'), the state has a valid isolate initiator
      for it [UAX #9, rule X6a]:
      the @('PDI') closes an isolate.")
    (xdoc::li
     "After the last class, the state has no valid isolate initiator:
      no isolate is open."))
   (xdoc::p
    "With the second condition no step overflows,
     so that the isolates that the rules count as valid
     are the isolates of the text [UAX #9, BD8 and BD9]."))
  (b* (((when (endp classes))
        (equal (explicit-state->valid-isolates st) 0))
       (class (car classes))
       ((mv & & new-st) (bidi-explicit-step class (cdr classes) st 0)))
    (and (not (equal (bidi-class-kind class) :paragraph-separator))
         (or (not (bidi-class-initiator-p class))
             (<= (directional-status->level (explicit-state->top st)) 119))
         (or (not (equal (bidi-class-kind class) :pop-directional-isolate))
             (< 0 (explicit-state->valid-isolates st)))
         (bidi-explicit-closed-p (cdr classes) new-st)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-explicit-closed-p
    :hints (("Goal"
             :induct (bidi-explicit-closed-p classes st)
             :expand ((:free (st)
                       (bidi-explicit-closed-p (bidi-class-list-fix classes)
                                               st))
                      (bidi-explicit-closed-p classes
                                              (explicit-state-fix st)))
             :in-theory (enable bidi-explicit-closed-p)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-closed-classes-p ((classes bidi-class-listp)
                               (paragraph-level natp))
  :returns (yes/no booleanp)
  :short "Check that the embeddings, the overrides and the isolates
          of a paragraph end in the paragraph."
  :long
  (xdoc::topstring
   (xdoc::p
    "The paragraph is the list of the classes of its characters,
     with its paragraph embedding level.
     The check is that of @(tsee bidi-explicit-closed-p),
     from the state in which rules X2 to X8 start
     [UAX #9, rule X1].")
   (xdoc::p
    "An embedding or an override that no @('PDF') ends
     is allowed: it ends with the paragraph.
     An isolate must have its @('PDI') in the paragraph."))
  (bidi-explicit-closed-p
   classes
   (make-explicit-state
    :top (make-directional-status :level paragraph-level
                                  :override (directional-override-neutral)
                                  :isolate nil)
    :below nil
    :overflow-isolates 0
    :overflow-embeddings 0
    :valid-isolates 0))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-classes-white-to-end-p ((classes bidi-class-listp))
  :returns (yes/no booleanp)
  :short "Check that a list of classes has only white space,
          isolate formatting characters
          and characters that rule X9 removes."
  :long
  (xdoc::topstring
   (xdoc::p
    "White space is the bidirectional class @('WS').
     Rule X9 of the Unicode Bidirectional Algorithm removes
     the characters that start or end an embedding or an override
     and those of the class @('BN') (Boundary Neutral)
     (see @(tsee bidi-class-removed-p))."))
  (or (endp classes)
      (and (or (equal (bidi-class-kind (car classes)) :white-space)
               (bidi-class-isolate-formatting-p (car classes))
               (bidi-class-removed-p (car classes)))
           (bidi-classes-white-to-end-p (cdr classes))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-classes-white-to-end-p
    :hints (("Goal"
             :induct (bidi-classes-white-to-end-p classes)
             :expand ((bidi-classes-white-to-end-p
                       (bidi-class-list-fix classes)))
             :in-theory (enable bidi-classes-white-to-end-p)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-white-end-at-level-exec ((classes bidi-class-listp)
                                      (levels nat-listp)
                                      (level natp)
                                      (wrong booleanp))
  :returns (yes/no booleanp)
  :short "The check of @(tsee bidi-white-end-at-level-p),
          in one pass over the list."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee bidi-white-end-at-level-p),
     which asks at each character whether the character is at the end
     (see @(tsee bidi-classes-white-to-end-p)),
     in a time that grows with the square
     of the length of the white space.")
   (xdoc::p
    "This function goes through the list once.
     Its last argument says whether a character with another level
     is in the white space, the isolate formatting characters
     and the characters that rule X9 removes
     just before the list.
     If these characters go on to the end of the list,
     that character is at the end, and the check fails.
     With @('nil') as the last argument,
     the result is that of @(tsee bidi-white-end-at-level-p):
     this is the theorem
     @('bidi-white-end-at-level-exec-is-bidi-white-end-at-level-p')."))
  (b* (((when (endp classes)) (not wrong))
       ((unless (or (equal (bidi-class-kind (car classes)) :white-space)
                    (bidi-class-isolate-formatting-p (car classes))
                    (bidi-class-removed-p (car classes))))
        (bidi-white-end-at-level-exec (cdr classes) (cdr levels) level nil)))
    (bidi-white-end-at-level-exec
     (cdr classes)
     (cdr levels)
     level
     (or (and wrong t)
         (not (or (bidi-class-removed-p (car classes))
                  (equal (nfix (car levels)) (lnfix level)))))))
  :hooks nil) ; done below

;;;;;;;;;;;;;;;;;;;;

(define bidi-white-end-at-level-p ((classes bidi-class-listp)
                                   (levels nat-listp)
                                   (level natp))
  :returns (yes/no booleanp)
  :short "Check that the white space
          and the isolate formatting characters
          at the end of a list of classes have a level."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the list of the levels of the characters,
     one for each class.
     A character is at the end if every class from its own on
     is white space, an isolate formatting character,
     or a character that rule X9 removes
     (see @(tsee bidi-classes-white-to-end-p)).
     The check is on the characters at the end
     that rule X9 does not remove:
     the level of each must be the third argument.")
   (xdoc::p
    "With the explicit levels of a paragraph
     and its paragraph embedding level,
     the check says that those characters
     are in no embedding, override or isolate of the paragraph."))
  (mbe :logic
       (or (endp classes)
           (and (or (bidi-class-removed-p (car classes))
                    (not (bidi-classes-white-to-end-p classes))
                    (equal (nfix (car levels)) (lnfix level)))
                (bidi-white-end-at-level-p (cdr classes) (cdr levels) level)))
       :exec (bidi-white-end-at-level-exec classes levels level nil))
  :verify-guards nil ; done below
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-white-end-at-level-p
    :hints (("Goal"
             :induct (bidi-white-end-at-level-p classes levels level)
             :expand ((:free (levels level)
                       (bidi-white-end-at-level-p
                        (bidi-class-list-fix classes)
                        levels
                        level))
                      (:free (classes level)
                       (bidi-white-end-at-level-p
                        classes
                        (nat-list-fix levels)
                        level))
                      (bidi-white-end-at-level-p classes
                                                 levels
                                                 (nfix level)))
             :in-theory (enable bidi-white-end-at-level-p
                                nat-list-fix
                                default-car
                                default-cdr))))

  (defruled bidi-white-end-at-level-exec-in-terms-of-bidi-white-end-at-level-p
    (equal (bidi-white-end-at-level-exec classes levels level wrong)
           (and (bidi-white-end-at-level-p classes levels level)
                (or (not wrong)
                    (not (bidi-classes-white-to-end-p classes)))))
    :induct (bidi-white-end-at-level-exec classes levels level wrong)
    :enable (bidi-white-end-at-level-exec
             bidi-classes-white-to-end-p)
    :expand (bidi-white-end-at-level-p classes levels level))

  (defruled bidi-white-end-at-level-exec-is-bidi-white-end-at-level-p
    (equal (bidi-white-end-at-level-exec classes levels level nil)
           (bidi-white-end-at-level-p classes levels level))
    :enable bidi-white-end-at-level-exec-in-terms-of-bidi-white-end-at-level-p)

  (verify-guards bidi-white-end-at-level-p
    :hints
    (("Goal"
      :in-theory
      (enable bidi-white-end-at-level-exec-is-bidi-white-end-at-level-p)
      :expand (bidi-white-end-at-level-p classes levels level))))

  (fty::deffixequiv bidi-white-end-at-level-exec
    :hints
    (("Goal"
      :in-theory
      (enable
       bidi-white-end-at-level-exec-in-terms-of-bidi-white-end-at-level-p)))))
