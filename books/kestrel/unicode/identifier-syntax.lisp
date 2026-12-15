; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "ranges")

(include-book "std/util/define-sk" :dir :system)
(include-book "kestrel/fty/deffixequiv-sk" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ identifier-syntax
  :parents (unicode)
  :short "The identifier syntax of [UAX #31], for any lexical classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, UAX31-D1] defines the syntax of identifiers
     with three classes of code points,
     @('Start'), @('Continue') and @('Medial'):")
   (xdoc::codeblock
    "<Identifier> := <Start> <Continue>* (<Medial> <Continue>+)*")
   (xdoc::p
    "An identifier starts with a code point of @('Start').
     Code points of @('Continue') follow, in any number.
     A code point of @('Medial'),
     such as a hyphen in a syntax that allows it,
     can stand between code points of the identifier
     and not at its end, and two of them cannot be next to each other:
     each one is followed by at least one code point of @('Continue').")
   (xdoc::p
    "The same syntax, with other classes,
     defines the hashtag identifiers [UAX #31, UAX31-D2]
     and the operators [UAX #31, UAX31-R3c].
     A language chooses the classes.
     The default is the properties @('XID_Start') and @('XID_Continue'),
     with no code point in @('Medial') [UAX #31, UAX31-R1-1].
     A language that adds code points to the classes or removes some
     is said to use a profile [UAX #31, UAX31-R1-2].")
   (xdoc::p
    "Here the classes are three lists of ranges of code points
     (see @(see ranges)), in a value of the type
     @(tsee identifier-classes),
     and @(tsee identifier-syntax-p) is the syntax
     for any such value.
     The classes that [UAX #31] gives, and its profiles,
     are in @(see identifier-profiles).
     [UAX #31] also has profiles that add sequences of code points
     to the classes, such as the profile for emoji;
     the classes here are of code points only.")
   (xdoc::p
    "The theorem @('identifier-continuation-p-is-the-grammar')
     says that the function that checks
     the part of the syntax that comes after @('Start')
     accepts the lists that the grammar describes and no others.
     The syntax is monotonic:
     a list that is an identifier for some classes
     is one for classes that include them
     (see the theorem
     @('identifier-syntax-p-when-identifier-classes-within-p')).
     The stability of identifiers from a version of Unicode to a later one
     [UAX #31, UAX31-R1b] comes from this theorem."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod identifier-classes
  :short "Fixtype of the lexical classes of an identifier syntax
          [UAX #31, UAX31-D1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The classes are @('Start'), @('Continue') and @('Medial').
     Each is a set of code points, as a list of ranges.
     [UAX #31, UAX31-R1-2] says that the code points of @('Medial')
     must not be in @('Start') or in @('Continue').
     This type does not require it,
     and the syntax is defined for any three classes
     (see @(tsee identifier-continuation-p)).
     In the classes of [UAX #31],
     @('Continue') includes @('Start');
     this type does not require that either."))
  ((start range-list)
   (continue range-list)
   (medial range-list))
  :pred identifier-classes-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define identifier-continuation-p ((cps code-point-listp)
                                   (continue range-listp)
                                   (medial range-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is the part of an identifier
          that comes after its first code point."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the part")
   (xdoc::codeblock
    "<Continue>* (<Medial> <Continue>+)*")
   (xdoc::p
    "of the syntax of [UAX #31, UAX31-D1].
     We check the code points from the left.
     A code point of @('Continue') is accepted.
     Any other code point has to be in @('Medial'),
     and the code point after it has to be in @('Continue').
     The empty list is accepted.")
   (xdoc::p
    "A code point that is in both classes is taken as one of @('Continue'),
     which asks nothing of the code point after it;
     taken as one of @('Medial'), it would ask more.
     So this check accepts what the grammar describes
     also when the two classes overlap:
     see the theorem @('identifier-continuation-p-is-the-grammar')."))
  (b* (((when (endp cps)) t)
       ((when (code-point-in-ranges-p (car cps) continue))
        (identifier-continuation-p (cdr cps) continue medial)))
    (and (code-point-in-ranges-p (car cps) medial)
         (consp (cdr cps))
         (code-point-in-ranges-p (cadr cps) continue)
         (identifier-continuation-p (cdr cps) continue medial)))
  :hooks (:fix)

  ///

  (defrule identifier-continuation-p-of-nil
    (identifier-continuation-p nil continue medial))

  (defrule identifier-continuation-p-when-code-points-in-ranges-p
    (implies (code-points-in-ranges-p cps continue)
             (identifier-continuation-p cps continue medial))
    :induct t)

  (defrule identifier-continuation-p-of-cdr
    (implies (identifier-continuation-p cps continue medial)
             (identifier-continuation-p (cdr cps) continue medial)))

  (defruled identifier-continuation-p-when-no-medial
    (equal (identifier-continuation-p cps continue nil)
           (code-points-in-ranges-p cps continue))
    :induct t)

  (defrule identifier-continuation-p-of-append-of-cons
    (implies (and (identifier-continuation-p cps continue medial)
                  (code-point-in-ranges-p m medial)
                  (consp cs)
                  (code-points-in-ranges-p cs continue))
             (identifier-continuation-p (append cps (cons m cs))
                                        continue
                                        medial))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define identifier-syntax-p ((cps code-point-listp)
                             (classes identifier-classes-p))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an identifier
          [UAX #31, UAX31-D1], for some lexical classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first code point is in @('Start'),
     and the others are the part of the syntax that
     @(tsee identifier-continuation-p) checks.
     An identifier is not empty."))
  (b* (((identifier-classes classes) classes))
    (and (consp cps)
         (code-point-in-ranges-p (car cps) classes.start)
         (identifier-continuation-p (cdr cps)
                                    classes.continue
                                    classes.medial)))
  :hooks (:fix)

  ///

  (defrule not-identifier-syntax-p-of-nil
    (not (identifier-syntax-p nil classes)))

  (defrule identifier-syntax-p-of-cons
    (equal (identifier-syntax-p (cons cp cps) classes)
           (and (code-point-in-ranges-p cp (identifier-classes->start classes))
                (identifier-continuation-p
                 cps
                 (identifier-classes->continue classes)
                 (identifier-classes->medial classes)))))

  (defruled identifier-syntax-p-when-no-medial
    (implies (not (identifier-classes->medial classes))
             (equal (identifier-syntax-p cps classes)
                    (and (consp cps)
                         (code-point-in-ranges-p
                          (car cps)
                          (identifier-classes->start classes))
                         (code-points-in-ranges-p
                          (cdr cps)
                          (identifier-classes->continue classes)))))
    :enable identifier-continuation-p-when-no-medial))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-syntax-is-the-grammar
  :short "The check of the part of an identifier after its first code point
          accepts what the grammar describes, and nothing else."
  :long
  (xdoc::topstring
   (xdoc::p
    "The grammar of that part is")
   (xdoc::codeblock
    "<Continue>* (<Medial> <Continue>+)*")
   (xdoc::p
    "So a list is described by the grammar in one of two cases.
     Either all its code points are in @('Continue').
     Or it ends with a group:
     it is a list that the grammar describes,
     then a code point of @('Medial'),
     then one or more code points of @('Continue').
     @(tsee identifier-continuation-ends-with-group-p)
     is the second case, with a quantifier
     for the three parts of the list.
     The theorem says that @(tsee identifier-continuation-p)
     holds in these two cases and in no other.
     It holds for any two classes, also when they overlap."))

  (std::define-sk identifier-continuation-ends-with-group-p
    ((cps code-point-listp)
     (continue range-listp)
     (medial range-listp))
    :returns (yes/no booleanp)
    :parents (identifier-syntax-is-the-grammar)
    :short "Check if a list of code points
            consists of a part of an identifier after its first code point,
            then a code point of @('Medial'),
            then one or more code points of @('Continue')."
    :long
    (xdoc::topstring
     (xdoc::p
      "This predicate is not executable, because of the quantifier."))
    (exists (before m after)
            (and (code-point-listp before)
                 (code-point-p m)
                 (code-point-listp after)
                 (equal (code-point-list-fix cps)
                        (append before (cons m after)))
                 (identifier-continuation-p before continue medial)
                 (code-point-in-ranges-p m medial)
                 (consp after)
                 (code-points-in-ranges-p after continue)))

    ///

    (fty::deffixequiv-sk identifier-continuation-ends-with-group-p
      :args ((cps code-point-listp)
             (continue range-listp)
             (medial range-listp))))

  ;; The witness for the last group of a list that is accepted
  ;; and that has a code point outside Continue:
  ;; the list is split at the last such code point.

  (local
   (define split ((cps code-point-listp) (continue range-listp))
     :returns (mv (before code-point-listp)
                  (m code-point-p)
                  (after code-point-listp))
     (b* (((when (endp cps)) (mv nil 0 nil))
          ((when (code-points-in-ranges-p (cdr cps) continue))
           (mv nil
               (code-point-fix (car cps))
               (code-point-list-fix (cdr cps))))
          ((mv before m after) (split (cdr cps) continue)))
       (mv (cons (code-point-fix (car cps)) before) m after))
     :hooks nil

     ///

     (defrule append-of-split
       (implies (consp cps)
                (b* (((mv before m after) (split cps continue)))
                  (equal (append before (cons m after))
                         (code-point-list-fix cps))))
       :induct t)

     (defrule code-points-in-ranges-p-of-split-after
       (b* (((mv & & after) (split cps continue)))
         (code-points-in-ranges-p after continue))
       :induct t)

     (defrule split-when-identifier-continuation-p
       (implies (and (identifier-continuation-p cps continue medial)
                     (not (code-points-in-ranges-p cps continue)))
                (b* (((mv before m after) (split cps continue)))
                  (and (identifier-continuation-p before continue medial)
                       (implies (not (code-point-in-ranges-p (car cps)
                                                             continue))
                                (and (consp (cdr cps))
                                     (code-point-in-ranges-p (cadr cps)
                                                             continue)))
                       (implies (consp before)
                                (equal (car before)
                                       (code-point-fix (car cps))))
                       (code-point-in-ranges-p m medial)
                       (consp after))))
       :induct (split cps continue)
       :enable identifier-continuation-p)))

  (defrulel ends-with-group-when-identifier-continuation-p
    (implies (and (identifier-continuation-p cps continue medial)
                  (not (code-points-in-ranges-p cps continue)))
             (identifier-continuation-ends-with-group-p cps continue medial))
    :cases ((consp cps))
    :disable (identifier-continuation-ends-with-group-p-suff
              split-when-identifier-continuation-p
              append-of-split)
    :use ((:instance identifier-continuation-ends-with-group-p-suff
                     (before (mv-nth 0 (split cps continue)))
                     (m (mv-nth 1 (split cps continue)))
                     (after (mv-nth 2 (split cps continue))))
          split-when-identifier-continuation-p
          append-of-split))

  (defrulel identifier-continuation-p-when-ends-with-group
    (implies (identifier-continuation-ends-with-group-p cps continue medial)
             (identifier-continuation-p cps continue medial))
    :enable identifier-continuation-ends-with-group-p
    :disable (identifier-continuation-p-of-append-of-cons
              identifier-continuation-p-of-code-point-list-fix-cps)
    :use ((:instance
           identifier-continuation-p-of-append-of-cons
           (cps (mv-nth 0 (identifier-continuation-ends-with-group-p-witness
                           cps continue medial)))
           (m (mv-nth 1 (identifier-continuation-ends-with-group-p-witness
                         cps continue medial)))
           (cs (mv-nth 2 (identifier-continuation-ends-with-group-p-witness
                          cps continue medial))))
          identifier-continuation-p-of-code-point-list-fix-cps))

  (defruled identifier-continuation-p-is-the-grammar
    (equal (identifier-continuation-p cps continue medial)
           (or (code-points-in-ranges-p cps continue)
               (identifier-continuation-ends-with-group-p cps
                                                          continue
                                                          medial)))
    :cases ((identifier-continuation-p cps continue medial))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define identifier-classes-within-p ((sub identifier-classes-p)
                                     (sup identifier-classes-p))
  :returns (yes/no booleanp)
  :short "Check if each of three lexical classes
          is within the class of the same name of three others."
  :long
  (xdoc::topstring
   (xdoc::p
    "This relation is this library's own.
     It is checked on the ranges
     (see @(tsee ranges-within-ranges-p)):
     each range of a class of the first argument
     has to be within one range of the class of the second.
     So the check can fail for classes that are included
     and whose ranges are cut differently.
     It is enough for the theorem
     @('identifier-syntax-p-when-identifier-classes-within-p')."))
  (b* (((identifier-classes sub) sub)
       ((identifier-classes sup) sup))
    (and (ranges-within-ranges-p sub.start sup.start)
         (ranges-within-ranges-p sub.continue sup.continue)
         (ranges-within-ranges-p sub.medial sup.medial)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection identifier-syntax-monotonicity
  :short "An identifier for some lexical classes
          is an identifier for classes that include them."
  :long
  (xdoc::topstring
   (xdoc::p
    "This holds for the three classes at once:
     adding code points to @('Start'), to @('Continue') or to @('Medial')
     takes no identifier away.
     It is how the identifiers of a version of Unicode
     are shown to be identifiers of a later version
     [UAX #31, UAX31-R1b]:
     the classes of the later version include those of the earlier one.
     The theorems are disabled by default:
     they have classes in their hypotheses
     that are not in their conclusions."))

  (defruled identifier-continuation-p-when-ranges-within-ranges-p
    (implies (and (ranges-within-ranges-p continue1 continue2)
                  (ranges-within-ranges-p medial1 medial2)
                  (identifier-continuation-p cps continue1 medial1))
             (identifier-continuation-p cps continue2 medial2))
    :induct (identifier-continuation-p cps continue1 medial1)
    :enable (identifier-continuation-p
             code-point-in-ranges-p-when-ranges-within-ranges-p))

  (defruled identifier-syntax-p-when-identifier-classes-within-p
    (implies (and (identifier-classes-within-p classes1 classes2)
                  (identifier-syntax-p cps classes1))
             (identifier-syntax-p cps classes2))
    :enable (identifier-classes-within-p
             identifier-syntax-p
             identifier-continuation-p-when-ranges-within-ranges-p
             code-point-in-ranges-p-when-ranges-within-ranges-p)))
