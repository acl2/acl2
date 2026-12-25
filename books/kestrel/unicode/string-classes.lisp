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
(include-book "emoji-sequences")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ string-classes
  :parents (regular-expressions)
  :short "The character classes with strings of regular expressions,
          and the properties of strings
          [UTS #18, Sections 1.2.1 and 2.2.1 and Annexes D and E]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character class of [UTS #18, Section 2.2.1] can have strings
     beside code points: @('[a-z\\q{ch|ll|rr}]') is the letters
     from @('a') to @('z') and the three strings @('ch'), @('ll')
     and @('rr').
     A property of strings [UTS #18, Section 1.2.1 and Annex E]
     is such a class too: @('\\p{RGI_Emoji}') has single code points,
     and sequences of code points such as the two regional indicators
     of a flag.
     So a class is a set of strings,
     where a code point is the string of that one code point.
     These classes are for the parts of a text
     that a reader takes as one character.")
   (xdoc::p
    "Here @(tsee string-class) is the abstract syntax of these classes:
     a class of code points (see @(see character-classes)),
     a list of strings, a property of strings given by name,
     and the operations on them.
     A set of strings is a @(tsee string-set):
     ranges for its strings of one code point,
     and a list for the others.
     @(tsee string-class-set) gives the set of a class,
     and @(tsee string-class-expression) a regular expression
     that matches the strings of the class,
     the longer ones first, as [UTS #18, Section 2.2.1] describes.")
   (xdoc::p
    "There are two complements [UTS #18, Annex D].
     The complement that is written @('[^...]')
     is the complement in the set of the code points:
     it has the code points that are not in the class, and no other string.
     @('\\P{...}') is that complement too [UTS #18, Section 1.2],
     also for a property of strings:
     the example @('[\\P{Script=Greek}&&\\P{Basic_Emoji}]')
     of [UTS #18, Section 1.3] is the code points
     that are neither Greek nor in @('Basic_Emoji').
     [UTS #18, Annex D] lets an implementation reject the complement
     of a class that has, or could have, strings;
     here that complement is valid.
     The full complement, written @('[!!...]'),
     is every string that is not in the class;
     an implementation need not have it.
     A class with a full complement is valid
     if what it resolves to is a finite set:
     @('[A--[!!B]]') is the strings that are in both classes.
     [UTS #18, Annex D] resolves a class with an enhanced set,
     which is a set of strings with a flag that says
     whether it stands for its full complement:
     see @(tsee enhanced-string-set) and @(tsee string-class-resolve).
     The theorem @('string-class-resolve-correct') says that
     the result has the strings that the operations of the class mean
     (see @(tsee string-class-contains-p)).")
   (xdoc::p
    "Four passages of [UTS #18, Annex D], in revision 25 of [UTS #18],
     do not agree with the rest of the document.
     The definitions here follow the rest.")
   (xdoc::ul
    (xdoc::li
     "The table of the operations on two enhanced sets
      has, for the symmetric difference, the result sets and the flags
      of its rows for the difference;
      its examples are those of the symmetric difference.
      Here the symmetric difference of two enhanced sets
      is the symmetric difference of the two sets,
      full-complemented if exactly one of the two is,
      which is what the examples show:
      see @(tsee enhanced-string-set-symmetric-difference).")
    (xdoc::li
     "In the same table, the example result of the intersection
      of two full-complemented sets is written
      without the sign of the complement.
      The columns for the set and the flag have the complement,
      as here: see @(tsee enhanced-string-set-intersection).")
    (xdoc::li
     "The list of the unary operations has @('\\P{expression}')
      with @('[!!expression]'), as a full complement.
      With that reading the example of [UTS #18, Section 1.3] above
      would be the full complement of a set with strings.
      Here @('\\P{...}') is the constructor @(':complement')
      of @(tsee string-class);
      the constructor @(':full-complement') is for @('[!!...]').")
    (xdoc::li
     "The annex says that a class with a full complement can be allowed
      if the outermost class does not resolve to infinitely many strings.
      It also lists a full-complemented class with only characters
      among the results of the resolution,
      and calls @('[!!C--S]') allowable,
      where @('C') has no strings and @('S') has some:
      that class has every string but some code points,
      and the annex does not say what it matches.
      Here a class is valid if it resolves to a finite set
      (see @(tsee string-class-valid-p));
      @(tsee string-class-outcome) tells the four cases apart."))
   (xdoc::p
    "The properties of strings here are the seven
     of [UTS #18, Section 2.7] that this library has:
     see @(tsee string-property-set).
     [UTS #18, Annex E] also has the notation @('\\m{...}')
     for a property of strings outside of a class,
     for implementations without classes with strings;
     it means the same."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod string-set
  :short "Fixtype of sets of strings of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "The strings of one code point are given by ranges of code points,
     and the other strings by a list.
     A string of one code point in the list does not count:
     see @(tsee string-set-contains-p),
     and @(tsee string-set-of) to make a set from any list of strings.
     This representation is this library's own."))
  ((ranges range-list)
   (strings code-point-list-list))
  :pred string-set-p)

;;;;;;;;;;;;;;;;;;;;

(define string-set-contains-p ((cps code-point-listp) (set string-set-p))
  :returns (yes/no booleanp)
  :short "Check if a string of code points is in a set of strings."
  (b* ((cps (code-point-list-fix cps))
       ((string-set set) set))
    (if (and (consp cps)
             (not (consp (cdr cps))))
        (code-point-in-ranges-p (car cps) set.ranges)
      (and (member-equal cps set.strings) t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define single-code-points ((strings code-point-list-listp))
  :returns (cps code-point-listp)
  :short "The code points of the strings of a list
          that have one code point."
  (b* (((when (endp strings)) nil)
       (string (code-point-list-fix (car strings)))
       (rest (single-code-points (cdr strings))))
    (if (and (consp string)
             (not (consp (cdr string))))
        (cons (car string) rest)
      rest))
  :hooks (:fix)

  ///

  (defrule member-equal-of-single-code-points
    (implies (code-point-p cp)
             (iff (member-equal cp (single-code-points strings))
                  (member-equal (list cp)
                                (code-point-list-list-fix strings))))
    :induct (len strings)
    :enable (len member-equal code-point-list-list-fix)
    :expand ((code-point-list-fix (car strings))
             (code-point-list-fix (cdr (car strings))))))

;;;;;;;;;;;;;;;;;;;;

(define string-list-keep-longer ((strings code-point-list-listp))
  :returns (longer code-point-list-listp)
  :short "The strings of a list that have two or more code points."
  (b* (((when (endp strings)) nil)
       (string (code-point-list-fix (car strings)))
       (rest (string-list-keep-longer (cdr strings))))
    (if (consp (cdr string))
        (cons string rest)
      rest))
  :hooks (:fix)

  ///

  (defrule member-equal-of-string-list-keep-longer
    (iff (member-equal string (string-list-keep-longer strings))
         (and (consp (cdr string))
              (member-equal string (code-point-list-list-fix strings))))
    :induct (len strings)
    :enable (len member-equal code-point-list-list-fix)))

;;;;;;;;;;;;;;;;;;;;

(define string-set-of ((ranges range-listp) (strings code-point-list-listp))
  :returns (set string-set-p)
  :short "The set of the code points of a list of ranges
          and of the strings of a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "A string of the list can have one code point:
     its code point is added to the ranges."))
  (make-string-set
   :ranges (ranges-union ranges
                         (code-points-to-ranges (single-code-points strings)))
   :strings strings)
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-set-of
    (equal (string-set-contains-p cps (string-set-of ranges strings))
           (b* ((cps (code-point-list-fix cps)))
             (or (and (consp cps)
                      (not (consp (cdr cps)))
                      (code-point-in-ranges-p (car cps) ranges))
                 (and (member-equal cps (code-point-list-list-fix strings))
                      t))))
    :enable string-set-contains-p
    :expand ((code-point-list-fix cps)
             (code-point-list-fix (cdr cps)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The operations on sets of strings.

(define string-set-union ((set1 string-set-p) (set2 string-set-p))
  :returns (set string-set-p)
  :short "The union of two sets of strings."
  (b* (((string-set set1) set1)
       ((string-set set2) set2))
    (make-string-set :ranges (ranges-union set1.ranges set2.ranges)
                     :strings (append set1.strings set2.strings)))
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-set-union
    (equal (string-set-contains-p cps (string-set-union set1 set2))
           (or (string-set-contains-p cps set1)
               (string-set-contains-p cps set2)))
    :enable string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define string-set-intersection ((set1 string-set-p) (set2 string-set-p))
  :returns (set string-set-p)
  :short "The intersection of two sets of strings."
  (b* (((string-set set1) set1)
       ((string-set set2) set2))
    (make-string-set :ranges (ranges-intersection set1.ranges set2.ranges)
                     :strings (intersection-equal set1.strings
                                                  set2.strings)))
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-set-intersection
    (equal (string-set-contains-p cps (string-set-intersection set1 set2))
           (and (string-set-contains-p cps set1)
                (string-set-contains-p cps set2)))
    :enable string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define string-set-difference ((set1 string-set-p) (set2 string-set-p))
  :returns (set string-set-p)
  :short "The strings of a set that are not in another set."
  (b* (((string-set set1) set1)
       ((string-set set2) set2))
    (make-string-set :ranges (ranges-difference set1.ranges set2.ranges)
                     :strings (set-difference-equal set1.strings
                                                    set2.strings)))
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-set-difference
    (equal (string-set-contains-p cps (string-set-difference set1 set2))
           (and (string-set-contains-p cps set1)
                (not (string-set-contains-p cps set2))))
    :enable string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define string-set-symmetric-difference ((set1 string-set-p)
                                         (set2 string-set-p))
  :returns (set string-set-p)
  :short "The strings that are in one of two sets and not in the other."
  (string-set-union (string-set-difference set1 set2)
                    (string-set-difference set2 set1))
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-set-symmetric-difference
    (equal (string-set-contains-p cps
                                  (string-set-symmetric-difference set1 set2))
           (not (equal (string-set-contains-p cps set1)
                       (string-set-contains-p cps set2))))))

;;;;;;;;;;;;;;;;;;;;

(define string-set-code-points ((set string-set-p))
  :returns (new-set string-set-p)
  :short "The strings of a set that have one code point."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the intersection of the set with the set of the code points,
     which [UTS #18, Section 1.2.3] calls narrowing the set."))
  (make-string-set :ranges (string-set->ranges set)
                   :strings nil)
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-set-code-points
    (equal (string-set-contains-p cps (string-set-code-points set))
           (b* ((cps (code-point-list-fix cps)))
             (and (consp cps)
                  (not (consp (cdr cps)))
                  (string-set-contains-p cps set))))
    :enable string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define string-set-other-code-points ((set string-set-p))
  :returns (new-set string-set-p)
  :short "The code points that are not in a set of strings,
          as a set of strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the complement of the set in the set of the code points
     [UTS #18, Annex D]: it has no string of two or more code points,
     and it does not have the empty string."))
  (make-string-set :ranges (ranges-complement (string-set->ranges set))
                   :strings nil)
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-set-other-code-points
    (equal (string-set-contains-p cps (string-set-other-code-points set))
           (b* ((cps (code-point-list-fix cps)))
             (and (consp cps)
                  (not (consp (cdr cps)))
                  (not (string-set-contains-p cps set)))))
    :enable string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod enhanced-string-set
  :short "Fixtype of the enhanced sets of strings
          of [UTS #18, Annex D]."
  :long
  (xdoc::topstring
   (xdoc::p
    "An enhanced set is a set of strings and a flag.
     If the flag is @('nil') it stands for the set,
     and otherwise for the full complement of the set,
     which is every string that is not in it:
     see @(tsee enhanced-string-set-contains-p)."))
  ((set string-set)
   (complemented bool))
  :pred enhanced-string-set-p)

;;;;;;;;;;;;;;;;;;;;

(define enhanced-string-set-contains-p ((cps code-point-listp)
                                        (set enhanced-string-set-p))
  :returns (yes/no booleanp)
  :short "Check if a string of code points is in what
          an enhanced set stands for."
  (b* (((enhanced-string-set set) set)
       (in (string-set-contains-p cps set.set)))
    (if set.complemented
        (not in)
      in))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define enhanced-string-set-full-complement ((set enhanced-string-set-p))
  :returns (new-set enhanced-string-set-p)
  :short "The full complement of an enhanced set:
          the flag is toggled [UTS #18, Annex D]."
  (b* (((enhanced-string-set set) set))
    (make-enhanced-string-set :set set.set
                              :complemented (not set.complemented)))
  :hooks (:fix)

  ///

  (defrule enhanced-string-set-contains-p-of-full-complement
    (equal (enhanced-string-set-contains-p
            cps (enhanced-string-set-full-complement set))
           (not (enhanced-string-set-contains-p cps set)))
    :enable enhanced-string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define enhanced-string-set-complement ((set enhanced-string-set-p))
  :returns (new-set enhanced-string-set-p)
  :short "The complement of an enhanced set
          in the set of the code points [UTS #18, Annex D]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is not full-complemented:
     it is the code points that are not in the set,
     or, for a full-complemented set, the code points of its set."))
  (b* (((enhanced-string-set set) set))
    (make-enhanced-string-set
     :set (if set.complemented
              (string-set-code-points set.set)
            (string-set-other-code-points set.set))
     :complemented nil))
  :hooks (:fix)

  ///

  (defrule enhanced-string-set-contains-p-of-complement
    (equal (enhanced-string-set-contains-p
            cps (enhanced-string-set-complement set))
           (b* ((cps (code-point-list-fix cps)))
             (and (consp cps)
                  (not (consp (cdr cps)))
                  (not (enhanced-string-set-contains-p cps set)))))
    :enable enhanced-string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define enhanced-string-set-union ((set1 enhanced-string-set-p)
                                   (set2 enhanced-string-set-p))
  :returns (set enhanced-string-set-p)
  :short "The union of two enhanced sets
          [UTS #18, Annex D, Binary Operations]."
  (b* (((enhanced-string-set set1) set1)
       ((enhanced-string-set set2) set2))
    (cond ((and (not set1.complemented) (not set2.complemented))
           (make-enhanced-string-set
            :set (string-set-union set1.set set2.set)
            :complemented nil))
          ((not set1.complemented)
           (make-enhanced-string-set
            :set (string-set-difference set2.set set1.set)
            :complemented t))
          ((not set2.complemented)
           (make-enhanced-string-set
            :set (string-set-difference set1.set set2.set)
            :complemented t))
          (t (make-enhanced-string-set
              :set (string-set-intersection set1.set set2.set)
              :complemented t))))
  :hooks (:fix)

  ///

  (defrule enhanced-string-set-contains-p-of-union
    (equal (enhanced-string-set-contains-p
            cps (enhanced-string-set-union set1 set2))
           (or (enhanced-string-set-contains-p cps set1)
               (enhanced-string-set-contains-p cps set2)))
    :enable enhanced-string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define enhanced-string-set-intersection ((set1 enhanced-string-set-p)
                                          (set2 enhanced-string-set-p))
  :returns (set enhanced-string-set-p)
  :short "The intersection of two enhanced sets
          [UTS #18, Annex D, Binary Operations]."
  (b* (((enhanced-string-set set1) set1)
       ((enhanced-string-set set2) set2))
    (cond ((and (not set1.complemented) (not set2.complemented))
           (make-enhanced-string-set
            :set (string-set-intersection set1.set set2.set)
            :complemented nil))
          ((not set1.complemented)
           (make-enhanced-string-set
            :set (string-set-difference set1.set set2.set)
            :complemented nil))
          ((not set2.complemented)
           (make-enhanced-string-set
            :set (string-set-difference set2.set set1.set)
            :complemented nil))
          (t (make-enhanced-string-set
              :set (string-set-union set1.set set2.set)
              :complemented t))))
  :hooks (:fix)

  ///

  (defrule enhanced-string-set-contains-p-of-intersection
    (equal (enhanced-string-set-contains-p
            cps (enhanced-string-set-intersection set1 set2))
           (and (enhanced-string-set-contains-p cps set1)
                (enhanced-string-set-contains-p cps set2)))
    :enable enhanced-string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define enhanced-string-set-difference ((set1 enhanced-string-set-p)
                                        (set2 enhanced-string-set-p))
  :returns (set enhanced-string-set-p)
  :short "The difference of two enhanced sets
          [UTS #18, Annex D, Binary Operations]."
  (b* (((enhanced-string-set set1) set1)
       ((enhanced-string-set set2) set2))
    (cond ((and (not set1.complemented) (not set2.complemented))
           (make-enhanced-string-set
            :set (string-set-difference set1.set set2.set)
            :complemented nil))
          ((not set1.complemented)
           (make-enhanced-string-set
            :set (string-set-intersection set1.set set2.set)
            :complemented nil))
          ((not set2.complemented)
           (make-enhanced-string-set
            :set (string-set-union set1.set set2.set)
            :complemented t))
          (t (make-enhanced-string-set
              :set (string-set-difference set2.set set1.set)
              :complemented nil))))
  :hooks (:fix)

  ///

  (defrule enhanced-string-set-contains-p-of-difference
    (equal (enhanced-string-set-contains-p
            cps (enhanced-string-set-difference set1 set2))
           (and (enhanced-string-set-contains-p cps set1)
                (not (enhanced-string-set-contains-p cps set2))))
    :enable enhanced-string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;

(define enhanced-string-set-symmetric-difference
  ((set1 enhanced-string-set-p)
   (set2 enhanced-string-set-p))
  :returns (set enhanced-string-set-p)
  :short "The symmetric difference of two enhanced sets."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the symmetric difference of the two sets,
     full-complemented if exactly one of the two enhanced sets is.
     The four examples of the table of [UTS #18, Annex D] agree with it.
     The columns of that table for the result set and for its flag
     do not: they repeat those of the difference.
     With them the symmetric difference of the sets
     @($\\{\\alpha, \\beta\\}$) and @($\\{\\beta, \\gamma\\}$),
     neither full-complemented, would be @($\\{\\alpha\\}$),
     where the example of the same row has
     @($\\{\\alpha, \\gamma\\}$)."))
  (b* (((enhanced-string-set set1) set1)
       ((enhanced-string-set set2) set2))
    (make-enhanced-string-set
     :set (string-set-symmetric-difference set1.set set2.set)
     :complemented (not (equal set1.complemented set2.complemented))))
  :hooks (:fix)

  ///

  (defrule enhanced-string-set-contains-p-of-symmetric-difference
    (equal (enhanced-string-set-contains-p
            cps (enhanced-string-set-symmetric-difference set1 set2))
           (not (equal (enhanced-string-set-contains-p cps set1)
                       (enhanced-string-set-contains-p cps set2))))
    :enable enhanced-string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define string-property-set ((name stringp) (ver versionp))
  :returns (mv (ok booleanp) (set string-set-p))
  :short "The set of the strings that have a property of strings,
          given by its name, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The properties are those of [UTS #51, Annex B.1]
     that [UTS #18, Section 2.7] lists as properties of strings:
     @('Basic_Emoji'), @('Emoji_Keycap_Sequence'),
     @('RGI_Emoji_Modifier_Sequence'), @('RGI_Emoji_Flag_Sequence'),
     @('RGI_Emoji_Tag_Sequence'), @('RGI_Emoji_ZWJ_Sequence')
     and @('RGI_Emoji')
     (see @(see emoji-sequences)).
     They are not in the files of aliases of the
     Unicode Character Database, and each has one name,
     which is matched without regard to case, spaces,
     hyphens and underscores (see @(tsee symbolic-value-key)).
     The first result is @('nil') for any other name.
     @('RGI_Emoji_Qualification'), which [UTS #18, Section 2.7] also lists,
     is not here."))
  (b* ((key (symbolic-value-key name)))
    (cond ((equal key "basicemoji")
           (mv t (string-set-of (basic-emoji-character-ranges ver)
                                (basic-emoji-sequences ver))))
          ((equal key "emojikeycapsequence")
           (mv t (string-set-of nil (emoji-keycap-sequences ver))))
          ((equal key "rgiemojimodifiersequence")
           (mv t (string-set-of nil (rgi-emoji-modifier-sequences ver))))
          ((equal key "rgiemojiflagsequence")
           (mv t (string-set-of nil (rgi-emoji-flag-sequences ver))))
          ((equal key "rgiemojitagsequence")
           (mv t (string-set-of nil (rgi-emoji-tag-sequences ver))))
          ((equal key "rgiemojizwjsequence")
           (mv t (string-set-of nil (rgi-emoji-zwj-sequences ver))))
          ((equal key "rgiemoji")
           (mv t (string-set-of
                  (basic-emoji-character-ranges ver)
                  (append (basic-emoji-sequences ver)
                          (emoji-keycap-sequences ver)
                          (rgi-emoji-modifier-sequences ver)
                          (rgi-emoji-flag-sequences ver)
                          (rgi-emoji-tag-sequences ver)
                          (rgi-emoji-zwj-sequences ver)))))
          (t (mv nil (make-string-set :ranges nil :strings nil)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel code-point-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (code-point-list-fix x) nil))
  :enable code-point-list-fix)

(defsection string-property-set-theorems
  :short "The sets of the seven properties of strings
          are those of the predicates of the emoji sequences."

  (defrule string-property-set-of-basic-emoji
    (equal (string-set-contains-p
            cps (mv-nth 1 (string-property-set "Basic_Emoji" ver)))
           (basic-emoji-p cps ver))
    :enable (string-property-set basic-emoji-p))

  (defrule string-property-set-of-emoji-keycap-sequence
    (equal (string-set-contains-p
            cps (mv-nth 1 (string-property-set "Emoji_Keycap_Sequence" ver)))
           (and (member-equal (code-point-list-fix cps)
                              (emoji-keycap-sequences ver))
                t))
    :enable string-property-set)

  (defrule string-property-set-of-rgi-emoji-modifier-sequence
    (equal (string-set-contains-p
            cps
            (mv-nth 1 (string-property-set "RGI_Emoji_Modifier_Sequence"
                                           ver)))
           (rgi-emoji-modifier-sequence-p cps ver))
    :enable (string-property-set rgi-emoji-modifier-sequence-p))

  (defrule string-property-set-of-rgi-emoji-flag-sequence
    (equal (string-set-contains-p
            cps
            (mv-nth 1 (string-property-set "RGI_Emoji_Flag_Sequence" ver)))
           (rgi-emoji-flag-sequence-p cps ver))
    :enable (string-property-set rgi-emoji-flag-sequence-p))

  (defrule string-property-set-of-rgi-emoji-tag-sequence
    (equal (string-set-contains-p
            cps
            (mv-nth 1 (string-property-set "RGI_Emoji_Tag_Sequence" ver)))
           (rgi-emoji-tag-sequence-p cps ver))
    :enable (string-property-set rgi-emoji-tag-sequence-p))

  (defrule string-property-set-of-rgi-emoji-zwj-sequence
    (equal (string-set-contains-p
            cps
            (mv-nth 1 (string-property-set "RGI_Emoji_ZWJ_Sequence" ver)))
           (rgi-emoji-zwj-sequence-p cps ver))
    :enable (string-property-set rgi-emoji-zwj-sequence-p))

  (defrule string-property-set-of-rgi-emoji
    (equal (string-set-contains-p
            cps (mv-nth 1 (string-property-set "RGI_Emoji" ver)))
           (rgi-emoji-p cps ver))
    :enable (string-property-set
             rgi-emoji-p
             basic-emoji-p
             rgi-emoji-modifier-sequence-p
             rgi-emoji-flag-sequence-p
             rgi-emoji-tag-sequence-p
             rgi-emoji-zwj-sequence-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the type need induction.
  (local (set-induction-depth-limit 1))

  (fty::deftypes string-class-types
    (fty::deftagsum string-class
      :short "Fixtype of the character classes with strings
              of regular expressions."
      :long
      (xdoc::topstring
       (xdoc::p
        "A class is a character class without strings
         (@(':characters'): see @(tsee character-class));
         a list of strings (@(':strings')),
         which is @('\\q{...}') [UTS #18, Section 2.2.1];
         a property of strings given by name (@(':property')),
         which is @('\\p{name}') [UTS #18, Annex E];
         the complement in the set of the code points (@(':complement')),
         which is @('[^...]') and @('\\P{...}');
         the full complement (@(':full-complement')),
         which is @('[!!...]') [UTS #18, Annex D];
         or the union, the intersection, the difference
         or the symmetric difference of two classes.
         See @(tsee string-class-contains-p) for the strings of a class."))
      (:characters ((class character-class)))
      (:strings ((strings code-point-list-list)))
      (:property ((name string)))
      (:complement ((class string-class)))
      (:full-complement ((class string-class)))
      (:union ((left string-class) (right string-class)))
      (:intersection ((left string-class) (right string-class)))
      (:difference ((left string-class) (right string-class)))
      (:symmetric-difference ((left string-class) (right string-class)))
      :pred string-class-p)))

;;;;;;;;;;;;;;;;;;;;

(define string-class-names-known-p ((class string-class-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that the names of the properties and of the values
          of a character class with strings are known,
          in a version of Unicode."
  (string-class-case
   class
   :characters (character-class-valid-p class.class ver)
   :strings t
   :property (b* (((mv ok &) (string-property-set class.name ver))) ok)
   :complement (string-class-names-known-p class.class ver)
   :full-complement (string-class-names-known-p class.class ver)
   :union (and (string-class-names-known-p class.left ver)
               (string-class-names-known-p class.right ver))
   :intersection (and (string-class-names-known-p class.left ver)
                      (string-class-names-known-p class.right ver))
   :difference (and (string-class-names-known-p class.left ver)
                    (string-class-names-known-p class.right ver))
   :symmetric-difference (and (string-class-names-known-p class.left ver)
                              (string-class-names-known-p class.right ver)))
  :measure (string-class-count class)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define string-class-contains-p ((class string-class-p)
                                 (cps code-point-listp)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a string of code points is in a character class
          with strings, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what the class means, as a set of strings
     [UTS #18, Annex D].
     A class without strings has the strings of one code point
     of its code points.
     The complement has the strings of one code point
     that are not in the class,
     and the full complement every string that is not in the class;
     so a class with a full complement can have infinitely many strings.
     A property whose name is not known has no string."))
  (string-class-case
   class
   :characters (b* ((cps (code-point-list-fix cps)))
                 (and (consp cps)
                      (not (consp (cdr cps)))
                      (character-class-contains-p class.class (car cps) ver)))
   :strings (and (member-equal (code-point-list-fix cps) class.strings) t)
   :property (b* (((mv & set) (string-property-set class.name ver)))
               (string-set-contains-p cps set))
   :complement (b* ((cps (code-point-list-fix cps)))
                 (and (consp cps)
                      (not (consp (cdr cps)))
                      (not (string-class-contains-p class.class cps ver))))
   :full-complement (not (string-class-contains-p class.class cps ver))
   :union (or (string-class-contains-p class.left cps ver)
              (string-class-contains-p class.right cps ver))
   :intersection (and (string-class-contains-p class.left cps ver)
                      (string-class-contains-p class.right cps ver))
   :difference (and (string-class-contains-p class.left cps ver)
                    (not (string-class-contains-p class.right cps ver)))
   :symmetric-difference
   (not (equal (string-class-contains-p class.left cps ver)
               (string-class-contains-p class.right cps ver))))
  :measure (string-class-count class)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define string-class-resolve ((class string-class-p) (ver versionp))
  :returns (set enhanced-string-set-p)
  :short "The enhanced set that a character class with strings
          resolves to, in a version of Unicode
          [UTS #18, Annex D]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The set of the result is finite.
     If the result is full-complemented,
     the class has every string but those of that set,
     and it is not valid at the top level of a regular expression:
     see @(tsee string-class-valid-p)."))
  (string-class-case
   class
   :characters (make-enhanced-string-set
                :set (make-string-set
                      :ranges (character-class-ranges class.class ver)
                      :strings nil)
                :complemented nil)
   :strings (make-enhanced-string-set
             :set (string-set-of nil class.strings)
             :complemented nil)
   :property (b* (((mv & set) (string-property-set class.name ver)))
               (make-enhanced-string-set :set set :complemented nil))
   :complement (enhanced-string-set-complement
                (string-class-resolve class.class ver))
   :full-complement (enhanced-string-set-full-complement
                     (string-class-resolve class.class ver))
   :union (enhanced-string-set-union
           (string-class-resolve class.left ver)
           (string-class-resolve class.right ver))
   :intersection (enhanced-string-set-intersection
                  (string-class-resolve class.left ver)
                  (string-class-resolve class.right ver))
   :difference (enhanced-string-set-difference
                (string-class-resolve class.left ver)
                (string-class-resolve class.right ver))
   :symmetric-difference (enhanced-string-set-symmetric-difference
                          (string-class-resolve class.left ver)
                          (string-class-resolve class.right ver)))
  :measure (string-class-count class)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule string-class-resolve-correct
    :parents (string-class-resolve string-class-contains-p)
    :short "The enhanced set that a class resolves to
            has the strings of the class."
    (equal (enhanced-string-set-contains-p cps
                                           (string-class-resolve class ver))
           (string-class-contains-p class cps ver))
    :induct (string-class-resolve class ver)
    :enable (string-class-resolve
             string-class-contains-p
             enhanced-string-set-contains-p
             string-set-contains-p
             character-class-contains-p)))

;;;;;;;;;;;;;;;;;;;;

(define string-class-valid-p ((class string-class-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that a character class with strings is valid
          at the top level of a regular expression,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The names of the class have to be known,
     and the class must not resolve to a full complement,
     which is an infinite set of strings [UTS #18, Annex D].
     A full complement inside the class is valid
     if the operations around it give a finite set."))
  (and (string-class-names-known-p class ver)
       (not (enhanced-string-set->complemented
             (string-class-resolve class ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define string-set-only-code-points-p ((set string-set-p))
  :returns (yes/no booleanp)
  :short "Check that every string of a set of strings is one code point."
  (b* (((string-set set) set))
    (and (not (member-equal nil set.strings))
         (not (consp (string-list-keep-longer set.strings)))))
  :hooks (:fix)

  ///

  (defruled len-when-string-set-only-code-points-p
    (implies (and (string-set-only-code-points-p set)
                  (string-set-contains-p cps set))
             (equal (len cps) 1))
    :enable (string-set-contains-p len)
    :use ((:instance member-equal-of-string-list-keep-longer
                     (string (code-point-list-fix cps))
                     (strings (string-set->strings set)))
          (:instance len-of-code-point-list-fix (x cps)))
    :disable (member-equal-of-string-list-keep-longer
              len-of-code-point-list-fix)
    :expand ((len (code-point-list-fix cps))
             (len (cdr (code-point-list-fix cps))))))

;;;;;;;;;;;;;;;;;;;;

(define string-class-outcome ((class string-class-p) (ver versionp))
  :returns (outcome (member-eq outcome '(:characters
                                         :strings
                                         :full-complement-of-characters
                                         :full-complement-of-strings)))
  :short "The kind of set that a character class with strings resolves to,
          in a version of Unicode [UTS #18, Annex D]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, Annex D] names three results of the resolution:
     a class with only characters (@(':characters')),
     a class with strings (@(':strings')),
     and a full-complemented class with only characters
     (@(':full-complement-of-characters')).
     The fourth, the full complement of a set with a string
     that is not one code point (@(':full-complement-of-strings')),
     is the one that its examples call not allowable.
     A class is valid here in the first two cases:
     see @(tsee string-class-valid-p),
     and @(see string-classes) for the third case.")
   (xdoc::p
    "This function is this library's own."))
  (b* (((enhanced-string-set result) (string-class-resolve class ver))
       (only (string-set-only-code-points-p result.set)))
    (cond ((and (not result.complemented) only) :characters)
          ((not result.complemented) :strings)
          (only :full-complement-of-characters)
          (t :full-complement-of-strings)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define string-class-set ((class string-class-p) (ver versionp))
  :returns (set string-set-p)
  :short "The set of the strings of a character class with strings,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the set of the strings of a class that is valid
     (see @(tsee string-class-valid-p)).
     For a class that resolves to a full complement
     it is the set of the strings that the class does not have."))
  (enhanced-string-set->set (string-class-resolve class ver))
  :hooks (:fix)

  ///

  (defrule string-set-contains-p-of-string-class-set
    (implies (not (enhanced-string-set->complemented
                   (string-class-resolve class ver)))
             (equal (string-set-contains-p cps (string-class-set class ver))
                    (string-class-contains-p class cps ver)))
    :use string-class-resolve-correct
    :disable string-class-resolve-correct
    :enable enhanced-string-set-contains-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The regular expression of a set of strings.

(define string-list-insert-by-length ((string code-point-listp)
                                      (strings code-point-list-listp))
  :returns (new-strings code-point-list-listp)
  :short "Put a string in a list of strings,
          before the first one that is not longer."
  (b* ((new (code-point-list-fix string))
       ((when (endp strings)) (list new))
       (first (code-point-list-fix (car strings))))
    (if (<= (len first) (len new))
        (cons new (code-point-list-list-fix strings))
      (cons first (string-list-insert-by-length string (cdr strings)))))
  :hooks (:fix)

  ///

  (defrule member-equal-of-string-list-insert-by-length
    (iff (member-equal x (string-list-insert-by-length string strings))
         (or (equal x (code-point-list-fix string))
             (member-equal x (code-point-list-list-fix strings))))
    :induct (len strings)
    :enable (len member-equal code-point-list-list-fix)))

;;;;;;;;;;;;;;;;;;;;

(define string-list-sort-by-length ((strings code-point-list-listp))
  :returns (sorted code-point-list-listp)
  :short "Put the strings of a list in order, the longer ones first."
  :long
  (xdoc::topstring
   (xdoc::p
    "Strings of the same length keep their order."))
  (if (endp strings)
      nil
    (string-list-insert-by-length
     (car strings)
     (string-list-sort-by-length (cdr strings))))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule member-equal-of-string-list-sort-by-length
    (iff (member-equal x (string-list-sort-by-length strings))
         (member-equal x (code-point-list-list-fix strings)))
    :induct (len strings)
    :enable (len member-equal code-point-list-list-fix)))

;;;;;;;;;;;;;;;;;;;;

(define string-list-longest-first-p ((strings code-point-list-listp))
  :returns (yes/no booleanp)
  :short "Check that no string of a list is longer
          than the one before it."
  (or (endp strings)
      (endp (cdr strings))
      (and (<= (len (code-point-list-fix (cadr strings)))
               (len (code-point-list-fix (car strings))))
           (string-list-longest-first-p (cdr strings))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv string-list-longest-first-p
    :hints (("Goal"
             :induct (len strings)
             :in-theory (enable len code-point-list-list-fix)
             :expand ((string-list-longest-first-p strings)
                      (string-list-longest-first-p
                       (code-point-list-list-fix strings))
                      (code-point-list-list-fix (cdr strings))))))

  (defrule string-list-longest-first-p-of-string-list-insert-by-length
    (implies (string-list-longest-first-p strings)
             (string-list-longest-first-p
              (string-list-insert-by-length string strings)))
    :induct (len strings)
    :enable (len string-list-insert-by-length)
    :expand ((string-list-insert-by-length string (cdr strings))))

  (defrule string-list-longest-first-p-of-string-list-sort-by-length
    (string-list-longest-first-p (string-list-sort-by-length strings))
    :induct (len strings)
    :enable (len string-list-sort-by-length)))

;;;;;;;;;;;;;;;;;;;;

(define string-list-alternation ((strings code-point-list-listp)
                                 (last regular-expression-p))
  :returns (regex regular-expression-p)
  :short "The regular expression that tries the strings of a list
          in their order, and then a last regular expression."
  (if (endp strings)
      (regular-expression-fix last)
    (regular-expression-alt
     (regular-expression-literal (code-point-list-fix (car strings)))
     (string-list-alternation (cdr strings) last)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define string-set-expression ((set string-set-p))
  :returns (regex regular-expression-p)
  :short "A regular expression that matches the strings of a set."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the choice of [UTS #18, Section 2.2.1]:
     first the strings of two or more code points, the longer ones first;
     then the class of the code points of the set;
     and last the empty string, if the set has it.
     With the longer strings first, a regular expression engine
     that takes the first choice that matches
     finds a longer string before one that it starts with.")
   (xdoc::p
    "The theorem
     @('regular-expression-match-p-of-string-set-expression')
     says that the regular expression matches the stretches of a text
     that are strings of the set."))
  (b* (((string-set set) set)
       (longer (string-list-sort-by-length
                (string-list-keep-longer set.strings)))
       (class (regular-expression-class
               (character-class-range-list set.ranges)))
       (last (if (member-equal nil set.strings)
                 (regular-expression-alt class (regular-expression-empty))
               class)))
    (string-list-alternation longer last))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define string-class-expression ((class string-class-p) (ver versionp))
  :returns (regex regular-expression-p)
  :short "A regular expression that matches the strings
          of a character class with strings, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for a class that is valid
     (see @(tsee string-class-valid-p)):
     see @(tsee string-set-expression)."))
  (string-set-expression (string-class-set class ver))
  :hooks (:fix))


;;;;;;;;;;;;;;;;;;;;

(defsection string-class-expression-theorems
  :short "The regular expression of a set of strings
          matches the strings of the set."
  :long
  (xdoc::topstring
   (xdoc::p
    "A stretch of a text is matched by the regular expression of a set
     exactly when the string of its code points is in the set,
     and by the regular expression of a class with strings
     that does not resolve to a full complement
     exactly when that string is in the class."))

  (defrulel equal-of-take-when-true-listp
    (implies (and (natp n)
                  (true-listp string))
             (equal (equal (take n x) string)
                    (and (equal n (len string))
                         (equal (take (len string) x) string))))
    :rule-classes nil
    :cases ((equal n (len string)))
    :enable (natp nfix))

  (defrulel regular-expression-match-p-of-literal-as-stretch
    (implies (code-point-listp cps)
             (equal (regular-expression-match-p
                     (regular-expression-literal literal)
                     cps start end ver)
                    (and (<= (nfix start) (nfix end))
                         (<= (nfix end) (len cps))
                         (equal (take (- (nfix end) (nfix start))
                                      (nthcdr start cps))
                                (code-point-list-fix literal)))))
    :use ((:instance regular-expression-match-p-of-regular-expression-literal
                     (literal (code-point-list-fix literal)))
          (:instance equal-of-take-when-true-listp
                     (n (- (nfix end) (nfix start)))
                     (x (nthcdr start cps))
                     (string (code-point-list-fix literal))))
    :enable natp
    :disable regular-expression-match-p-of-regular-expression-literal)

  (defrule regular-expression-match-p-of-string-list-alternation
    (implies (code-point-listp cps)
             (equal (regular-expression-match-p
                     (string-list-alternation strings last)
                     cps start end ver)
                    (or (and (<= (nfix start) (nfix end))
                             (<= (nfix end) (len cps))
                             (member-equal
                              (take (- (nfix end) (nfix start))
                                    (nthcdr start cps))
                              (code-point-list-list-fix strings))
                             t)
                        (regular-expression-match-p last cps start end
                                                    ver))))
    :induct (len strings)
    :enable (string-list-alternation
             len
             member-equal
             code-point-list-list-fix)
    :disable regular-expression-match-p-of-regular-expression-literal)

  (defrulel car-of-take-of-nthcdr
    (implies (posp n)
             (equal (car (take n (nthcdr start cps)))
                    (nth start cps)))
    :expand ((take n (nthcdr start cps)))
    :enable posp)

  (defrulel consp-of-cdr-of-take
    (equal (consp (cdr (take n x)))
           (< 1 (nfix n)))
    :enable (take nfix)
    :expand ((take n x) (take (+ -1 n) (cdr x))))

  (defrulel cdr-of-take-under-iff
    (iff (cdr (take n x))
         (< 1 (nfix n)))
    :enable (take nfix)
    :expand ((take n x) (take (+ -1 n) (cdr x))))

  (defrulel regular-expression-match-p-of-class-of-ranges
    (equal (regular-expression-match-p
            (regular-expression-class (character-class-range-list ranges))
            cps start end ver)
           (and (equal (nfix end) (+ 1 (nfix start)))
                (<= (nfix end) (len cps))
                (code-point-in-ranges-p (nth start cps) ranges)))
    :expand ((regular-expression-match-p
              (regular-expression-class (character-class-range-list ranges))
              cps start end ver))
    :enable nfix)

  ;; The constructor without arguments is evaluated to a constant,
  ;; so the rule is about that constant.
  (defrulel regular-expression-match-p-of-empty
    (equal (regular-expression-match-p '(:empty) cps start end ver)
           (and (equal (nfix start) (nfix end))
                (<= (nfix end) (len cps))))
    :expand ((regular-expression-match-p '(:empty) cps start end ver))
    :enable nfix)

  (defrule regular-expression-match-p-of-string-set-expression
    (implies (code-point-listp cps)
             (equal (regular-expression-match-p (string-set-expression set)
                                                cps start end ver)
                    (and (<= (nfix start) (nfix end))
                         (<= (nfix end) (len cps))
                         (string-set-contains-p
                          (take (- (nfix end) (nfix start))
                                (nthcdr start cps))
                          set))))
    :cases ((equal (nfix end) (nfix start))
            (equal (nfix end) (+ 1 (nfix start))))
    :enable (string-set-expression
             string-set-contains-p
             nfix
             fix))

  (defrule regular-expression-match-p-of-string-class-expression
    (implies (and (code-point-listp cps)
                  (not (enhanced-string-set->complemented
                        (string-class-resolve class ver))))
             (equal (regular-expression-match-p
                     (string-class-expression class ver)
                     cps start end ver1)
                    (and (<= (nfix start) (nfix end))
                         (<= (nfix end) (len cps))
                         (string-class-contains-p
                          class
                          (take (- (nfix end) (nfix start))
                                (nthcdr start cps))
                          ver))))
    :enable string-class-expression))
