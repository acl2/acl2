; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "translation")

(include-book "kestrel/fty/string-option" :dir :system)
(include-book "kestrel/unicode/code-unit-offsets" :dir :system)
(include-book "kestrel/unicode/regular-expression-match-iterations" :dir :system)
(include-book "kestrel/unicode/regular-expression-ordered-captures" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-methods
  :parents (regex-crate)
  :short "The methods of the type @('Regex') of the crate @('regex')
          that search a @('&str')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are @('is_match'), @('find'), @('find_iter') and @('captures'),
     which search a text, and @('captures_len') and @('capture_names'),
     which are about the pattern alone.
     Each is a function here of the pattern that was given to @('Regex::new'),
     as a value of the abstract syntax
     (see @(see regex-abstract-syntax);
     @(see regex-construction) has the pattern of a text),
     and of the version of Unicode of the tables of the crate
     (see @(tsee regex-unicode-version)).
     For a pattern with no translation,
     which @('Regex::new') rejects (see @(see regex-translation)),
     the functions that search return what they return when nothing matches.")
   (xdoc::h3 "The text and the offsets")
   (xdoc::p
    "The text that these methods search, which the documentation of the crate
     calls the haystack, is a @('&str'): a string of Rust,
     which is a sequence of scalar values stored in UTF-8.
     Here it is a list of scalar values.
     The methods give a match by the offsets of its start and of its end
     in the bytes of the text (the type @('Match') of the crate),
     and the documentation of the crate says that an offset
     is never inside the bytes of one scalar value.
     The functions of the Unicode library give positions in a text,
     which count code points;
     here a position is turned into the offset of that position in UTF-8
     (see @(tsee regex-offset)).")
   (xdoc::h3 "Which matches")
   (xdoc::p
    "The matches of a pattern are those of the regular expression
     that it translates to
     (see @(tsee regex-pattern-regular-expression)),
     with the flags that hold at the start of a pattern
     given to @('Regex::new').
     [UTS #18] does not say which match a search finds,
     nor how the matches of a text are listed one after the other,
     and the Unicode library has a name for each of the ways
     that implementations are known to have
     (see @(see unicode::regular-expression-match-orders)
     and @(see unicode::regular-expression-match-iterations)).
     The functions here are those of the @(':passing') order
     and of the @(':skipping') iteration.")
   (xdoc::p
    "For a pattern in which no repetition repeats a part
     that can match the empty string
     (see @(tsee regex-pattern-repeated-parts-nonempty-p)),
     the functions here returned what the crate returns
     on every text of the comparison with the crate
     (see @(see regex-differential-testing)).
     For the other patterns, they are not always what the crate returns:
     the end of the match that @('find') returns,
     the matches of @('find_iter') and the groups of @('captures')
     can be others, because the crate has an order of the matches
     of such a repetition that is none of the Unicode library
     (see @(see regex-crate)).
     Whether there is a match, and where the first match starts,
     do not depend on the order,
     and @(tsee regex-is-match) and the start of @(tsee regex-find)
     were those of the crate on every text of the comparison,
     for every pattern.")
   (xdoc::h3 "The capture groups")
   (xdoc::p
    "The documentation of the crate says that @('captures_len')
     is the number of the capture groups of the pattern
     and one more for the whole match,
     and that @('capture_names') gives a name or nothing
     for each of them.
     The crate does not count every group:
     see @(tsee regex-pattern-groups)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-unicode-version ()
  :returns (ver unicode::versionp)
  :short "The version of Unicode of the tables of the crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "The crate @('regex') 1.13.2 with @('regex-syntax') 0.8.12
     has the tables of Unicode 16.0.0:
     the files of its tables say so,
     and 16.0 is the newest value of the property @('Age')
     that it accepts in a pattern.
     The functions of this directory take the version as an argument,
     and this is the value for that version of the crate."))
  (unicode::version-v16.0.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp))) ; for the type with naturals

(xdoc::without-xdoc
 (fty::defprod regex-match
   ((start nat)
    (end nat))
   :pred regex-matchp))

(local (in-theory (disable nfix natp)))

(defxdoc regex-match
  :short "Fixtype of the matches that the methods return."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the type @('Match') of the crate without the text:
     the constructor is @('regex-match'), with two fields,
     each a natural number:")
   (xdoc::ul
    (xdoc::li "@('start'): the offset in bytes of the start of the match.")
    (xdoc::li "@('end'): the offset in bytes of its end."))
   (xdoc::p
    "The match is the bytes from the first offset
     up to the second one, which is not one of them.")))

(defxdoc regex-matchp
  :parents (regex-match)
  :short "Recognizer of the values of the type @(tsee regex-match).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defoption regex-match-option
   regex-match
   :pred regex-match-optionp))

(defxdoc regex-match-option
  :short "Fixtype of the matches that the methods return, and @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('Option<Match>'):
     a @(tsee regex-match), or @('nil') for @('None').")))

(defxdoc regex-match-optionp
  :parents (regex-match-option)
  :short "Recognizer of the values of the type @(tsee regex-match-option).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deflist regex-match-list
   :elt-type regex-match
   :true-listp t
   :elementp-of-nil nil
   :pred regex-match-listp))

(defxdoc regex-match-list
  :short "Fixtype of lists of matches that the methods return."
  :long
  (xdoc::topstring
   (xdoc::p
    "The elements are of the type @(tsee regex-match).")))

(defxdoc regex-match-listp
  :parents (regex-match-list)
  :short "Recognizer of the values of the type @(tsee regex-match-list).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deflist regex-match-option-list
   :elt-type regex-match-option
   :true-listp t
   :elementp-of-nil t
   :pred regex-match-option-listp))

(defxdoc regex-match-option-list
  :short "Fixtype of lists of matches and @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The elements are of the type @(tsee regex-match-option).
     This is what @(tsee regex-captures) returns:
     an element for each capture group.")))

(defxdoc regex-match-option-listp
  :parents (regex-match-option-list)
  :short "Recognizer of the values
          of the type @(tsee regex-match-option-list).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deflist regex-capture-name-list
   :elt-type acl2::string-option
   :true-listp t
   :elementp-of-nil t
   :pred regex-capture-name-listp))

(defxdoc regex-capture-name-list
  :short "Fixtype of lists of names of capture groups and @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "An element is a string, the name of a group,
     or @('nil') for a group that has no name.
     This is what @(tsee regex-capture-names) returns.")))

(defxdoc regex-capture-name-listp
  :parents (regex-capture-name-list)
  :short "Recognizer of the values
          of the type @(tsee regex-capture-name-list).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-group
   ((name acl2::string-option)
    (counted bool))
   :pred regex-groupp))

(defxdoc regex-group
  :short "Fixtype of what the methods need to know of a capture group."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-group'), with two fields:")
   (xdoc::ul
    (xdoc::li "@('name'): the name of the group, a string,
               or @('nil') if it has none.")
    (xdoc::li "@('counted'): a boolean that says
               that the group is not inside a repetition of zero times
               (see @(tsee regex-pattern-groups))."))))

(defxdoc regex-groupp
  :parents (regex-group)
  :short "Recognizer of the values of the type @(tsee regex-group).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deflist regex-group-list
   :elt-type regex-group
   :true-listp t
   :elementp-of-nil nil
   :pred regex-group-listp))

(defxdoc regex-group-list
  :short "Fixtype of lists of capture groups."
  :long
  (xdoc::topstring
   (xdoc::p
    "The elements are of the type @(tsee regex-group).")))

(defxdoc regex-group-listp
  :parents (regex-group-list)
  :short "Recognizer of the values of the type @(tsee regex-group-list).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-offset ((position natp) (text unicode::scalar-value-listp))
  :returns (offset natp :rule-classes (:rewrite :type-prescription))
  :short "The offset in bytes of a position of a @('&str')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is a number of scalar values,
     and the offset is the number of bytes
     that the scalar values before it take in UTF-8
     (see @(tsee unicode::code-unit-offset)).
     An offset of this kind is never inside the bytes of a scalar value
     (see @(tsee unicode::code-unit-offset-position))."))
  (unicode::code-unit-offset (unicode::encoding-form-utf-8)
                             position
                             (unicode::scalar-value-list-fix text))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-stretch-match ((start natp)
                             (end natp)
                             (text unicode::scalar-value-listp))
  :returns (match regex-matchp)
  :short "The match that the methods return
          for a stretch of a text between two positions."
  (make-regex-match :start (regex-offset start text)
                    :end (regex-offset end text))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-stretches-matches ((stretches unicode::match-stretch-listp)
                                 (text unicode::scalar-value-listp))
  :returns (matches regex-match-listp)
  :short "The matches that the methods return
          for the stretches of a list."
  (if (endp stretches)
      nil
    (cons (regex-stretch-match (unicode::match-stretch->start (car stretches))
                               (unicode::match-stretch->end (car stretches))
                               text)
          (regex-stretches-matches (cdr stretches) text)))
  :hooks (:fix)

  ///

  (defret len-of-regex-stretches-matches
    (equal (len matches)
           (len stretches))
    :hints (("Goal" :induct t :in-theory (enable len)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-pattern-repeated-parts-nonempty-p ((pattern regex-patternp)
                                                 (ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check that a pattern has a translation in which
          no repetition repeats a part that can match the empty string."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the check of the Unicode library
     on the regular expression of the translation
     (see @(tsee unicode::regular-expression-repeated-parts-nonempty-p)),
     which looks at the form of the repeated parts.
     For a regular expression that passes it,
     the three orders of the Unicode library find the same match.
     For a pattern that passes it,
     the functions of @(see regex-methods) returned
     what the crate returns on every text of the comparison with the crate
     (see @(see regex-differential-testing))."))
  (b* (((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          ver)))
    (and (not erp)
         (unicode::regular-expression-repeated-parts-nonempty-p regex)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-is-match ((pattern regex-patternp)
                        (text unicode::scalar-value-listp)
                        (ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "The method @('is_match'):
          whether a pattern matches somewhere in a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation of the crate says that the method returns true
     if and only if there is a match anywhere in the text.
     This does not depend on the order of the matches."))
  (b* ((text (unicode::scalar-value-list-fix text))
       ((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          ver))
       ((when erp) nil)
       ((mv found & &)
        (unicode::regular-expression-ordered-search
         (unicode::match-order-passing) regex text ver)))
    found)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-find ((pattern regex-patternp)
                    (text unicode::scalar-value-listp)
                    (ver unicode::versionp))
  :returns (match? regex-match-optionp)
  :short "The method @('find'): the first match of a pattern in a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation of the crate says that the method
     searches for the first match and returns it if there is one.
     The first match is the one that starts at the least position.
     Among the matches that start there,
     the crate builds its matcher for the match
     that it calls leftmost-first (its file @('src/builders.rs')),
     which the documentation of @('regex-automata') 0.4.19
     (the type @('MatchKind')) says is the one
     that a backtracking matcher would find,
     where the order of the alternatives as they are written decides.
     Here it is the first match of the @(':passing') order
     of the Unicode library
     (see @(tsee unicode::regular-expression-ordered-search)).
     The result is @('nil') if there is no match.")
   (xdoc::p
    "The theorem says that the result is not @('nil')
     exactly when @(tsee regex-is-match) holds."))
  (b* ((text (unicode::scalar-value-list-fix text))
       ((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          ver))
       ((when erp) nil)
       ((mv found start end)
        (unicode::regular-expression-ordered-search
         (unicode::match-order-passing) regex text ver)))
    (and found
         (regex-stretch-match start end text)))
  :hooks (:fix)

  ///

  (defret regex-find-iff-regex-is-match
    (iff match?
         (regex-is-match pattern text ver))
    :hints (("Goal" :in-theory (enable regex-is-match)))))

;;;;;;;;;;;;;;;;;;;;

(define regex-find-iter ((pattern regex-patternp)
                         (text unicode::scalar-value-listp)
                         (ver unicode::versionp))
  :returns (matches regex-match-listp)
  :short "The method @('find_iter'):
          the matches of a pattern in a text, one after the other."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation of the crate says that the iterator
     gives the successive matches, which do not overlap.
     This is the list of the matches that the iterator gives:
     the first match, then the first match from the end of that one,
     and so on, where an empty match is not given at the position
     at which the match before it ends.
     That is the @(':skipping') iteration of the Unicode library
     (see @(tsee unicode::regular-expression-all-matches)).
     It is what the source of @('regex-automata') 0.4.19 does
     (the type @('Searcher') of its file @('src/util/iter.rs')):
     it searches from the end of the match before,
     and if what it finds is the empty match at that offset,
     it searches again from one byte later.
     The documentation of the crate says of the empty pattern
     that it matches at every offset between two scalar values,
     and at none inside the bytes of one;
     in the source, an empty match inside the bytes of a scalar value
     is passed over (@('src/util/empty.rs')).")
   (xdoc::p
    "The theorem says that the first match of the list
     is that of @(tsee regex-find),
     and that the list is empty if there is none."))
  (b* ((text (unicode::scalar-value-list-fix text))
       ((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          ver))
       ((when erp) nil))
    (regex-stretches-matches
     (unicode::regular-expression-all-matches
      (unicode::match-iteration-skipping)
      (unicode::match-order-passing)
      regex
      text
      ver)
     text))
  :hooks (:fix)

  ///

  (defret car-of-regex-find-iter
    (equal (car matches)
           (regex-find pattern text ver))
    :hints (("Goal"
             :in-theory (enable regex-find
                                regex-stretches-matches
                                unicode::regular-expression-all-matches
                                unicode::regular-expression-next-match
                                unicode::regular-expression-ordered-search)
             :expand ((:free (iteration order regex cps ver)
                       (unicode::regular-expression-matches-from
                        iteration order regex cps 0 nil ver)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-repetition-operator-zero-p
  ((operator regex-repetition-operatorp))
  :returns (yes/no booleanp)
  :short "Check that a repetition operator allows no repetition
          but that of zero times."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are @('{0}') and @('{0,0}')."))
  (regex-repetition-operator-case
   operator
   :exactly (equal operator.count 0)
   :between (equal operator.max 0)
   :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defines regex-pattern-groups
  :short "The capture groups of a pattern,
          in the order of their opening parentheses."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each group is given with its name, if it has one,
     and with whether the crate counts it.
     The crate does not count a group
     that is inside a repetition of zero times, such as @('(a){0}'):
     the method @('captures_len') returns one more
     than the number of the last group that is counted
     (see @(tsee regex-captures-len)),
     and @('capture_names') gives no name for a group that is not counted
     (see @(tsee regex-capture-names)).
     The documentation of the two methods does not say this;
     it is issue 1445 of the repository @('rust-lang/regex'),
     and its cause is in the source of @('regex-syntax') 0.8.12:
     the function @('Hir::repetition') of the file @('src/hir/mod.rs')
     makes such a repetition the empty expression.
     Then @('regex-automata') 0.4.19 records the groups
     that it compiles, and a group with no name
     for each number below that of a group that it compiles
     and that it has not seen
     (the function @('add_capture_start')
     of its file @('src/nfa/thompson/builder.rs')).")
   (xdoc::p
    "The second argument says that the pattern
     is inside a repetition of zero times.
     The theorem says that the groups are as many
     as @(tsee regex-pattern-capture-count) says."))

  (define regex-pattern-groups ((pattern regex-patternp) (zero booleanp))
    :returns (groups regex-group-listp)
    (regex-pattern-case
     pattern
     :concatenation (regex-pattern-list-groups pattern.items zero)
     :alternation (regex-pattern-list-groups pattern.items zero)
     :repetition (regex-pattern-groups
                  pattern.sub
                  (or (regex-repetition-operator-zero-p pattern.operator)
                      (and zero t)))
     :capture (cons (make-regex-group :name nil :counted (not zero))
                    (regex-pattern-groups pattern.sub zero))
     :named-capture (cons (make-regex-group :name pattern.name
                                            :counted (not zero))
                          (regex-pattern-groups pattern.sub zero))
     :group (regex-pattern-groups pattern.sub zero)
     :otherwise nil)
    :measure (regex-pattern-count pattern))

  (define regex-pattern-list-groups ((patterns regex-pattern-listp)
                                     (zero booleanp))
    :returns (groups regex-group-listp)
    :parents (regex-pattern-groups)
    :short "The capture groups of the patterns of a list."
    (if (endp patterns)
        nil
      (append (regex-pattern-groups (car patterns) zero)
              (regex-pattern-list-groups (cdr patterns) zero)))
    :measure (regex-pattern-list-count patterns))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-pattern-groups)

  (fty::deffixequiv-mutual regex-pattern-groups)

  (defthm-regex-pattern-groups-flag
    (defthm len-of-regex-pattern-groups
      (equal (len (regex-pattern-groups pattern zero))
             (regex-pattern-capture-count pattern))
      :flag regex-pattern-groups)
    (defthm len-of-regex-pattern-list-groups
      (equal (len (regex-pattern-list-groups patterns zero))
             (regex-pattern-list-capture-count patterns))
      :flag regex-pattern-list-groups)
    :hints (("Goal"
             :in-theory (enable len)
             :expand ((regex-pattern-groups pattern zero)
                      (regex-pattern-list-groups patterns zero)
                      (regex-pattern-capture-count pattern)
                      (regex-pattern-list-capture-count patterns))))))

;;;;;;;;;;;;;;;;;;;;

(define regex-counted-groups ((groups regex-group-listp))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  :short "The number of the groups of a list
          up to the last one that the crate counts."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is 0 if no group of the list is counted
     (see @(tsee regex-pattern-groups))."))
  (b* (((when (endp groups)) 0)
       (rest (regex-counted-groups (cdr groups))))
    (if (or (< 0 rest)
            (regex-group->counted (car groups)))
        (+ 1 rest)
      0))
  :hooks (:fix)

  ///

  (defret regex-counted-groups-upper-bound
    (<= count (len groups))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable len)))))

;;;;;;;;;;;;;;;;;;;;

(define regex-reported-groups ((pattern regex-patternp))
  :returns (groups regex-group-listp
                   :hints (("Goal" :in-theory (enable nfix))))
  :short "The capture groups of a pattern that the crate reports."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the groups of the pattern up to the last one
     that the crate counts (see @(tsee regex-pattern-groups)):
     the groups after it are all inside repetitions of zero times.
     A group of the result that is not counted is before one that is;
     the crate reports it as a group with no name
     that matches nothing."))
  (b* ((groups (regex-pattern-groups pattern nil)))
    (take (regex-counted-groups groups) groups))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix)

  ///

  (defret len-of-regex-reported-groups
    (equal (len groups)
           (regex-counted-groups (regex-pattern-groups pattern nil)))
    :hints (("Goal" :in-theory (enable nfix))))

  (defret len-of-regex-reported-groups-upper-bound
    (<= (len groups)
        (regex-pattern-capture-count pattern))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable nfix)))))

;;;;;;;;;;;;;;;;;;;;

(define regex-captures-len ((pattern regex-patternp))
  :returns (len posp :rule-classes (:rewrite :type-prescription))
  :short "The method @('captures_len'):
          the number of capture groups that the crate reports
          for a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation of the crate says that this is the number
     of the capture groups, with and without a name,
     and one more for the whole match, which is the group 0.
     It is that number when no group is inside a repetition
     of zero times;
     in general it is one more than the number of the last group
     that is not inside such a repetition
     (see @(tsee regex-reported-groups)):
     2 for @('(b)(a){0}'), and 3 for @('(a){0}(b)').
     The theorem says that it is never more
     than what the documentation says."))
  (+ 1 (len (regex-reported-groups pattern)))
  :hooks (:fix)

  ///

  (defret regex-captures-len-upper-bound
    (<= len (+ 1 (regex-pattern-capture-count pattern)))
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;

(define regex-group-names ((groups regex-group-listp))
  :returns (names regex-capture-name-listp)
  :short "What the crate reports as the names of the groups of a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a group that the crate does not count,
     the result has @('nil'), as for a group that has no name
     (see @(tsee regex-pattern-groups))."))
  (b* (((when (endp groups)) nil)
       ((regex-group group) (car groups)))
    (cons (and group.counted group.name)
          (regex-group-names (cdr groups))))
  :hooks (:fix)

  ///

  (defret len-of-regex-group-names
    (equal (len names)
           (len groups))
    :hints (("Goal" :induct t :in-theory (enable len)))))

;;;;;;;;;;;;;;;;;;;;

(define regex-capture-names ((pattern regex-patternp))
  :returns (names regex-capture-name-listp)
  :short "The method @('capture_names'):
          the names that the crate reports for the capture groups
          of a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation of the crate says that the iterator gives,
     for each capture group in the order of the opening parentheses,
     its name or nothing, and that the first one
     is the group of the whole match, which has no name.
     This is the list of what the iterator gives,
     with @('nil') for nothing.
     It has as many elements as @(tsee regex-captures-len) says,
     and it has @('nil') for a group
     that is inside a repetition of zero times
     (see @(tsee regex-reported-groups)):
     for @('(?<a>x){0}(?<b>y)') it is @('nil'), @('nil') and @('b')."))
  (cons nil (regex-group-names (regex-reported-groups pattern)))
  :hooks (:fix)

  ///

  (defret len-of-regex-capture-names
    (equal (len names)
           (regex-captures-len pattern))
    :hints (("Goal" :in-theory (enable regex-captures-len len)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-group-captures ((index natp)
                              (groups regex-group-listp)
                              (captures unicode::group-capture-listp)
                              (text unicode::scalar-value-listp))
  :returns (matches regex-match-option-listp)
  :short "The matches of the groups of a list, the first of which
          has a number, from the captures of a match."
  :long
  (xdoc::topstring
   (xdoc::p
    "The captures are those of the Unicode library
     (see @(tsee unicode::group-capture-with-index)).
     A group that did not match has @('nil');
     a group inside a repetition of zero times never matches."))
  (b* (((when (endp groups)) nil)
       (capture? (unicode::group-capture-with-index index captures)))
    (cons (and capture?
               (regex-stretch-match (unicode::group-capture->start capture?)
                                    (unicode::group-capture->end capture?)
                                    text))
          (regex-group-captures (+ 1 (lnfix index))
                                (cdr groups)
                                captures
                                text)))
  :hooks (:fix)

  ///

  (defret len-of-regex-group-captures
    (equal (len matches)
           (len groups))
    :hints (("Goal" :induct t :in-theory (enable len)))))

;;;;;;;;;;;;;;;;;;;;

(define regex-captures ((pattern regex-patternp)
                        (text unicode::scalar-value-listp)
                        (ver unicode::versionp))
  :returns (captures regex-match-option-listp)
  :short "The method @('captures'):
          the first match of a pattern in a text,
          with the match of each capture group."
  :long
  (xdoc::topstring
   (xdoc::p
    "The documentation of the crate says that the method
     searches for the first match, and returns it
     with the matches of each capture group, or nothing.
     The result here is @('nil') if there is no match.
     Otherwise it is a list with an element for each group
     that the crate reports (see @(tsee regex-captures-len)):
     the first is the whole match, which is that of @(tsee regex-find),
     and the element at the number of a group
     is the match of that group, or @('nil') if the group did not match.
     These are the captures of the first match
     in the @(':passing') order of the Unicode library
     (see @(tsee unicode::regular-expression-ordered-search-captures))."))
  (b* ((text (unicode::scalar-value-list-fix text))
       ((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          ver))
       ((when erp) nil)
       ((mv found start end captures)
        (unicode::regular-expression-ordered-search-captures
         (unicode::match-order-passing) regex text ver))
       ((unless found) nil))
    (cons (regex-stretch-match start end text)
          (regex-group-captures 1
                                (regex-reported-groups pattern)
                                captures
                                text)))
  :hooks (:fix)

  ///

  (defret len-of-regex-captures
    (implies captures
             (equal (len captures)
                    (regex-captures-len pattern)))
    :hints (("Goal" :in-theory (enable regex-captures-len len))))

  (defret car-of-regex-captures
    (equal (car captures)
           (regex-find pattern text ver))
    :hints (("Goal" :in-theory (enable regex-find)))))
