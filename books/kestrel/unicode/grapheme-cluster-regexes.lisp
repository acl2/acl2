; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "grapheme-clusters")

(include-book "std/basic/two-nats-measure" :dir :system)
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-cluster-regular-expressions
  :parents (grapheme-cluster-boundaries)
  :short "The regular expressions of the grapheme clusters
          [UAX #29, Tables 1b and 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Table 1b] gives each variant of grapheme clusters
     as a regular expression,
     with the definitions of [UAX #29, Table 1c]:
     a legacy grapheme cluster is
     @('crlf | Control | legacy-core legacy-postcore*'),
     and an extended grapheme cluster is
     @('crlf | Control | precore* core postcore*').
     In these definitions,
     a name that starts with a lowercase letter
     is defined in Table 1c,
     and a name that starts with an uppercase letter
     is a value of @('Grapheme_Cluster_Break')
     (see @(see grapheme-cluster-break-property)),
     which stands for the code points with that value.
     Square brackets and @('\\p{...}') give sets of code points,
     in the notation of UnicodeSet:
     @('[X Y]') is the union of @('X') and @('Y'),
     @('[^X Y]') is its complement,
     @('[X - Y]') is the difference of @('X') and @('Y'),
     @('[X & Y]') is their intersection,
     @('\\p{InCB=V}') is the code points
     whose @('Indic_Conjunct_Break') is @('V')
     (see @(see indic-conjunct-break-property)),
     and @('\\p{Extended_Pictographic}') is the code points
     with the property @('Extended_Pictographic')
     (see @(tsee extended-pictographic-p)).
     Table 1b says that, given alternatives @('(X|Y)'),
     the first match is taken.")
   (xdoc::p
    "[UAX #29, Section 6.3] says that such a regular expression
     must be evaluated starting at a known boundary,
     such as the start of the text,
     and that it determines the next boundary;
     the resulting regular expression can be used to generate
     fast, deterministic finite-state machines
     that recognize all the same boundaries as the rules.")
   (xdoc::p
    "We model the sets of code points with @(tsee regex-set),
     the regular expressions with @(tsee regex),
     and their matches with @(tsee regex-match-lengths),
     which gives the lengths of the matches
     at the start of a list of code points,
     in the order in which a backtracking matcher tries them:
     the matches of the first alternative before those of the second one,
     and, for an iteration with @('*'), more iterations before fewer.
     The first match is the first of these.
     @(tsee regex-clusters) gives the clusters of a list of code points
     that a regular expression determines:
     the first match at the start of the list,
     then the first match at the end of that one, and so on.")
   (xdoc::p
    "Table 1c is the same in revisions 45 and 47 of [UAX #29],
     which are for Unicode 16.0.0 and 17.0.0,
     and revision 49, for Unicode 18.0.0, changes it
     as it changes rule GB9c.
     Each definition of Table 1c is a function here,
     of the version of Unicode when it depends on the version:
     see @(tsee legacy-grapheme-cluster-regex)
     and @(tsee extended-grapheme-cluster-regex)
     for the two regular expressions of Table 1b.")
   (xdoc::p
    "In each supported version, for every list of code points,
     the clusters that the two regular expressions determine
     are the legacy and the extended grapheme clusters of the rules
     (see @(tsee legacy-grapheme-clusters) and @(tsee grapheme-clusters)):
     this is proved in @(see grapheme-cluster-regex-equivalence).
     The file @('tests/grapheme-cluster-regexes.lisp')
     runs the two regular expressions
     on every line of the file @('GraphemeBreakTest.txt')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()
  ;; The proofs of the type need induction.
  (local (set-induction-depth-limit 1))
  (fty::deftypes regex-sets
    (fty::deftagsum regex-set
      :short "Fixtype of the sets of code points
              in the regular expressions of the grapheme clusters."
      :long
      (xdoc::topstring
       (xdoc::p
        "These are the sets of code points of [UAX #29, Table 1c],
         in the notation of UnicodeSet:
         the code points with a value of @('Grapheme_Cluster_Break'),
         those with a value of @('Indic_Conjunct_Break'),
         those with the property @('Extended_Pictographic'),
         and the union, intersection, difference and complement of sets.
         See @(tsee regex-set-contains-p)."))
      (:grapheme-cluster-break ((value grapheme-cluster-break)))
      (:indic-conjunct-break ((value indic-conjunct-break)))
      (:extended-pictographic ())
      (:union ((left regex-set) (right regex-set)))
      (:intersection ((left regex-set) (right regex-set)))
      (:difference ((left regex-set) (right regex-set)))
      (:complement ((set regex-set)))
      :pred regex-set-p)))

;;;;;;;;;;;;;;;;;;;;

(define regex-set-contains-p ((set regex-set-p)
                              (cp code-point-p)
                              (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a set of code points of a regular expression
          contains a code point, in a version of Unicode."
  (regex-set-case
   set
   :grapheme-cluster-break (equal (code-point-grapheme-cluster-break cp ver)
                                  set.value)
   :indic-conjunct-break (equal (code-point-indic-conjunct-break cp ver)
                                set.value)
   :extended-pictographic (extended-pictographic-p cp ver)
   :union (or (regex-set-contains-p set.left cp ver)
              (regex-set-contains-p set.right cp ver))
   :intersection (and (regex-set-contains-p set.left cp ver)
                      (regex-set-contains-p set.right cp ver))
   :difference (and (regex-set-contains-p set.left cp ver)
                    (not (regex-set-contains-p set.right cp ver)))
   :complement (not (regex-set-contains-p set.set cp ver)))
  :measure (regex-set-count set)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defmacro regex-set-union* (x y &rest more)
  ;; The union of two or more sets of code points.
  (if (consp more)
      `(regex-set-union ,x (regex-set-union* ,y ,@more))
    `(regex-set-union ,x ,y)))

(fty::deflist grapheme-cluster-break-list
  :short "Fixtype of lists of values of @('Grapheme_Cluster_Break')."
  :elt-type grapheme-cluster-break
  :true-listp t
  :elementp-of-nil nil
  :pred grapheme-cluster-break-listp)

(define regex-set-of-breaks ((values grapheme-cluster-break-listp))
  :guard (consp values)
  :returns (set regex-set-p)
  :short "The set of the code points
          whose @('Grapheme_Cluster_Break') is one of some values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('[X Y ...]') in [UAX #29, Table 1c],
     where @('X'), @('Y'), ... are the values."))
  (if (or (endp values) (endp (cdr values)))
      (regex-set-grapheme-cluster-break (car values))
    (regex-set-union (regex-set-grapheme-cluster-break (car values))
                     (regex-set-of-breaks (cdr values))))
  :verify-guards :after-returns
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()
  ;; The proofs of the type need induction.
  (local (set-induction-depth-limit 1))
  (fty::deftypes regexes
    (fty::deftagsum regex
      :short "Fixtype of the regular expressions of the grapheme clusters."
      :long
      (xdoc::topstring
       (xdoc::p
        "These are the regular expressions of
         [UAX #29, Tables 1b and 1c]:
         the regular expression that matches no code point (@(':empty')),
         one code point of a set (@(':set')),
         a concatenation @('X Y') (@(':concat')),
         a choice @('X | Y') between two alternatives (@(':alt')),
         and an iteration @('X*') (@(':star')).
         An iteration @('X+') is @('X X*'):
         see @(tsee regex-plus).
         See @(tsee regex-match-lengths) for their matches."))
      (:empty ())
      (:set ((set regex-set)))
      (:concat ((left regex) (right regex)))
      (:alt ((left regex) (right regex)))
      (:star ((sub regex)))
      :pred regex-p)))

;;;;;;;;;;;;;;;;;;;;

(define regex-plus ((r regex-p))
  :returns (new-r regex-p)
  :short "The regular expression @('X+'), which is @('X X*')."
  (regex-concat r (regex-star r)))

(defmacro regex-concat* (x y &rest more)
  ;; The concatenation of two or more regular expressions.
  (if (consp more)
      `(regex-concat ,x (regex-concat* ,y ,@more))
    `(regex-concat ,x ,y)))

(defmacro regex-alt* (x y &rest more)
  ;; The choice between two or more alternatives, in order.
  (if (consp more)
      `(regex-alt ,x (regex-alt* ,y ,@more))
    `(regex-alt ,x ,y)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define add-to-each ((n natp) (ns nat-listp))
  :returns (new-ns nat-listp)
  :short "Add a natural number to each of a list of natural numbers."
  (if (endp ns)
      nil
    (cons (+ (lnfix n) (lnfix (car ns)))
          (add-to-each n (cdr ns))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel nat-listp-of-append
  (implies (and (nat-listp x)
                (nat-listp y))
           (nat-listp (append x y)))
  :induct (len x)
  :enable (append nat-listp len))

(defrulel len-of-nthcdr-not-more
  (<= (len (nthcdr n x)) (len x))
  :rule-classes :linear
  :enable (nfix fix))

(defrulel len-of-cdr-less
  (implies (consp x)
           (< (len (cdr x)) (len x)))
  :rule-classes :linear
  :enable len)

(defrulel len-of-nthcdr-less
  (implies (and (< 0 n)
                (<= n (len x))
                (natp n))
           (< (len (nthcdr n x)) (len x)))
  :rule-classes :linear
  :enable (nfix fix))

(defrulel nthcdr-of-code-point-list-fix
  (equal (nthcdr n (code-point-list-fix x))
         (code-point-list-fix (nthcdr n x)))
  :induct (nthcdr n x)
  :enable (nthcdr code-point-list-fix))

(defines regex-match-lengths
  :short "The lengths of the matches of a regular expression
          at the start of a list of code points,
          in the order in which they are tried, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the order in which a backtracking matcher tries the matches,
     so the first one is the match that [UAX #29, Table 1b] takes.
     The regular expression @(':empty') has one match, of length 0.
     A set has a match of length 1
     if the first code point is in the set, and no match otherwise.
     The matches of @('X | Y') are those of @('X'),
     then those of @('Y').
     The matches of @('X Y') are,
     for each match of @('X') in order,
     the matches of @('Y') after it, in order.
     The matches of @('X*') are,
     for each match of @('X') in order that is not empty,
     the matches of @('X*') after it, in order,
     and then the empty match:
     each iteration matches at least one code point."))

  (define regex-match-lengths ((r regex-p)
                               (cps code-point-listp)
                               (ver versionp))
    :returns (lengths nat-listp)
    (regex-case
     r
     :empty (list 0)
     :set (if (and (consp cps)
                   (regex-set-contains-p r.set (car cps) ver))
              (list 1)
            nil)
     :concat (regex-match-lengths-after (regex-match-lengths r.left cps ver)
                                        r.right
                                        cps
                                        ver)
     :alt (append (regex-match-lengths r.left cps ver)
                  (regex-match-lengths r.right cps ver))
     :star (append (regex-star-match-lengths-after
                    (regex-match-lengths r.sub cps ver)
                    r.sub
                    cps
                    ver)
                   (list 0)))
    :measure (acl2::nat-list-measure (list (len cps) (regex-count r) 0)))

  (define regex-match-lengths-after ((ns nat-listp)
                                     (r regex-p)
                                     (cps code-point-listp)
                                     (ver versionp))
    :returns (lengths nat-listp)
    :parents nil
    ;; The lengths of the matches of R after each length in NS,
    ;; in order, counted from the start of CPS.
    (b* (((when (endp ns)) nil)
         (n (lnfix (car ns))))
      (append (add-to-each n (regex-match-lengths r (nthcdr n cps) ver))
              (regex-match-lengths-after (cdr ns) r cps ver)))
    :measure (acl2::nat-list-measure
              (list (len cps) (regex-count r) (+ 1 (len ns)))))

  (define regex-star-match-lengths-after ((ns nat-listp)
                                          (r regex-p)
                                          (cps code-point-listp)
                                          (ver versionp))
    :returns (lengths nat-listp)
    :parents nil
    ;; The lengths of the matches of R* after each length in NS
    ;; that is not 0, in order, counted from the start of CPS.
    (b* (((when (endp ns)) nil)
         (n (lnfix (car ns)))
         ((unless (and (< 0 n)
                       (<= n (len cps))))
          (regex-star-match-lengths-after (cdr ns) r cps ver)))
      (append (add-to-each n (regex-match-lengths (regex-star r)
                                                  (nthcdr n cps)
                                                  ver))
              (regex-star-match-lengths-after (cdr ns) r cps ver)))
    :measure (acl2::nat-list-measure
              (list (len cps) (regex-count r) (+ 1 (len ns)))))

  :hints (("Goal" :in-theory (enable nfix fix)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-match-lengths
    :hints (("Goal" :in-theory (enable natp))))

  (fty::deffixequiv-mutual regex-match-lengths))

;;;;;;;;;;;;;;;;;;;;

(define regex-first-match-length ((r regex-p)
                                  (cps code-point-listp)
                                  (ver versionp))
  :guard (consp cps)
  :returns (n posp :rule-classes (:rewrite :type-prescription))
  :short "The length of the first cluster of a list of code points
          that a regular expression determines, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the length of the first match at the start of the list
     (see @(tsee regex-match-lengths)),
     or 1 if the regular expression has no match there
     or if its first match is empty."))
  (b* ((lengths (regex-match-lengths r cps ver))
       (n (if (consp lengths) (lnfix (car lengths)) 0)))
    (if (and (< 0 n)
             (<= n (len cps)))
        n
      1))
  :hooks (:fix)
  ///
  (defret regex-first-match-length-upper-bound
    (implies (consp cps)
             (<= n (len cps)))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable len)))))

;;;;;;;;;;;;;;;;;;;;

(define regex-clusters ((r regex-p) (cps code-point-listp) (ver versionp))
  :returns (clusters code-point-list-listp)
  :short "The clusters of a list of code points
          that a regular expression determines, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first cluster is the first match at the start of the list
     (see @(tsee regex-match-lengths)),
     and the other clusters are those of the rest of the list.
     If the regular expression has no match at the start of the list,
     or its first match is empty,
     the first code point is a cluster by itself
     (see @(tsee regex-first-match-length)).
     This does not happen with the regular expressions
     of [UAX #29, Table 1b]
     (see @(see grapheme-cluster-regular-expressions)),
     which match a code point of every kind
     and have no empty match."))
  (b* (((when (endp cps)) nil)
       (n (regex-first-match-length r cps ver)))
    (cons (code-point-list-fix (take n cps))
          (regex-clusters r (nthcdr n cps) ver)))
  :measure (len cps)
  :hints (("Goal" :in-theory (e/d (o-p o-finp o< posp)
                                  (acl2::len-of-nthcdr))))
  :verify-guards nil
  :hooks (:fix)
  ///
  (verify-guards regex-clusters
    :hints (("Goal" :in-theory (enable natp posp nfix)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The definitions of [UAX #29, Table 1c].

(define regex-of-breaks ((values grapheme-cluster-break-listp))
  :guard (consp values)
  :returns (r regex-p)
  :short "The regular expression of one code point
          whose @('Grapheme_Cluster_Break') is one of some values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('X') in [UAX #29, Table 1c]
     for one value @('X'),
     and @('[X Y ...]') for the values @('X'), @('Y'), ...;
     see @(tsee regex-set-of-breaks)."))
  (regex-set (regex-set-of-breaks values))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define crlf-regex ()
  :returns (r regex-p)
  :short "The regular expression @('crlf') [UAX #29, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('CR LF | CR | LF'):
     a carriage return followed by a line feed,
     a carriage return, or a line feed."))
  (b* ((cr (regex-of-breaks (list (grapheme-cluster-break-cr))))
       (lf (regex-of-breaks (list (grapheme-cluster-break-lf)))))
    (regex-alt* (regex-concat cr lf) cr lf)))

;;;;;;;;;;;;;;;;;;;;

(define hangul-syllable-regex ()
  :returns (r regex-p)
  :short "The regular expression @('hangul-syllable') [UAX #29, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('L* (V+ | LV V* | LVT) T* | L+ | T+'),
     where @('L'), @('V') and @('T') are
     the leading consonants, vowels and trailing consonants
     of the conjoining jamo,
     and @('LV') and @('LVT') are the Hangul syllables
     without and with a trailing consonant."))
  (b* ((l (regex-of-breaks (list (grapheme-cluster-break-l))))
       (v (regex-of-breaks (list (grapheme-cluster-break-v))))
       (tt (regex-of-breaks (list (grapheme-cluster-break-t))))
       (lv (regex-of-breaks (list (grapheme-cluster-break-lv))))
       (lvt (regex-of-breaks (list (grapheme-cluster-break-lvt)))))
    (regex-alt* (regex-concat* (regex-star l)
                               (regex-alt* (regex-plus v)
                                           (regex-concat lv (regex-star v))
                                           lvt)
                               (regex-star tt))
                (regex-plus l)
                (regex-plus tt))))

;;;;;;;;;;;;;;;;;;;;

(define ri-sequence-regex ()
  :returns (r regex-p)
  :short "The regular expression @('RI-Sequence') [UAX #29, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('RI RI'): two regional indicators."))
  (b* ((ri (regex-of-breaks
             (list (grapheme-cluster-break-regional-indicator)))))
    (regex-concat ri ri)))

;;;;;;;;;;;;;;;;;;;;

(define xpicto-sequence-regex ()
  :returns (r regex-p)
  :short "The regular expression @('xpicto-sequence') [UAX #29, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('\\p{Extended_Pictographic} (Extend* ZWJ
     \\p{Extended_Pictographic})*'),
     where @('ZWJ') is the zero width joiner."))
  (b* ((pictographic (regex-set (regex-set-extended-pictographic)))
       (extend (regex-of-breaks (list (grapheme-cluster-break-extend))))
       (zwj (regex-of-breaks (list (grapheme-cluster-break-zwj)))))
    (regex-concat pictographic
                  (regex-star (regex-concat* (regex-star extend)
                                             zwj
                                             pictographic)))))

;;;;;;;;;;;;;;;;;;;;

(define conjunct-cluster-regex ()
  :returns (r regex-p)
  :short "The regular expression @('conjunctCluster')
          [UAX #29, revisions 45 and 47, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('\\p{InCB=Consonant} ([\\p{InCB=Extend} \\p{InCB=Linker}]*
     \\p{InCB=Linker} [\\p{InCB=Extend} \\p{InCB=Linker}]*
     \\p{InCB=Consonant})+'),
     where InCB is @('Indic_Conjunct_Break').
     It is in Table 1c in Unicode 16.0.0 and 17.0.0."))
  (b* ((consonant (regex-set (regex-set-indic-conjunct-break
                              (indic-conjunct-break-consonant))))
       (linker (regex-set (regex-set-indic-conjunct-break
                           (indic-conjunct-break-linker))))
       (extend-or-linker
        (regex-set (regex-set-union
                    (regex-set-indic-conjunct-break
                     (indic-conjunct-break-extend))
                    (regex-set-indic-conjunct-break
                     (indic-conjunct-break-linker))))))
    (regex-concat consonant
                  (regex-plus (regex-concat* (regex-star extend-or-linker)
                                             linker
                                             (regex-star extend-or-linker)
                                             consonant)))))

;;;;;;;;;;;;;;;;;;;;

(define core-linker-conjunct-regex ()
  :returns (r regex-p)
  :short "The regular expression @('core-linker-conjunct')
          [UAX #29, revision 49, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('[\\p{InCB=Linker} - Extend] \\p{InCB=Extend}*
     \\p{InCB=Consonant}'),
     where InCB is @('Indic_Conjunct_Break'):
     a linker whose @('Grapheme_Cluster_Break') is not @('Extend'),
     with a consonant after it.
     It is in Table 1c in Unicode 18.0.0."))
  (regex-concat* (regex-set (regex-set-difference
                             (regex-set-indic-conjunct-break
                              (indic-conjunct-break-linker))
                             (regex-set-of-breaks
                              (list (grapheme-cluster-break-extend)))))
                 (regex-star (regex-set (regex-set-indic-conjunct-break
                                         (indic-conjunct-break-extend))))
                 (regex-set (regex-set-indic-conjunct-break
                             (indic-conjunct-break-consonant)))))

;;;;;;;;;;;;;;;;;;;;

(define conjunct-extension-regex ()
  :returns (r regex-p)
  :short "The regular expression @('conjunct-extension')
          [UAX #29, revision 49, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('[\\p{InCB=Linker} & Extend] \\p{InCB=Extend}*
     \\p{InCB=Consonant}'),
     where InCB is @('Indic_Conjunct_Break'):
     a linker whose @('Grapheme_Cluster_Break') is @('Extend'),
     with a consonant after it.
     It is in Table 1c in Unicode 18.0.0."))
  (regex-concat* (regex-set (regex-set-intersection
                             (regex-set-indic-conjunct-break
                              (indic-conjunct-break-linker))
                             (regex-set-of-breaks
                              (list (grapheme-cluster-break-extend)))))
                 (regex-star (regex-set (regex-set-indic-conjunct-break
                                         (indic-conjunct-break-extend))))
                 (regex-set (regex-set-indic-conjunct-break
                             (indic-conjunct-break-consonant)))))

;;;;;;;;;;;;;;;;;;;;

(define legacy-postcore-regex ()
  :returns (r regex-p)
  :short "The regular expression @('legacy-postcore') [UAX #29, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('[Extend ZWJ]')."))
  (regex-of-breaks (list (grapheme-cluster-break-extend)
                         (grapheme-cluster-break-zwj))))

;;;;;;;;;;;;;;;;;;;;

(define legacy-core-regex ((ver versionp))
  :returns (r regex-p)
  :short "The regular expression @('legacy-core') [UAX #29, Table 1c],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "In Unicode 16.0.0 and 17.0.0, it is
     @('hangul-syllable | RI-Sequence | xpicto-sequence | [^Control CR LF]').
     In Unicode 18.0.0, it is
     @('hangul-syllable | RI-Sequence | xpicto-sequence
     | [^Control CR LF Extend ZWJ] | legacy-postcore')."))
  (b* ((common (regex-alt* (hangul-syllable-regex)
                           (ri-sequence-regex)
                           (xpicto-sequence-regex))))
    (version-case
     ver
     :v16.0.0 (regex-alt common
                         (regex-set
                          (regex-set-complement
                           (regex-set-of-breaks
                            (list (grapheme-cluster-break-control)
                                  (grapheme-cluster-break-cr)
                                  (grapheme-cluster-break-lf))))))
     :v17.0.0 (regex-alt common
                         (regex-set
                          (regex-set-complement
                           (regex-set-of-breaks
                            (list (grapheme-cluster-break-control)
                                  (grapheme-cluster-break-cr)
                                  (grapheme-cluster-break-lf))))))
     :v18.0.0 (regex-alt* common
                          (regex-set
                           (regex-set-complement
                            (regex-set-of-breaks
                             (list (grapheme-cluster-break-control)
                                   (grapheme-cluster-break-cr)
                                   (grapheme-cluster-break-lf)
                                   (grapheme-cluster-break-extend)
                                   (grapheme-cluster-break-zwj)))))
                          (legacy-postcore-regex))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define precore-regex ()
  :returns (r regex-p)
  :short "The regular expression @('precore') [UAX #29, Table 1c]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('Prepend')."))
  (regex-of-breaks (list (grapheme-cluster-break-prepend))))

;;;;;;;;;;;;;;;;;;;;

(define postcore-regex ((ver versionp))
  :returns (r regex-p)
  :short "The regular expression @('postcore') [UAX #29, Table 1c],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "In Unicode 16.0.0 and 17.0.0, it is @('[Extend ZWJ SpacingMark]').
     In Unicode 18.0.0, it is
     @('conjunct-extension | [Extend ZWJ SpacingMark]')."))
  (b* ((marks (regex-of-breaks (list (grapheme-cluster-break-extend)
                                     (grapheme-cluster-break-zwj)
                                     (grapheme-cluster-break-spacing-mark)))))
    (version-case
     ver
     :v16.0.0 marks
     :v17.0.0 marks
     :v18.0.0 (regex-alt (conjunct-extension-regex) marks)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define core-regex ((ver versionp))
  :returns (r regex-p)
  :short "The regular expression @('core') [UAX #29, Table 1c],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "In Unicode 16.0.0 and 17.0.0, it is
     @('hangul-syllable | RI-Sequence | xpicto-sequence | conjunctCluster
     | [^Control CR LF]').
     In Unicode 18.0.0, it is
     @('hangul-syllable | RI-Sequence | xpicto-sequence
     | core-linker-conjunct
     | [^Control CR LF Extend ZWJ SpacingMark] | postcore')."))
  (b* ((common (regex-alt* (hangul-syllable-regex)
                           (ri-sequence-regex)
                           (xpicto-sequence-regex)))
       (other (regex-set
               (regex-set-complement
                (regex-set-of-breaks
                 (list (grapheme-cluster-break-control)
                       (grapheme-cluster-break-cr)
                       (grapheme-cluster-break-lf)))))))
    (version-case
     ver
     :v16.0.0 (regex-alt* common (conjunct-cluster-regex) other)
     :v17.0.0 (regex-alt* common (conjunct-cluster-regex) other)
     :v18.0.0 (regex-alt* common
                          (core-linker-conjunct-regex)
                          (regex-set
                           (regex-set-complement
                            (regex-set-of-breaks
                             (list (grapheme-cluster-break-control)
                                   (grapheme-cluster-break-cr)
                                   (grapheme-cluster-break-lf)
                                   (grapheme-cluster-break-extend)
                                   (grapheme-cluster-break-zwj)
                                   (grapheme-cluster-break-spacing-mark)))))
                          (postcore-regex ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The regular expressions of [UAX #29, Table 1b].

(define legacy-grapheme-cluster-regex ((ver versionp))
  :returns (r regex-p)
  :short "The regular expression of the legacy grapheme clusters
          [UAX #29, Table 1b], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('crlf | Control | legacy-core legacy-postcore*'):
     see @(tsee crlf-regex), @(tsee legacy-core-regex)
     and @(tsee legacy-postcore-regex)."))
  (regex-alt* (crlf-regex)
              (regex-of-breaks (list (grapheme-cluster-break-control)))
              (regex-concat (legacy-core-regex ver)
                            (regex-star (legacy-postcore-regex))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define extended-grapheme-cluster-regex ((ver versionp))
  :returns (r regex-p)
  :short "The regular expression of the extended grapheme clusters
          [UAX #29, Table 1b], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('crlf | Control | precore* core postcore*'):
     see @(tsee crlf-regex), @(tsee precore-regex), @(tsee core-regex)
     and @(tsee postcore-regex)."))
  (regex-alt* (crlf-regex)
              (regex-of-breaks (list (grapheme-cluster-break-control)))
              (regex-concat* (regex-star (precore-regex))
                             (core-regex ver)
                             (regex-star (postcore-regex ver))))
  :hooks (:fix))
