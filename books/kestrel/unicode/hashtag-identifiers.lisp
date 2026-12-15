; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "identifier-syntax")
(include-book "xid")
(include-book "emoji")
(include-book "general-category")
(include-book "normalization")
(include-book "nfkc-case-folding")
(include-book "range-operations")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ hashtag-identifiers
  :parents (unicode)
  :short "The hashtag identifiers of [UAX #31, Section 6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A hashtag is a number sign followed by a string of characters,
     as in @('#emoji').
     [UAX #31, UAX31-D2] gives the hashtag identifiers
     the syntax of the other identifiers
     (see @(see identifier-syntax)),
     and [UAX #31, UAX31-R8-1] gives the lexical classes:")
   (xdoc::ul
    (xdoc::li
     "@('Start') is U+0023 NUMBER SIGN and its two compatibility equivalents,
      U+FE5F SMALL NUMBER SIGN and U+FF03 FULLWIDTH NUMBER SIGN.")
    (xdoc::li
     "@('Continue') is the code points that have
      @('XID_Continue'), @('Extended_Pictographic') or @('Emoji_Component'),
      and U+005F LOW LINE, U+002D HYPHEN-MINUS and U+002B PLUS SIGN,
      without the three code points of @('Start').")
    (xdoc::li
     "@('Medial') is empty."))
   (xdoc::p
    "See @(tsee hashtag-identifier-classes)
     and @(tsee hashtag-identifier-p).
     A language can use a profile of these classes
     [UAX #31, UAX31-R8-2], with @(tsee identifier-classes-add)
     and @(tsee identifier-classes-remove).")
   (xdoc::p
    "[UAX #31, Section 6] also says how a hashtag is found in running text:
     it is recognized only where no character of @('Continue')
     comes before the character of @('Start').
     That is not modeled here.
     It says that hashtags should be compared
     after they are converted with the operation toNFKC_Casefold:
     see @(tsee hashtag-identifiers-match-p).")
   (xdoc::p
    "The hashtag identifiers of a version of Unicode
     are not all hashtag identifiers of the later versions:
     see @(see hashtag-identifiers-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define hashtag-start-ranges ()
  :returns (ranges range-listp)
  :short "The code points that start a hashtag identifier
          [UAX #31, UAX31-R8-1], as a list of ranges."
  (list (range #x0023 #x0023)   ; NUMBER SIGN
        (range #xFE5F #xFE5F)   ; SMALL NUMBER SIGN
        (range #xFF03 #xFF03))  ; FULLWIDTH NUMBER SIGN

  ///

  (in-theory (disable (:e hashtag-start-ranges))))

;;;;;;;;;;;;;;;;;;;;

(define hashtag-identifier-classes ((ver versionp))
  :returns (classes identifier-classes-p)
  :short "The lexical classes of the hashtag identifiers
          [UAX #31, UAX31-R8-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see hashtag-identifiers) for the three classes.
     The code points of @('Start') are taken out of @('Continue'),
     and one of them is in what @('Continue') is made of:
     U+0023 NUMBER SIGN has @('Emoji_Component')
     (see the theorem @('emoji-component-p-of-number-sign')).
     So a hashtag identifier has one number sign, at its start."))
  (make-identifier-classes
   :start (hashtag-start-ranges)
   :continue (ranges-difference
              (ranges-union
               (xid-continue-ranges ver)
               (ranges-union
                (extended-pictographic-ranges ver)
                (ranges-union
                 (emoji-component-ranges ver)
                 (list (range #x005F #x005F)     ; LOW LINE
                       (range #x002D #x002D)     ; HYPHEN-MINUS
                       (range #x002B #x002B))))) ; PLUS SIGN
              (hashtag-start-ranges))
   :medial nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define hashtag-identifier-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is a hashtag identifier
          [UAX #31, UAX31-D2, UAX31-R8-1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is one if it has the identifier syntax
     for the classes of @(tsee hashtag-identifier-classes).
     The syntax asks for nothing after the first code point,
     so a number sign alone is a hashtag identifier."))
  (identifier-syntax-p cps (hashtag-identifier-classes ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define hashtag-identifiers-match-p ((x code-point-listp)
                                     (y code-point-listp)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two hashtag identifiers match,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 6] says that the comparison
     should be done after converting to the format that it calls NFKC_CF,
     which is the result of the operation toNFKC_Casefold
     (see @(tsee to-nfkc-casefold)).
     It gives the example of two spellings of a name,
     one in capital letters, that should match:
     see @(see hashtag-identifier-examples).
     The function does not ask that its arguments be hashtag identifiers."))
  (equal (to-nfkc-casefold x ver)
         (to-nfkc-casefold y ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection hashtag-start-theorems
  :short "The three code points that start a hashtag identifier
          are the number sign and its compatibility equivalents."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, UAX31-R8-1] says so of the three.
     The theorem here is that they are exactly the code points
     whose Normalization Form KD is the number sign alone.
     It is checked on every code point, for each version.")
   (xdoc::p
    "U+0023 NUMBER SIGN has @('Emoji_Component'),
     and it does not have
     @('XID_Continue') or @('Extended_Pictographic').
     The two other code points have none of the three properties."))

  (local
   (define number-sign-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (equal (nfkd (list cp) ver) (list #x0023))
            (code-point-in-ranges-p cp (hashtag-start-ranges)))
     :hooks nil))

  (local
   (std::deflist number-sign-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (number-sign-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel number-sign-ok-listp-of-all-code-points
    (number-sign-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points)
             (:e hashtag-start-ranges))
    :disable number-sign-ok-listp-of-cons)

  (defruled hashtag-start-in-terms-of-nfkd
    (equal (code-point-in-ranges-p cp (hashtag-start-ranges))
           (equal (nfkd (list cp) ver) (list #x0023)))
    :enable number-sign-ok
    :use (:instance number-sign-ok-when-member-equal-of-number-sign-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defrulel emoji-component-p-of-number-sign-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (emoji-component-p #x0023 ver)
           (not (xid-continue-p #x0023 ver))
           (not (extended-pictographic-p #x0023 ver))
           (not (emoji-component-p #xFE5F ver))
           (not (xid-continue-p #xFE5F ver))
           (not (extended-pictographic-p #xFE5F ver))
           (not (emoji-component-p #xFF03 ver))
           (not (xid-continue-p #xFF03 ver))
           (not (extended-pictographic-p #xFF03 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule emoji-component-p-of-number-sign
    (and (emoji-component-p #x0023 ver)
         (not (xid-continue-p #x0023 ver))
         (not (extended-pictographic-p #x0023 ver))
         (not (emoji-component-p #xFE5F ver))
         (not (xid-continue-p #xFE5F ver))
         (not (extended-pictographic-p #xFE5F ver))
         (not (emoji-component-p #xFF03 ver))
         (not (xid-continue-p #xFF03 ver))
         (not (extended-pictographic-p #xFF03 ver)))
    :rule-classes nil
    :use emoji-component-p-of-number-sign-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection hashtag-identifiers-across-versions
  :short "A hashtag identifier of a version of Unicode
          is not always one of a later version."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Continue') of the hashtag identifiers
     has the code points of @('Extended_Pictographic'),
     and that property lost code points
     in Unicode 17.0.0 and again in Unicode 18.0.0.
     For example, U+2605 BLACK STAR has it in Unicode 16.0.0
     and not in the two later versions.
     So a number sign followed by U+2605
     is a hashtag identifier in Unicode 16.0.0 only.
     689 code points are in @('Continue') in Unicode 16.0.0
     and not in Unicode 17.0.0,
     and 18 are in it in Unicode 17.0.0 and not in Unicode 18.0.0.")
   (xdoc::p
    "[UAX #31, Section 6] says that a language
     that needs its hashtag identifiers to be stable
     can keep the code points of the earlier versions,
     as [UAX #31, Section 2.5] describes for the other identifiers."))

  (defrule hashtag-identifier-p-of-black-star-example
    (and (assigned-p #x2605 (version-v16.0.0))
         (hashtag-identifier-p '(#x0023 #x2605) (version-v16.0.0))
         (not (hashtag-identifier-p '(#x0023 #x2605) (version-v17.0.0)))
         (not (hashtag-identifier-p '(#x0023 #x2605) (version-v18.0.0))))
    :rule-classes nil
    :enable ((:e hashtag-start-ranges)))

  (defrule hashtag-continue-lost-sizes
    (b* ((continue16 (identifier-classes->continue
                      (hashtag-identifier-classes (version-v16.0.0))))
         (continue17 (identifier-classes->continue
                      (hashtag-identifier-classes (version-v17.0.0))))
         (continue18 (identifier-classes->continue
                      (hashtag-identifier-classes (version-v18.0.0)))))
      (and (equal (range-list-size (ranges-difference continue16 continue17))
                  689)
           (equal (range-list-size (ranges-difference continue17 continue18))
                  18)))
    :rule-classes nil
    :enable ((:e hashtag-start-ranges))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection hashtag-identifier-examples
  :short "Examples of hashtag identifiers and of their comparison."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "@('#emoji'), @('#a-b'), @('#a+b') and @('#1') are hashtag identifiers,
      and so are a number sign followed by U+1F600 GRINNING FACE
      and a number sign alone.
      U+FF03 FULLWIDTH NUMBER SIGN followed by @('a') is one.")
    (xdoc::li
     "@('emoji'), @('##'), @('#a#') and @('#a b') are not.")
    (xdoc::li
     "@('#M&ouml;tleyCr&uuml;e') and @('#M&Ouml;TLEYCR&Uuml;E') match;
      this is the example of [UAX #31, Section 6].
      Both match the spelling that starts with
      U+FF03 FULLWIDTH NUMBER SIGN
      and whose letters with diaeresis are written
      as a letter followed by U+0308 COMBINING DIAERESIS.
      @('#a') and @('#b') do not match.")))

  (defrulel hashtag-identifier-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (motley '(#x0023 #x004D #x00F6 #x0074 #x006C #x0065 #x0079
                   #x0043 #x0072 #x00FC #x0065))
         (motley-upper '(#x0023 #x004D #x00D6 #x0054 #x004C #x0045 #x0059
                         #x0043 #x0052 #x00DC #x0045))
         (motley-wide '(#xFF03 #x004D #x006F #x0308 #x0074 #x006C #x0065
                        #x0079 #x0043 #x0072 #x0075 #x0308 #x0065)))
      (and (hashtag-identifier-p '(#x0023 #x0065 #x006D #x006F #x006A #x0069)
                                 ver)
           (hashtag-identifier-p '(#x0023 #x0061 #x002D #x0062) ver)
           (hashtag-identifier-p '(#x0023 #x0061 #x002B #x0062) ver)
           (hashtag-identifier-p '(#x0023 #x0031) ver)
           (hashtag-identifier-p '(#x0023 #x1F600) ver)
           (hashtag-identifier-p '(#x0023) ver)
           (hashtag-identifier-p '(#xFF03 #x0061) ver)
           (not (hashtag-identifier-p '(#x0065 #x006D #x006F #x006A #x0069)
                                      ver))
           (not (hashtag-identifier-p '(#x0023 #x0023) ver))
           (not (hashtag-identifier-p '(#x0023 #x0061 #x0023) ver))
           (not (hashtag-identifier-p '(#x0023 #x0061 #x0020 #x0062) ver))
           (hashtag-identifiers-match-p motley motley-upper ver)
           (hashtag-identifiers-match-p motley motley-wide ver)
           (hashtag-identifier-p motley ver)
           (hashtag-identifier-p motley-upper ver)
           (hashtag-identifier-p motley-wide ver)
           (not (hashtag-identifiers-match-p '(#x0023 #x0061)
                                             '(#x0023 #x0062)
                                             ver))))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             (:e hashtag-start-ranges)))

  (defrule hashtag-identifier-examples
    (b* ((motley '(#x0023 #x004D #x00F6 #x0074 #x006C #x0065 #x0079
                   #x0043 #x0072 #x00FC #x0065))
         (motley-upper '(#x0023 #x004D #x00D6 #x0054 #x004C #x0045 #x0059
                         #x0043 #x0052 #x00DC #x0045))
         (motley-wide '(#xFF03 #x004D #x006F #x0308 #x0074 #x006C #x0065
                        #x0079 #x0043 #x0072 #x0075 #x0308 #x0065)))
      (and (hashtag-identifier-p '(#x0023 #x0065 #x006D #x006F #x006A #x0069)
                                 ver)
           (hashtag-identifier-p '(#x0023 #x0061 #x002D #x0062) ver)
           (hashtag-identifier-p '(#x0023 #x0061 #x002B #x0062) ver)
           (hashtag-identifier-p '(#x0023 #x0031) ver)
           (hashtag-identifier-p '(#x0023 #x1F600) ver)
           (hashtag-identifier-p '(#x0023) ver)
           (hashtag-identifier-p '(#xFF03 #x0061) ver)
           (not (hashtag-identifier-p '(#x0065 #x006D #x006F #x006A #x0069)
                                      ver))
           (not (hashtag-identifier-p '(#x0023 #x0023) ver))
           (not (hashtag-identifier-p '(#x0023 #x0061 #x0023) ver))
           (not (hashtag-identifier-p '(#x0023 #x0061 #x0020 #x0062) ver))
           (hashtag-identifiers-match-p motley motley-upper ver)
           (hashtag-identifiers-match-p motley motley-wide ver)
           (hashtag-identifier-p motley ver)
           (hashtag-identifier-p motley-upper ver)
           (hashtag-identifier-p motley-wide ver)
           (not (hashtag-identifiers-match-p '(#x0023 #x0061)
                                             '(#x0023 #x0062)
                                             ver))))
    :rule-classes nil
    :use hashtag-identifier-examples-at-version-fix))
