; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "versions")
(include-book "ranges")
(include-book "range-trees")
(include-book "range-operations")
(include-book "general-category")

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")
(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-extend
  :parents (unicode)
  :short "The @('Grapheme_Extend') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters with this property
     extend the character before them in a grapheme cluster:
     the nonspacing marks, the enclosing marks,
     and the characters with the @('Other_Grapheme_Extend') property,
     which are a few spacing marks, format characters and others
     that are needed so that canonically equivalent texts
     have the same grapheme clusters.
     The @('Grapheme_Cluster_Break') value @('Extend')
     is derived from this property:
     see @(see grapheme-cluster-break-property).")
   (xdoc::p
    "@('Grapheme_Extend') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version,
     and @('Other_Grapheme_Extend') from the file @('PropList.txt').
     That file says that the property is
     the union of the @('General_Category') values
     @('Me') (@('Enclosing_Mark')) and @('Mn') (@('Nonspacing_Mark'))
     and of @('Other_Grapheme_Extend');
     a theorem here checks it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define grapheme-extend-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Grapheme_Extend') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *grapheme-extend-v16.0.0*
                :v17.0.0 *grapheme-extend-v17.0.0*
                :v18.0.0 *grapheme-extend-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree grapheme-extend-tree
  :ranges (grapheme-extend-ranges ver)
  :enable (grapheme-extend-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Grapheme_Extend') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define grapheme-extend-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Grapheme_Extend') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (grapheme-extend-ranges ver))
       :exec (code-point-in-range-tree-p cp (grapheme-extend-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define other-grapheme-extend-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Other_Grapheme_Extend') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *other-grapheme-extend-v16.0.0*
                :v17.0.0 *other-grapheme-extend-v17.0.0*
                :v18.0.0 *other-grapheme-extend-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define other-grapheme-extend-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Other_Grapheme_Extend') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property is one of those
     from which @('Grapheme_Extend') is derived:
     see @(see grapheme-extend)."))
  (code-point-in-ranges-p cp (other-grapheme-extend-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-extend-derivation
  :short "@('Grapheme_Extend') is the union of
          @('Me'), @('Mn') and @('Other_Grapheme_Extend')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the derivation that the file @('DerivedCoreProperties.txt')
     states for the property.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of the two values of @('General_Category')
     and of the ranges of @('Other_Grapheme_Extend')."))

  (defrulel grapheme-extend-ranges-in-terms-of-other-properties
    (equal (grapheme-extend-ranges ver)
           (ranges-union
            (ranges-union
             (general-category-ranges (general-category-enclosing-mark) ver)
             (general-category-ranges (general-category-nonspacing-mark) ver))
            (other-grapheme-extend-ranges ver)))
    :enable (grapheme-extend-ranges
             other-grapheme-extend-ranges
             general-category-ranges
             general-category-runs))

  (defruled grapheme-extend-p-in-terms-of-other-properties
    (equal (grapheme-extend-p cp ver)
           (or (equal (code-point-general-category cp ver)
                      (general-category-enclosing-mark))
               (equal (code-point-general-category cp ver)
                      (general-category-nonspacing-mark))
               (other-grapheme-extend-p cp ver)))
    :enable (grapheme-extend-p
             other-grapheme-extend-p
             code-point-in-general-category-ranges)
    :disable ((:e general-category-enclosing-mark)
              (:e general-category-nonspacing-mark))))
