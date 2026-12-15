; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "idna-status-tables")
(include-book "nfkc-case-folding")
(include-book "bidi-controls")

(include-book "data/v16.0.0/idna-mapping-table")
(include-book "data/v17.0.0/idna-mapping-table")
(include-book "data/v18.0.0/idna-mapping-table")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ idna-mapping-table
  :parents (idna)
  :short "The IDNA Mapping Table of [UTS #46, Section 5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each code point, the table gives a Status:
     @('valid'), @('ignored'), @('mapped'), @('deviation')
     or @('disallowed') (see @(see idna-status-tables)).
     For a code point whose Status is @('mapped') or @('deviation'),
     it also gives a Mapping, a sequence of code points,
     which may be empty.
     The processing of [UTS #46, Section 4]
     replaces a code point by its Mapping or not
     according to its Status (see @(see idna-processing)).")
   (xdoc::p
    "The table of each supported version
     is the file @('IdnaMappingTable.txt') of that version of [UTS #46],
     of which the generated books under @('data/') have
     the Status of every code point, as a list of runs.
     The fourth field of the file, the IDNA2008 Status,
     is not normative and is left out.
     [UTS #46, Section 6] says how the table is derived,
     and its first step defines the base mapping of the code points
     (see @(tsee idna-base-mapping)).
     The Mapping of each code point whose Status
     is @('mapped') or @('deviation') is its base mapping:
     the generator of the data books checks that on the file
     of each supported version, and the library computes the Mapping
     from the base mapping instead of keeping a copy of it,
     which would repeat @('NFKC_Casefold')
     (see @(tsee code-point-idna-mapping)).")
   (xdoc::p
    "[UTS #46, Section 5] says that the table of a version
     is backward compatible with the tables of the versions before it:
     only the code points whose Status is @('disallowed')
     may change Status or Mapping,
     with one exception, made in Unicode 15.1,
     which is before the supported versions.
     That is proved for the supported versions:
     see @(see idna-mapping-table-stability)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define idna-status-runs ((ver versionp))
  :returns (runs idna-status-run-listp)
  :short "The Status of every code point in the IDNA Mapping Table,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *idna-status-v16.0.0*
                :v17.0.0 *idna-status-v17.0.0*
                :v18.0.0 *idna-status-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule idna-status-runs-cover-all-code-points
    (idna-status-run-list-covers-p
     0 #x10FFFF (idna-status-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree idna-status-tree
  :runs (idna-status-runs ver)
  :runs-name idna-status
  :enable (idna-status-runs)
  :short "The search tree of the runs of the Status
          of the IDNA Mapping Table, in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define code-point-idna-status ((cp code-point-p) (ver versionp))
  :returns (status idna-status-p)
  :short "The Status of a code point in the IDNA Mapping Table,
          in a version of Unicode."
  (mbe :logic (idna-status-run-list-lookup
               cp (idna-status-runs ver))
       :exec (idna-status-range-tree-lookup
              cp (idna-status-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-base-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-listp)
  :short "The base mapping of a code point [UTS #46, Section 6, Step 1],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first step of the derivation of the IDNA Mapping Table
     maps the label separators U+FF0E FULLWIDTH FULL STOP,
     U+3002 IDEOGRAPHIC FULL STOP
     and U+FF61 HALFWIDTH IDEOGRAPHIC FULL STOP
     to U+002E FULL STOP,
     each code point that has the property @('Bidi_Control') to itself,
     U+1E9E LATIN CAPITAL LETTER SHARP S
     to U+00DF LATIN SMALL LETTER SHARP S,
     and each other code point to its @('NFKC_Casefold') mapping
     (see @(tsee nfkc-casefold))."))
  (b* ((cp (code-point-fix cp)))
    (cond ((member cp '(#xFF0E #x3002 #xFF61)) (list #x2E))
          ((bidi-control-p cp ver) (list cp))
          ((equal cp #x1E9E) (list #xDF))
          (t (nfkc-casefold cp ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-point-idna-mapping ((cp code-point-p) (ver versionp))
  :returns (mapping code-point-listp)
  :short "The Mapping of a code point in the IDNA Mapping Table,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table gives a Mapping only to the code points
     whose Status is @('mapped') or @('deviation'),
     and it is their base mapping (see @(tsee idna-base-mapping)),
     which the generator of the data books checks
     on every such code point of the table of each supported version;
     for the other code points, the result is @('nil')."))
  (b* ((status (code-point-idna-status cp ver)))
    (idna-status-case status
                      :mapped (idna-base-mapping cp ver)
                      :deviation (idna-base-mapping cp ver)
                      :otherwise nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection idna-mapping-table-examples
  :short "Examples of the IDNA Mapping Table."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points of the example lines
     of [UTS #46, Section 5], in every supported version:
     U+002C COMMA and U+002D HYPHEN-MINUS are valid;
     U+0041 LATIN CAPITAL LETTER A is mapped to @('a');
     U+0080, a control character, is disallowed;
     U+00AD SOFT HYPHEN is ignored;
     U+00DF LATIN SMALL LETTER SHARP S is a deviation,
     whose Mapping is @('ss').
     Also, U+1E9E LATIN CAPITAL LETTER SHARP S is mapped
     to U+00DF, the exception that Section 5 describes,
     and U+200C ZERO WIDTH NON-JOINER is a deviation
     whose Mapping is empty."))

  (defrulel idna-mapping-table-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-idna-status #x002C ver) (idna-status-valid))
           (equal (code-point-idna-status #x002D ver) (idna-status-valid))
           (equal (code-point-idna-status #x0041 ver) (idna-status-mapped))
           (equal (code-point-idna-mapping #x0041 ver) '(#x0061))
           (equal (code-point-idna-status #x0080 ver)
                  (idna-status-disallowed))
           (equal (code-point-idna-status #x00AD ver) (idna-status-ignored))
           (equal (code-point-idna-status #x00DF ver)
                  (idna-status-deviation))
           (equal (code-point-idna-mapping #x00DF ver) '(#x0073 #x0073))
           (equal (code-point-idna-status #x1E9E ver) (idna-status-mapped))
           (equal (code-point-idna-mapping #x1E9E ver) '(#x00DF))
           (equal (code-point-idna-status #x200C ver)
                  (idna-status-deviation))
           (equal (code-point-idna-mapping #x200C ver) nil)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule idna-mapping-table-examples
    (and (equal (code-point-idna-status #x002C ver) (idna-status-valid))
         (equal (code-point-idna-status #x002D ver) (idna-status-valid))
         (equal (code-point-idna-status #x0041 ver) (idna-status-mapped))
         (equal (code-point-idna-mapping #x0041 ver) '(#x0061))
         (equal (code-point-idna-status #x0080 ver) (idna-status-disallowed))
         (equal (code-point-idna-status #x00AD ver) (idna-status-ignored))
         (equal (code-point-idna-status #x00DF ver) (idna-status-deviation))
         (equal (code-point-idna-mapping #x00DF ver) '(#x0073 #x0073))
         (equal (code-point-idna-status #x1E9E ver) (idna-status-mapped))
         (equal (code-point-idna-mapping #x1E9E ver) '(#x00DF))
         (equal (code-point-idna-status #x200C ver) (idna-status-deviation))
         (equal (code-point-idna-mapping #x200C ver) nil))
    :rule-classes nil
    :use idna-mapping-table-examples-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection idna-mapping-table-stability
  :short "In the supported versions, only the code points
          whose Status is @('disallowed') change Status or Mapping
          in a later version."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #46, Section 5] says that the table of a version
     is backward compatible with the tables of the versions before it:
     only the code points whose Status is @('disallowed')
     may change Status or Mapping.
     The exception it describes, for U+1E9E, was made in Unicode 15.1,
     before the supported versions.
     We check the rule on every code point,
     for each pair of supported versions."))

  (local
   (define later-ok ((cp code-point-p) (ver1 versionp) (ver2 versionp))
     :returns (yes/no booleanp)
     (or (not (version<= ver1 ver2))
         (equal (code-point-idna-status cp ver1) (idna-status-disallowed))
         (and (equal (code-point-idna-status cp ver2)
                     (code-point-idna-status cp ver1))
              (equal (code-point-idna-mapping cp ver2)
                     (code-point-idna-mapping cp ver1))))
     :hooks nil))

  (local
   (std::deflist later-ok-listp (x ver1 ver2)
     :guard (and (code-point-listp x)
                 (versionp ver1)
                 (versionp ver2))
     (later-ok x ver1 ver2)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel later-ok-listp-of-all-code-points
    (later-ok-listp (all-code-points) (version-fix ver1) (version-fix ver2))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable later-ok-listp-of-cons)

  (defrulel later-ok-holds
    (later-ok cp ver1 ver2)
    :enable later-ok
    :use (:instance later-ok-when-member-equal-of-later-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver1 (version-fix ver1))
                    (ver2 (version-fix ver2))))

  (defruled code-point-idna-status-of-later-version
    (implies (and (version<= ver1 ver2)
                  (not (equal (code-point-idna-status cp ver1)
                              (idna-status-disallowed))))
             (equal (code-point-idna-status cp ver2)
                    (code-point-idna-status cp ver1)))
    :enable later-ok
    :disable later-ok-holds
    :use later-ok-holds)

  (defruled code-point-idna-mapping-of-later-version
    (implies (and (version<= ver1 ver2)
                  (not (equal (code-point-idna-status cp ver1)
                              (idna-status-disallowed))))
             (equal (code-point-idna-mapping cp ver2)
                    (code-point-idna-mapping cp ver1)))
    :enable later-ok
    :disable later-ok-holds
    :use later-ok-holds))
