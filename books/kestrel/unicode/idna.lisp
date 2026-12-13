; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "idna-mapping-table")
(include-book "punycode")
(include-book "normalization")
(include-book "bidi-rule")
(include-book "joining-control-contexts")

(include-book "std/util/defenum" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ idna
  :parents (unicode)
  :short "Unicode IDNA Compatibility Processing [UTS #46],
          which maps and checks domain names
          that have characters other than those of ASCII."
  :long
  (xdoc::topstring
   (xdoc::p
    "Internationalized Domain Names for Applications (IDNA)
     let the labels of a domain name have characters other than ASCII;
     IDNA2008 is the version of IDNA
     of which [RFC 5892] and [RFC 5893] are part.
     In the Domain Name System (DNS),
     such a label is written as @('xn--') followed by its Punycode
     (see @(see punycode)).
     [UTS #46] says how to turn a domain name that a user writes
     into one that can be looked up:
     each character is mapped with the IDNA Mapping Table
     (see @(see idna-mapping-table)),
     the result is put in Normalization Form C (NFC),
     each label that starts with @('xn--') is decoded from Punycode,
     and each label is checked.
     That is the processing of [UTS #46, Section 4];
     ToUnicode, of Section 4.3, is that processing,
     and ToASCII, of Section 4.2, also writes in Punycode
     the labels that have characters other than ASCII
     and may check the lengths that the DNS allows:
     see @(see idna-processing).")
   (xdoc::p
    "The definitions follow revisions 33, 35 and 36 of [UTS #46],
     for Unicode 16.0.0, 17.0.0 and 18.0.0,
     whose Section 4 is the same in the three;
     only the IDNA Mapping Table differs.
     The checks of Section 4.1 use the Bidi Rule of [RFC 5893]
     (see @(see bidi-rule)) and the rules CONTEXTJ of [RFC 5892]
     (see @(see contextj)).")
   (xdoc::p
    "The book @('tests/idna-test') checks
     the processing, ToUnicode and ToASCII
     on every line of the test file of [UTS #46], @('IdnaTestV2.txt'),
     for each supported version:
     the strings and the status codes of every line,
     but the codes @('X4_2') and @('V4'),
     which the file gives to some lines
     where Section 4 records no such error:
     see @(see idna-test-file)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ idna-processing
  :parents (idna)
  :short "The processing of [UTS #46, Section 4],
          with ToUnicode and ToASCII."
  :long
  (xdoc::topstring
   (xdoc::p
    "The input is a string of code points and boolean options
     (see @(tsee idna-options)).
     The processing has four steps (see @(tsee idna-process)):
     Map, which maps each code point with the IDNA Mapping Table;
     Normalize, which puts the string in NFC;
     Break, which breaks it into labels at each U+002E FULL STOP;
     and Convert/Validate, which decodes from Punycode
     the labels that start with @('xn--')
     and checks the labels with the validity criteria of Section 4.1.
     The output is the converted string and the errors it records.
     [UTS #46] records whether there is an error;
     we record which errors there are, as the status codes
     of the test file of [UTS #46] (see @(tsee idna-error-p)),
     which only some of the steps name.")
   (xdoc::p
    "The processing goes on after an error:
     Section 4 says that the conversion of the string
     is done as far as it can be.
     The caller decides what to do with an input with an error."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod idna-options
  :short "Fixtype of the options of the processing of [UTS #46]."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the boolean flags of [UTS #46, Section 4]:
     @('UseSTD3ASCIIRules'), @('CheckHyphens'), @('CheckBidi'),
     @('CheckJoiners'), @('Transitional_Processing'),
     which is deprecated, and @('IgnoreInvalidPunycode');
     and the flag @('VerifyDnsLength') of ToASCII [Section 4.2],
     which the processing and ToUnicode do not use.")
   (xdoc::p
    "STD3 is Internet Standard 3, to which the name
     @('UseSTD3ASCIIRules') refers.
     With that option,
     the code points of ASCII in a label must be
     lowercase letters, digits or hyphens
     (see @(see idna-validity-criteria)).
     Transitional Processing maps the characters
     whose Status is @('deviation'),
     such as U+00DF LATIN SMALL LETTER SHARP S;
     Nontransitional Processing keeps them."))
  ((use-std3-ascii-rules bool)
   (check-hyphens bool)
   (check-bidi bool)
   (check-joiners bool)
   (transitional-processing bool)
   (ignore-invalid-punycode bool)
   (verify-dns-length bool))
  :pred idna-options-p)

;;;;;;;;;;;;;;;;;;;;

(defconst *idna-errors*
  '(:p4 :v1 :v2 :v3 :v4 :v5 :v6 :v7 :u1 :c1 :c2
    :b1 :b2 :b3 :b4 :b5 :b6 :a3 :a4_1 :a4_2))

(make-event
 `(std::defenum idna-error-p ,*idna-errors*
    :parents (idna-processing)
    :short "Fixtype of the errors of the processing of [UTS #46],
            as the status codes of its test file."
    :long
    (xdoc::topstring
     (xdoc::p
      "[UTS #46] records whether there is an error.
       Its test file, @('IdnaTestV2.txt'), names each error
       by the step that records it, which these keywords follow:")
     (xdoc::ul
      (xdoc::li
       "@(':p4') for an error of step 4 of the processing,
        Convert/Validate [Section 4],
        other than a validity criterion.")
      (xdoc::li
       "@(':v1') to @(':v7') for the validity criteria 1 to 7
        [Section 4.1].")
      (xdoc::li
       "@(':u1') for the condition of @('UseSTD3ASCIIRules')
        in the criterion 7.")
      (xdoc::li
       "@(':c1') and @(':c2') for the rules CONTEXTJ of
        [RFC 5892, Appendix A.1 and A.2], which the criterion 8 checks.")
      (xdoc::li
       "@(':b1') to @(':b6') for the six conditions of the Bidi Rule
        [RFC 5893, Section 2], which the criterion 9 checks.")
      (xdoc::li
       "@(':a3'), @(':a4_1') and @(':a4_2') for the steps 3 and 4 of ToASCII
        [Section 4.2]: an error of Punycode,
        and the lengths of the domain name and of a label."))
     (xdoc::p
      "The list of the keywords, in this order,
       is the constant @('*idna-errors*').
       The test file also has a code @('X4_2')
       for ToUnicode, which no step of Section 4 records:
       see @(see idna-test-file)."))))

(fty::deflist idna-error-list
  :short "Fixtype of lists of errors of the processing of [UTS #46]."
  :elt-type idna-error-p
  :true-listp t
  :elementp-of-nil nil
  :pred idna-error-listp)

;;;;;;;;;;;;;;;;;;;;

(define idna-error-select ((codes idna-error-listp) (errors idna-error-listp))
  :returns (selected idna-error-listp)
  :short "The errors of a list of codes that are in a list of errors,
          in the order of the codes."
  (cond ((endp codes) nil)
        ((member-equal (car codes) errors)
         (cons (idna-error-fix (car codes))
               (idna-error-select (cdr codes) errors)))
        (t (idna-error-select (cdr codes) errors)))
  :hooks nil)

(defrulel member-of-idna-error-select
  (implies (idna-error-listp codes)
           (iff (member-equal error (idna-error-select codes errors))
                (and (member-equal error codes)
                     (member-equal error errors))))
  :induct (idna-error-select codes errors)
  :enable idna-error-select)

;;;;;;;;;;;;;;;;;;;;

(define idna-error-set ((errors idna-error-listp))
  :returns (set idna-error-listp)
  :short "The errors of a list, each once,
          in the order of @(tsee idna-error-p)."
  (idna-error-select *idna-errors* errors)
  :hooks nil
  ///
  (defrule member-of-idna-error-set
    (iff (member-equal error (idna-error-set errors))
         (and (idna-error-p error)
              (member-equal error errors)))
    :enable idna-error-p)
  (defrule consp-of-idna-error-set
    (implies (idna-error-listp errors)
             (equal (consp (idna-error-set errors))
                    (consp errors)))
    :cases ((consp errors))
    :disable (idna-error-set member-of-idna-error-set)
    :use (:instance member-of-idna-error-set (error (car errors)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define idna-map-code-point ((cp code-point-p)
                             (transitional booleanp)
                             (ver versionp))
  :returns (cps code-point-listp)
  :short "Map a code point as the step Map of [UTS #46, Section 4] does,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The step looks up the Status of the code point
     in the IDNA Mapping Table (see @(see idna-mapping-table)).
     A code point whose Status is @('valid') or @('disallowed')
     is left unchanged, and one whose Status is @('ignored') is removed.
     One whose Status is @('mapped') is replaced by its Mapping,
     except that with Transitional Processing
     U+1E9E LATIN CAPITAL LETTER SHARP S is replaced by @('ss').
     One whose Status is @('deviation') is replaced by its Mapping
     with Transitional Processing, and left unchanged otherwise."))
  (b* ((cp (code-point-fix cp))
       (status (code-point-idna-status cp ver)))
    (idna-status-case
     status
     :valid (list cp)
     :ignored nil
     :mapped (if (and transitional (equal cp #x1E9E))
                 (list #x73 #x73)
               (code-point-idna-mapping cp ver))
     :deviation (if transitional
                    (code-point-idna-mapping cp ver)
                  (list cp))
     :disallowed (list cp)))
  :hooks (:fix)
  ///
  (defrule true-listp-of-idna-map-code-point
    (code-point-listp (idna-map-code-point cp transitional ver))
    :rule-classes ((:type-prescription
                    :corollary (true-listp
                                (idna-map-code-point cp transitional ver))))
    :disable idna-map-code-point))

;;;;;;;;;;;;;;;;;;;;

(define idna-map ((cps code-point-listp)
                  (transitional booleanp)
                  (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The step Map of [UTS #46, Section 4],
          which maps each code point of a string,
          in a version of Unicode."
  (if (endp cps)
      nil
    (append (idna-map-code-point (car cps) transitional ver)
            (idna-map (cdr cps) transitional ver)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-break ((cps code-point-listp))
  :returns (labels code-point-list-listp)
  :short "The step Break of [UTS #46, Section 4],
          which breaks a string into labels at each U+002E FULL STOP."
  :long
  (xdoc::topstring
   (xdoc::p
    "The full stops are dropped.
     A string with @($n$) full stops gives @($n+1$) labels,
     some of which may be empty:
     the empty string gives one empty label."))
  (b* (((when (endp cps)) (list nil))
       (cp (code-point-fix (car cps)))
       (labels (idna-break (cdr cps)))
       ((when (equal cp #x2E)) (cons nil labels)))
    (cons (cons cp (car labels)) (cdr labels)))
  :hooks (:fix)
  ///
  (defrule consp-of-idna-break
    (consp (idna-break cps))
    :rule-classes :type-prescription))

;;;;;;;;;;;;;;;;;;;;

(define idna-join ((labels code-point-list-listp))
  :returns (cps code-point-listp)
  :short "Join labels into a string,
          with U+002E FULL STOP between two labels."
  :long
  (xdoc::topstring
   (xdoc::p
    "This undoes @(tsee idna-break):
     see @(see idna-theorems)."))
  (cond ((endp labels) nil)
        ((endp (cdr labels)) (code-point-list-fix (car labels)))
        (t (append (code-point-list-fix (car labels))
                   (list #x2E)
                   (idna-join (cdr labels)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ idna-validity-criteria
  :parents (idna-processing)
  :short "The validity criteria of [UTS #46, Section 4.1],
          which the step Convert/Validate checks on each label."
  :long
  (xdoc::topstring
   (xdoc::p
    "A non-empty label must satisfy these criteria,
     some of which depend on the options:")
   (xdoc::ol
    (xdoc::li
     "The label is in NFC (code @('V1')).")
    (xdoc::li
     "With @('CheckHyphens'), the label does not have U+002D HYPHEN-MINUS
      in both its third and fourth positions (code @('V2')).")
    (xdoc::li
     "With @('CheckHyphens'), the label neither begins nor ends
      with U+002D HYPHEN-MINUS (code @('V3')).")
    (xdoc::li
     "Without @('CheckHyphens'), the label does not begin with @('xn--')
      (code @('V4')).")
    (xdoc::li
     "The label does not have U+002E FULL STOP (code @('V5')).")
    (xdoc::li
     "The label does not begin with a combining mark,
      that is, a character whose @('General_Category') is @('Mark')
      (code @('V6')).")
    (xdoc::li
     "The Status of each code point of the label is @('valid'),
      or, for Nontransitional Processing, @('deviation') (code @('V7')).
      With @('UseSTD3ASCIIRules'), each code point of ASCII in the label
      is also a lowercase letter, a digit or U+002D HYPHEN-MINUS
      (code @('U1')).")
    (xdoc::li
     "With @('CheckJoiners'), the label satisfies the rules CONTEXTJ
      of [RFC 5892, Appendix A] (codes @('C1') and @('C2')).")
    (xdoc::li
     "With @('CheckBidi'), if the domain name is a Bidi domain name,
      the label satisfies the six conditions of the Bidi Rule
      [RFC 5893, Section 2] (codes @('B1') to @('B6'))."))
   (xdoc::p
    "Section 4.1 numbers the criteria from 1 to 9.
     The test file of [UTS #46] gives the codes @('V1') to @('V7')
     to the first seven, @('U1') to the condition
     of @('UseSTD3ASCIIRules'),
     and codes of their own to the rules CONTEXTJ and to the Bidi Rule.
     The empty label satisfies the criteria."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(define idna-xn-label-p ((label code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a label begins with @('xn--'),
          which marks a label written in Punycode."
  (equal (take 4 (code-point-list-fix label))
         (list #x78 #x6E #x2D #x2D))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-hyphens-3-4-p ((label code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a label has U+002D HYPHEN-MINUS
          in its third and fourth positions."
  (b* ((label (code-point-list-fix label)))
    (and (equal (nth 2 label) #x2D)
         (equal (nth 3 label) #x2D)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-hyphen-end-p ((label code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a label begins or ends with U+002D HYPHEN-MINUS."
  (b* ((label (code-point-list-fix label)))
    (and (consp label)
         (or (equal (car label) #x2D)
             (equal (car (last label)) #x2D))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-status-allowed-p ((cp code-point-p)
                               (transitional booleanp)
                               (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the Status of a code point
          is one that a label may have,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It must be @('valid'), or @('deviation')
     for Nontransitional Processing."))
  (b* ((status (code-point-idna-status cp ver)))
    (idna-status-case status
                      :valid t
                      :deviation (not transitional)
                      :otherwise nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist idna-statuses-allowed-p (x transitional ver)
  :guard (and (code-point-listp x)
              (booleanp transitional)
              (versionp ver))
  :short "Check if the Status of every code point of a list
          is one that a label may have,
          in a version of Unicode."
  (idna-status-allowed-p x transitional ver)
  ///
  (fty::deffixequiv idna-statuses-allowed-p
    :args ((x code-point-listp) (transitional booleanp) (ver versionp))))

;;;;;;;;;;;;;;;;;;;;

(define idna-std3-code-point-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is allowed by @('UseSTD3ASCIIRules'):
          if it is a code point of ASCII,
          it must be a lowercase letter, a digit or U+002D HYPHEN-MINUS."
  (b* ((cp (code-point-fix cp)))
    (or (<= #x80 cp)
        (and (<= #x61 cp) (<= cp #x7A))
        (and (<= #x30 cp) (<= cp #x39))
        (equal cp #x2D)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist idna-std3-code-points-p (x)
  :guard (code-point-listp x)
  :short "Check if every code point of a list
          is allowed by @('UseSTD3ASCIIRules')."
  (idna-std3-code-point-p x)
  ///
  (fty::deffixequiv idna-std3-code-points-p
    :args ((x code-point-listp))))

;;;;;;;;;;;;;;;;;;;;

(define idna-contextj-errors-from ((before code-point-listp)
                                   (after code-point-listp)
                                   (ver versionp))
  :returns (errors idna-error-listp)
  :short "The errors @(':c1') and @(':c2')
          of the joining controls of a list of code points,
          after some code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each U+200C ZERO WIDTH NON-JOINER that does not satisfy
     its rule CONTEXTJ (see @(tsee contextj-zwnj-p)) gives @(':c1'),
     and each U+200D ZERO WIDTH JOINER that does not satisfy
     its rule (see @(tsee contextj-zwj-p)) gives @(':c2').
     The code points before are in reverse order,
     the closest one first, as for @(tsee contextj-from-p)."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       (rest (cdr after))
       (errors (cond ((equal cp #x200C)
                      (and (not (contextj-zwnj-p before rest ver))
                           (list :c1)))
                     ((equal cp #x200D)
                      (and (not (contextj-zwj-p before ver))
                           (list :c2)))
                     (t nil))))
    (append errors
            (idna-contextj-errors-from (cons cp (code-point-list-fix before))
                                       rest
                                       ver)))
  :measure (len after)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil
  ///
  (defruledl idna-contextj-errors-from-fix-lemma
    (and (equal (idna-contextj-errors-from before
                                           (code-point-list-fix after)
                                           ver)
                (idna-contextj-errors-from before after ver))
         (equal (idna-contextj-errors-from (code-point-list-fix before)
                                           after
                                           ver)
                (idna-contextj-errors-from before after ver))
         (equal (idna-contextj-errors-from before after (version-fix ver))
                (idna-contextj-errors-from before after ver)))
    :induct (idna-contextj-errors-from before after ver)
    :enable idna-contextj-errors-from
    :expand ((idna-contextj-errors-from before
                                        (code-point-list-fix after)
                                        ver)))
  (fty::deffixequiv idna-contextj-errors-from
    :hints (("Goal" :use idna-contextj-errors-from-fix-lemma))))

;;;;;;;;;;;;;;;;;;;;

(define idna-contextj-errors ((label code-point-listp) (ver versionp))
  :returns (errors idna-error-listp)
  :short "The errors @(':c1') and @(':c2') of a label,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "There are none if and only if the label satisfies
     the rules CONTEXTJ (see @(tsee contextj-p)):
     see @(see idna-theorems)."))
  (idna-contextj-errors-from nil label ver)
  :hooks (:fix)
  ///
  (defrule true-listp-of-idna-contextj-errors
    (idna-error-listp (idna-contextj-errors label ver))
    :rule-classes ((:type-prescription
                    :corollary (true-listp (idna-contextj-errors label ver))))
    :disable idna-contextj-errors))

;;;;;;;;;;;;;;;;;;;;

(define idna-bidi-right-to-left-errors ((label code-point-listp)
                                        (ver versionp))
  :returns (errors idna-error-listp)
  :short "The errors @(':b2'), @(':b3') and @(':b4')
          of a right-to-left label,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the conditions 2 to 4 of the Bidi Rule
     [RFC 5893, Section 2], which @(tsee bidi-rule-p) checks."))
  (append (and (not (bidi-rule-right-to-left-code-points-p label ver))
               (list :b2))
          (and (not (bidi-rule-right-to-left-end-p label ver))
               (list :b3))
          (and (bidi-class-kind-present-p :european-number label ver)
               (bidi-class-kind-present-p :arabic-number label ver)
               (list :b4)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-bidi-errors ((label code-point-listp) (ver versionp))
  :returns (errors idna-error-listp)
  :short "The errors @(':b1') to @(':b6') of a label,
          one for each condition of the Bidi Rule
          that the label does not satisfy,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code @('Bn') is for the condition @('n') of the Bidi Rule
     [RFC 5893, Section 2] (see @(tsee bidi-rule-p)).
     The first condition says that the first character
     is of class @('L'), @('R') or @('AL'),
     and that it makes the label a right-to-left label
     if it is of class @('R') or @('AL'),
     and a left-to-right label if it is of class @('L').
     So the conditions 2 to 4, about right-to-left labels,
     are checked on a label whose first character
     is of class @('R') or @('AL');
     the conditions 5 and 6, about left-to-right labels,
     on a label whose first character is of class @('L');
     and a label whose first character is of another class
     fails only the first condition.
     The test file of [UTS #46] gives the codes this way
     (see @(see idna-test-file)).")
   (xdoc::p
    "There are no errors if and only if the label satisfies the Bidi Rule:
     see @(see idna-theorems)."))
  (b* ((label (code-point-list-fix label))
       ((unless (consp label)) (list :b1))
       (class (code-point-bidi-class (car label) ver)))
    (bidi-class-case
     class
     :right-to-left (idna-bidi-right-to-left-errors label ver)
     :arabic-letter (idna-bidi-right-to-left-errors label ver)
     :left-to-right
     (append (and (not (bidi-rule-left-to-right-code-points-p label ver))
                  (list :b5))
             (and (not (bidi-rule-left-to-right-end-p label ver))
                  (list :b6)))
     :otherwise (list :b1)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-label-errors ((label code-point-listp)
                           (transitional booleanp)
                           (bidi booleanp)
                           (options idna-options-p)
                           (ver versionp))
  :returns (errors idna-error-listp)
  :short "The errors of the validity criteria of [UTS #46, Section 4.1]
          that a label does not satisfy,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The criteria are those of @(see idna-validity-criteria).
     @('Transitional') tells whether the label is checked
     for Transitional Processing,
     and @('bidi') whether the domain name is a Bidi domain name,
     that is, whether it has a character of class
     @('R'), @('AL') or @('AN') (see @(tsee bidi-domain-name-p)).
     The empty label has no errors."))
  (b* ((label (code-point-list-fix label))
       ((when (endp label)) nil)
       ((idna-options options)))
    (append
     (and (not (nfc-memberp label ver))
          (list :v1))
     (and options.check-hyphens
          (idna-hyphens-3-4-p label)
          (list :v2))
     (and options.check-hyphens
          (idna-hyphen-end-p label)
          (list :v3))
     (and (not options.check-hyphens)
          (idna-xn-label-p label)
          (list :v4))
     (and (member #x2E label)
          (list :v5))
     (and (general-category-mark-p
           (code-point-general-category (car label) ver))
          (list :v6))
     (and (not (idna-statuses-allowed-p label transitional ver))
          (list :v7))
     (and options.use-std3-ascii-rules
          (not (idna-std3-code-points-p label))
          (list :u1))
     (and options.check-joiners
          (idna-contextj-errors label ver))
     (and options.check-bidi
          bidi
          (idna-bidi-errors label ver))))
  :verify-guards :after-returns
  :hooks (:fix)
  ///
  (defrule true-listp-of-idna-label-errors
    (idna-error-listp
     (idna-label-errors label transitional bidi options ver))
    :rule-classes ((:type-prescription
                    :corollary (true-listp
                                (idna-label-errors
                                 label transitional bidi options ver))))
    :disable idna-label-errors))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define idna-convert-xn-label ((label code-point-listp)
                               (ignore-invalid-punycode booleanp))
  :returns (mv (new-label code-point-listp)
               (error booleanp)
               (check booleanp))
  :short "Convert a label that begins with @('xn--'),
          as the step Convert/Validate of [UTS #46, Section 4] does."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the label has a code point other than those of ASCII,
     an error is recorded,
     and the step goes on with the next label,
     leaving the label as it is.
     Otherwise the rest of the label, after @('xn--'),
     is decoded from Punycode (see @(tsee punycode-decode)).
     If decoding fails and @('IgnoreInvalidPunycode') is false,
     an error is recorded,
     and the step goes on with the next label.
     Otherwise the label is replaced by the result of decoding,
     an error is recorded if the new label is empty
     or has only code points of ASCII,
     and the new label is checked
     with the validity criteria for Nontransitional Processing.
     The code points of ASCII are the basic code points of Punycode
     (see @(tsee punycode-basic-p)).")
   (xdoc::p
    "If decoding fails and @('IgnoreInvalidPunycode') is true,
     there is no result of decoding to replace the label with;
     we leave the label as it is,
     and the step goes on with the checks.
     The label has only code points of ASCII,
     so an error is recorded then too:
     see @(see idna-ignore-invalid-punycode).")
   (xdoc::p
    "The results are the new label,
     whether an error is recorded,
     and whether the new label is checked."))
  (b* ((label (code-point-list-fix label))
       ((unless (punycode-basic-listp label)) (mv label t nil))
       ((mv ok decoded) (punycode-decode (nthcdr 4 label)))
       ((unless (or ok ignore-invalid-punycode)) (mv label t nil))
       (new-label (if ok decoded label)))
    (mv new-label
        (or (atom new-label)
            (punycode-basic-listp new-label))
        t))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-convert-label ((label code-point-listp)
                            (options idna-options-p))
  :returns (mv (new-label code-point-listp)
               (error booleanp)
               (check booleanp)
               (transitional booleanp))
  :short "The step Convert/Validate of [UTS #46, Section 4] on a label,
          but for the validity criteria."
  :long
  (xdoc::topstring
   (xdoc::p
    "A label that begins with @('xn--') is converted
     by @(tsee idna-convert-xn-label),
     and if it is checked, it is checked
     for Nontransitional Processing.
     Another label is left as it is,
     and checked for the processing of the options.
     The results are the new label,
     whether an error is recorded before the validity criteria,
     whether the new label is checked,
     and whether it is checked for Transitional Processing."))
  (if (idna-xn-label-p label)
      (b* (((mv new-label error check)
            (idna-convert-xn-label
             label (idna-options->ignore-invalid-punycode options))))
        (mv new-label error check nil))
    (mv (code-point-list-fix label)
        nil
        t
        (idna-options->transitional-processing options)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-convert-labels ((labels code-point-list-listp)
                             (options idna-options-p))
  :returns (new-labels code-point-list-listp)
  :short "The labels of a domain name
          after the step Convert/Validate of [UTS #46, Section 4]."
  (b* (((when (endp labels)) nil)
       ((mv new-label & & &) (idna-convert-label (car labels) options)))
    (cons new-label (idna-convert-labels (cdr labels) options)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-check-labels ((labels code-point-list-listp)
                           (bidi booleanp)
                           (options idna-options-p)
                           (ver versionp))
  :returns (errors idna-error-listp)
  :short "The errors that the step Convert/Validate
          of [UTS #46, Section 4] records on the labels of a domain name,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each label is converted by @(tsee idna-convert-label),
     which may record @(':p4'),
     and the new label, if it is checked,
     is checked with the validity criteria
     (see @(tsee idna-label-errors)).
     @('Bidi') tells whether the domain name is a Bidi domain name."))
  (b* (((when (endp labels)) nil)
       ((mv new-label error check transitional)
        (idna-convert-label (car labels) options)))
    (append (and error (list :p4))
            (and check
                 (idna-label-errors new-label transitional bidi options ver))
            (idna-check-labels (cdr labels) bidi options ver)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define idna-process ((cps code-point-listp)
                      (options idna-options-p)
                      (ver versionp))
  :returns (mv (new-cps code-point-listp)
               (errors idna-error-listp))
  :short "The processing of [UTS #46, Section 4],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The four steps are Map (see @(tsee idna-map)),
     Normalize (see @(tsee nfc)),
     Break (see @(tsee idna-break))
     and Convert/Validate
     (see @(tsee idna-convert-labels) and @(tsee idna-check-labels)).
     The results are the string that the processing outputs,
     whose labels are those of Convert/Validate joined by full stops,
     and the errors that it records
     (see @(tsee idna-error-set)).")
   (xdoc::p
    "The validity criterion of @('CheckBidi')
     depends on whether the domain name is a Bidi domain name,
     and Convert/Validate may decode a label of the domain name
     after it has checked another:
     we take the domain name after the conversion of all its labels.
     The test file of [UTS #46] agrees
     (see @(see idna-test-file)).")
   (xdoc::p
    "The option @('VerifyDnsLength') is not used."))
  (b* (((idna-options options))
       (mapped (idna-map cps options.transitional-processing ver))
       (normalized (nfc mapped ver))
       (labels (idna-break normalized))
       (new-labels (idna-convert-labels labels options))
       (bidi (bidi-domain-name-p new-labels ver))
       (errors (idna-check-labels labels bidi options ver)))
    (mv (idna-join new-labels)
        (idna-error-set errors)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-to-unicode ((cps code-point-listp)
                         (options idna-options-p)
                         (ver versionp))
  :returns (mv (new-cps code-point-listp)
               (errors idna-error-listp))
  :short "ToUnicode [UTS #46, Section 4.3],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the processing of Section 4 (see @(tsee idna-process)),
     which always outputs a string,
     and tells whether there is an error."))
  (idna-process cps options ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-encode-label ((label code-point-listp))
  :returns (mv (new-label code-point-listp)
               (error booleanp))
  :short "Write a label that has code points other than those of ASCII
          as @('xn--') followed by its Punycode,
          as step 3 of ToASCII does [UTS #46, Section 4.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A label whose code points are those of ASCII is left as it is.
     Encoding fails on a label with a surrogate
     (see @(tsee punycode-encode));
     then an error is recorded and the label is left as it is.
     The results are the new label and whether there is an error."))
  (b* ((label (code-point-list-fix label))
       ((when (punycode-basic-listp label)) (mv label nil))
       ((mv ok encoded) (punycode-encode label))
       ((unless ok) (mv label t)))
    (mv (append (list #x78 #x6E #x2D #x2D) encoded) nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-encode-labels ((labels code-point-list-listp))
  :returns (mv (new-labels code-point-list-listp)
               (error booleanp))
  :short "Step 3 of ToASCII [UTS #46, Section 4.2]
          on the labels of a domain name."
  (b* (((when (endp labels)) (mv nil nil))
       ((mv label error) (idna-encode-label (car labels)))
       ((mv labels errors) (idna-encode-labels (cdr labels))))
    (mv (cons label labels) (or error errors)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-label-length-ok-p ((label code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a label has from 1 to 63 code points."
  (and (consp label)
       (<= (len label) 63))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist idna-label-lengths-ok-p (x)
  :guard (code-point-list-listp x)
  :short "Check if every label of a list has from 1 to 63 code points."
  (idna-label-length-ok-p x)
  ///
  (fty::deffixequiv idna-label-lengths-ok-p
    :args ((x code-point-list-listp))))

;;;;;;;;;;;;;;;;;;;;

(define idna-dns-length-errors ((labels code-point-list-listp))
  :returns (errors idna-error-listp)
  :short "The errors @(':a4_1') and @(':a4_2')
          of the lengths that the DNS allows,
          for a domain name given as its labels
          [UTS #46, Section 4.2, step 4]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without the root label and its dot,
     the domain name must have from 1 to 253 code points
     (code @('A4_1')),
     and each label must have from 1 to 63 code points
     (code @('A4_2')).
     The root label of the DNS is an empty label
     at the end of a domain name with more than one label.
     It is one of the labels whose lengths are checked:
     [UTS #46, Section 4.2] says that with @('VerifyDnsLength')
     the empty root label is not allowed."))
  (b* ((labels (code-point-list-list-fix labels))
       (length (len (idna-join labels)))
       (length (if (and (consp (cdr labels))
                        (atom (car (last labels))))
                   (1- length)
                 length)))
    (append (and (not (and (<= 1 length) (<= length 253)))
                 (list :a4_1))
            (and (not (idna-label-lengths-ok-p labels))
                 (list :a4_2))))
  :hooks (:fix)
  ///
  (defrule true-listp-of-idna-dns-length-errors
    (idna-error-listp (idna-dns-length-errors labels))
    :rule-classes ((:type-prescription
                    :corollary (true-listp (idna-dns-length-errors labels))))
    :disable idna-dns-length-errors))

;;;;;;;;;;;;;;;;;;;;

(define idna-to-ascii ((cps code-point-listp)
                       (options idna-options-p)
                       (ver versionp))
  :returns (mv (new-cps code-point-listp)
               (errors idna-error-listp))
  :short "ToASCII [UTS #46, Section 4.2],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The steps are the processing of Section 4
     (see @(tsee idna-process)),
     the step Break (see @(tsee idna-break)),
     the encoding of each label that has code points other than ASCII
     (see @(tsee idna-encode-labels)),
     and, with @('VerifyDnsLength'), the check of the lengths
     (see @(tsee idna-dns-length-errors)).
     Then the labels are joined by full stops.")
   (xdoc::p
    "If there is an error, ToASCII fails,
     and Section 4.2 says that no DNS lookup should be done.
     Like ToUnicode, the function still gives the string,
     which is what the test file of [UTS #46] gives
     for the lines with errors;
     the string has only code points of ASCII
     unless there is the error @(':a3'):
     see @(see idna-theorems)."))
  (b* (((mv processed errors) (idna-process cps options ver))
       (labels (idna-break processed))
       ((mv new-labels encode-error) (idna-encode-labels labels))
       (errors (append (and encode-error (list :a3))
                       (and (idna-options->verify-dns-length options)
                            (idna-dns-length-errors new-labels))
                       errors)))
    (mv (idna-join new-labels)
        (idna-error-set errors)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ idna-test-file
  :parents (idna)
  :short "The test file of [UTS #46], @('IdnaTestV2.txt'),
          and how the processing of this library agrees with it."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each line of the file has a string,
     the result of ToUnicode on it
     and the results of ToASCII
     without and with Transitional Processing,
     each with the status codes of the errors that it records,
     with the options of @(tsee idna-test-options).
     The book @('tests/idna-test') checks every line of the file
     of each supported version:
     the three strings of @(tsee idna-to-unicode)
     and @(tsee idna-to-ascii) are those of the line,
     also for the lines with errors,
     and their errors are the codes of the line,
     but the codes @('X4_2') and @('V4'), which it drops from the file:")
   (xdoc::ul
    (xdoc::li
     "The file gives the code @('X4_2') to ToUnicode
      when the string that it outputs has an empty label,
      unless that label is the last one and comes after a full stop:
      for example @('a..c'), @('.') and the empty string,
      but not @('a.b.') (see @(tsee idna-x4_2-p)).
      271 lines of the file of each supported version have it,
      and 50 of them have no other code for ToUnicode.
      The header of the file describes the code
      as an error of ToUnicode for an empty label.
      No step of the processing of [UTS #46, Section 4]
      records an error for an empty label:
      the validity criteria apply to the labels that are not empty.
      So @(tsee idna-to-unicode) records no error for @('a..c').")
    (xdoc::li
     "The file gives the code @('V4') to two strings,
      @('xn--xn--a--gua.pt') and @('xn--xn---epa'),
      whose labels decode to labels that begin with @('xn--').
      The criterion 4 is only checked without @('CheckHyphens'),
      and the results of the file are with @('CheckHyphens'):
      the code @('V2') of the same lines,
      for the hyphens in the third and fourth positions,
      is the error of these labels."))
   (xdoc::p
    "So the file and this library agree
     on whether each operation records an error,
     but for ToUnicode on the 50 lines with only @('X4_2').")
   (xdoc::p
    "The file also agrees with two choices of this library
     that [UTS #46] does not spell out.
     The conditions of the Bidi Rule that a label fails
     follow the class of its first character
     (see @(tsee idna-bidi-errors)),
     and a domain name is a Bidi domain name or not
     after all its labels are converted
     (see @(tsee idna-process)).
     For example, the file gives the code @('B1')
     to ToUnicode of @('xn--0-sfa.xn--4db'),
     whose first label, @('0') followed by
     U+00E0 LATIN SMALL LETTER A WITH GRAVE,
     begins with a digit,
     and whose second label decodes to
     U+05D0 HEBREW LETTER ALEF, of class @('R').")
   (xdoc::p
    "[UTS #46, Section 4] says that the processing is idempotent:
     processing its output again does not change it.
     The test also checks that on the strings of the file
     whose ToUnicode records no error,
     706, 711 and 720 of them for 16.0.0, 17.0.0 and 18.0.0:
     ToUnicode of the result gives it back, without errors.
     It is not so for an input with an error:
     see @(see idna-examples)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(define idna-x4_2-p ((cps code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a string has an empty label
          that is not its last label after a full stop."
  :long
  (xdoc::topstring
   (xdoc::p
    "The test file of [UTS #46] gives the code @('X4_2') to ToUnicode
     when the string that it outputs satisfies this predicate,
     which the book @('tests/idna-test') checks on every line."))
  (b* ((labels (idna-break cps)))
    (or (and (member-equal nil (butlast labels 1)) t)
        (and (atom (cdr labels))
             (atom (car labels)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define idna-test-options ((transitional booleanp))
  :returns (options idna-options-p)
  :short "The options of the results of the test file of [UTS #46],
          with or without Transitional Processing."
  :long
  (xdoc::topstring
   (xdoc::p
    "The header of @('IdnaTestV2.txt') lists the codes
     that an implementation ignores
     when it allows @('VerifyDnsLength'), @('CheckHyphens'),
     @('CheckJoiners'), @('CheckBidi') or @('UseSTD3ASCIIRules')
     to be false, so the results of the file are with these flags true.
     The header does not mention @('IgnoreInvalidPunycode'),
     and the codes of the file are those of the processing
     with that option false (see @(see idna-test-file))."))
  (make-idna-options :use-std3-ascii-rules t
                     :check-hyphens t
                     :check-bidi t
                     :check-joiners t
                     :transitional-processing transitional
                     :ignore-invalid-punycode nil
                     :verify-dns-length t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection idna-examples
  :parents (idna-processing)
  :short "Examples of the processing of [UTS #46]."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the examples of [UTS #46, Section 4.5, Table 2],
     with the options of its test file (see @(tsee idna-test-options)),
     in every supported version:")
   (xdoc::ul
    (xdoc::li
     "@('Blo&szlig;.de') is @('blo&szlig;.de') for ToUnicode;
      ToASCII writes it @('xn--blo-7ka.de'),
      or @('bloss.de') with Transitional Processing,
      which maps U+00DF LATIN SMALL LETTER SHARP S to @('ss').")
    (xdoc::li
     "@('BLO') followed by U+1E9E LATIN CAPITAL LETTER SHARP S
      and @('.de') is @('blo&szlig;.de') too.")
    (xdoc::li
     "@('xn--blo-7ka.de') is @('blo&szlig;.de') for ToUnicode,
      and stays @('xn--blo-7ka.de') for ToASCII
      with Transitional Processing:
      a label decoded from Punycode is not mapped.")
    (xdoc::li
     "@('u') followed by U+0308 COMBINING DIAERESIS and @('.com')
      is @('&uuml;.com'), in NFC,
      and so is @('xn--tda.com').")
    (xdoc::li
     "@('xn--u-ccb.com') decodes to @('u') followed by U+0308
      and @('.com'), which is not in NFC (error @(':v1')).")
    (xdoc::li
     "@('a') followed by U+2488 DIGIT ONE FULL STOP and @('com')
      has an error,
      because U+2488 is disallowed (error @(':v7')),
      and so has @('xn--a-ecp.ru'), which decodes to
      @('a') followed by U+2488.")
    (xdoc::li
     "@('xn--0.pt') has an error,
      because @('0') is not Punycode (error @(':p4')).")
    (xdoc::li
     "The ideographs U+65E5, U+672C and U+8A9E,
      U+3002 IDEOGRAPHIC FULL STOP,
      and U+FF2A and U+FF30, the fullwidth letters @('J') and @('P'),
      are the same ideographs, a full stop and @('jp'):
      ToASCII writes them @('xn--wgv71a119e.jp').")
    (xdoc::li
     "U+2615 HOT BEVERAGE followed by @('.us') has no error:
      ToASCII writes it @('xn--53h.us')."))
   (xdoc::p
    "Also, ToUnicode of @('u') followed by U+0308 and @('.com'),
     which ToUnicode outputs for @('xn--u-ccb.com') with an error,
     is @('&uuml;.com') without errors:
     processing the output of an input with an error again
     may change it.
     And ToUnicode of @('xn--0-sfa.xn--4db') is
     @('0') followed by U+00E0 LATIN SMALL LETTER A WITH GRAVE,
     a full stop and U+05D0 HEBREW LETTER ALEF,
     with the error @(':b1'):
     the second label makes the domain name a Bidi domain name,
     and the first label begins with a digit."))

  (defrulel idna-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (n (idna-test-options nil))
         (tr (idna-test-options t)))
      (and (equal (mv-list 2 (idna-to-unicode
                              '(#x42 #x6C #x6F #xDF #x2E #x64 #x65) n ver))
                  (list '(#x62 #x6C #x6F #xDF #x2E #x64 #x65) nil))
           (equal (mv-list 2 (idna-to-ascii
                              '(#x42 #x6C #x6F #xDF #x2E #x64 #x65) n ver))
                  (list (acl2::string=>nats "xn--blo-7ka.de") nil))
           (equal (mv-list 2 (idna-to-ascii
                              '(#x42 #x6C #x6F #xDF #x2E #x64 #x65) tr ver))
                  (list (acl2::string=>nats "bloss.de") nil))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x42 #x4C #x4F #x1E9E #x2E #x64 #x65) n ver))
                  (list '(#x62 #x6C #x6F #xDF #x2E #x64 #x65) nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--blo-7ka.de") n ver))
                  (list '(#x62 #x6C #x6F #xDF #x2E #x64 #x65) nil))
           (equal (mv-list 2 (idna-to-ascii
                              (acl2::string=>nats "xn--blo-7ka.de") tr ver))
                  (list (acl2::string=>nats "xn--blo-7ka.de") nil))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x75 #x308 #x2E #x63 #x6F #x6D) n ver))
                  (list '(#xFC #x2E #x63 #x6F #x6D) nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--tda.com") n ver))
                  (list '(#xFC #x2E #x63 #x6F #x6D) nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--u-ccb.com") n ver))
                  (list '(#x75 #x308 #x2E #x63 #x6F #x6D) '(:v1)))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x61 #x2488 #x63 #x6F #x6D) n ver))
                  (list '(#x61 #x2488 #x63 #x6F #x6D) '(:v7)))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--a-ecp.ru") n ver))
                  (list '(#x61 #x2488 #x2E #x72 #x75) '(:v7)))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--0.pt") n ver))
                  (list (acl2::string=>nats "xn--0.pt") '(:p4)))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x65E5 #x672C #x8A9E #x3002 #xFF2A #xFF30)
                              n ver))
                  (list '(#x65E5 #x672C #x8A9E #x2E #x6A #x70) nil))
           (equal (mv-list 2 (idna-to-ascii
                              '(#x65E5 #x672C #x8A9E #x3002 #xFF2A #xFF30)
                              n ver))
                  (list (acl2::string=>nats "xn--wgv71a119e.jp") nil))
           (equal (mv-list 2 (idna-to-ascii '(#x2615 #x2E #x75 #x73) n ver))
                  (list (acl2::string=>nats "xn--53h.us") nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--0-sfa.xn--4db") n ver))
                  (list '(#x30 #xE0 #x2E #x5D0) '(:b1)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule idna-examples
    (b* ((n (idna-test-options nil))
         (tr (idna-test-options t)))
      (and (equal (mv-list 2 (idna-to-unicode
                              '(#x42 #x6C #x6F #xDF #x2E #x64 #x65) n ver))
                  (list '(#x62 #x6C #x6F #xDF #x2E #x64 #x65) nil))
           (equal (mv-list 2 (idna-to-ascii
                              '(#x42 #x6C #x6F #xDF #x2E #x64 #x65) n ver))
                  (list (acl2::string=>nats "xn--blo-7ka.de") nil))
           (equal (mv-list 2 (idna-to-ascii
                              '(#x42 #x6C #x6F #xDF #x2E #x64 #x65) tr ver))
                  (list (acl2::string=>nats "bloss.de") nil))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x42 #x4C #x4F #x1E9E #x2E #x64 #x65) n ver))
                  (list '(#x62 #x6C #x6F #xDF #x2E #x64 #x65) nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--blo-7ka.de") n ver))
                  (list '(#x62 #x6C #x6F #xDF #x2E #x64 #x65) nil))
           (equal (mv-list 2 (idna-to-ascii
                              (acl2::string=>nats "xn--blo-7ka.de") tr ver))
                  (list (acl2::string=>nats "xn--blo-7ka.de") nil))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x75 #x308 #x2E #x63 #x6F #x6D) n ver))
                  (list '(#xFC #x2E #x63 #x6F #x6D) nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--tda.com") n ver))
                  (list '(#xFC #x2E #x63 #x6F #x6D) nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--u-ccb.com") n ver))
                  (list '(#x75 #x308 #x2E #x63 #x6F #x6D) '(:v1)))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x61 #x2488 #x63 #x6F #x6D) n ver))
                  (list '(#x61 #x2488 #x63 #x6F #x6D) '(:v7)))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--a-ecp.ru") n ver))
                  (list '(#x61 #x2488 #x2E #x72 #x75) '(:v7)))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--0.pt") n ver))
                  (list (acl2::string=>nats "xn--0.pt") '(:p4)))
           (equal (mv-list 2 (idna-to-unicode
                              '(#x65E5 #x672C #x8A9E #x3002 #xFF2A #xFF30)
                              n ver))
                  (list '(#x65E5 #x672C #x8A9E #x2E #x6A #x70) nil))
           (equal (mv-list 2 (idna-to-ascii
                              '(#x65E5 #x672C #x8A9E #x3002 #xFF2A #xFF30)
                              n ver))
                  (list (acl2::string=>nats "xn--wgv71a119e.jp") nil))
           (equal (mv-list 2 (idna-to-ascii '(#x2615 #x2E #x75 #x73) n ver))
                  (list (acl2::string=>nats "xn--53h.us") nil))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--0-sfa.xn--4db") n ver))
                  (list '(#x30 #xE0 #x2E #x5D0) '(:b1)))))
    :rule-classes nil
    :use idna-examples-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection idna-theorems
  :parents (idna-processing)
  :short "Theorems about the processing of [UTS #46]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Joining the labels of a string by full stops gives the string back.")
   (xdoc::p
    "A label has none of the errors @(':c1') and @(':c2')
     if and only if it satisfies the rules CONTEXTJ
     (see @(tsee contextj-p)),
     and none of the errors @(':b1') to @(':b6')
     if and only if it satisfies the Bidi Rule
     (see @(tsee bidi-rule-p)).")
   (xdoc::p
    "ToASCII outputs a string of code points of ASCII
     unless it records the error @(':a3')."))

  (defrule idna-join-of-idna-break
    (equal (idna-join (idna-break cps))
           (code-point-list-fix cps))
    :induct (idna-break cps)
    :enable (idna-break idna-join))

  (defruledl idna-contextj-errors-from-iff-contextj-from-p
    (implies (code-point-listp after)
             (iff (consp (idna-contextj-errors-from before after ver))
                  (not (contextj-from-p before after ver))))
    :induct (idna-contextj-errors-from before after ver)
    :enable (idna-contextj-errors-from contextj-from-p))

  (defrule idna-contextj-errors-iff-contextj-p
    (iff (consp (idna-contextj-errors label ver))
         (not (contextj-p label ver)))
    :enable (idna-contextj-errors contextj-p)
    :use (:instance idna-contextj-errors-from-iff-contextj-from-p
                    (before nil)
                    (after (code-point-list-fix label))))

  (defrule idna-bidi-errors-iff-bidi-rule-p
    (iff (consp (idna-bidi-errors label ver))
         (not (bidi-rule-p label ver)))
    :enable (idna-bidi-errors
             idna-bidi-right-to-left-errors
             bidi-rule-p))

  (defrulel punycode-basic-listp-of-idna-encode-label
    (implies (not (mv-nth 1 (idna-encode-label label)))
             (punycode-basic-listp (mv-nth 0 (idna-encode-label label))))
    :enable idna-encode-label)

  (defrulel punycode-basic-listp-of-idna-join-of-idna-encode-labels
    (implies (not (mv-nth 1 (idna-encode-labels labels)))
             (punycode-basic-listp
              (idna-join (mv-nth 0 (idna-encode-labels labels)))))
    :induct (idna-encode-labels labels)
    :enable (idna-encode-labels idna-join punycode-basic-p))

  (defrule punycode-basic-listp-of-idna-to-ascii
    (b* (((mv new-cps errors) (idna-to-ascii cps options ver)))
      (implies (not (member-equal :a3 errors))
               (punycode-basic-listp new-cps)))
    :enable idna-to-ascii))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection idna-ignore-invalid-punycode
  :parents (idna-processing)
  :short "The option @('IgnoreInvalidPunycode')
          changes neither the output of the processing of [UTS #46]
          nor whether it records an error."
  :long
  (xdoc::topstring
   (xdoc::p
    "Revision 31 of [UTS #46], for Unicode 15.1, added the option,
     and its list of modifications says that the option makes
     labels such as @('xn--a.com') valid.
     In the step Convert/Validate of [UTS #46, Section 4],
     the option matters only for a label
     that begins with @('xn--'), has only code points of ASCII,
     and whose rest is not Punycode.
     Without the option, an error is recorded,
     and the label is left as it is.
     With the option, the label is replaced
     by the results of the conversion,
     and the next part of the step records an error
     if the label has only code points of ASCII.
     The conversion fails, so there are no results:
     we leave the label as it is (see @(tsee idna-convert-xn-label)),
     and it has only code points of ASCII, so an error is recorded.
     So for every input, the processing gives the same string
     with and without the option,
     and it records an error with the option
     if and only if it records one without it.
     So does ToASCII.
     The errors may differ:
     with the option, the label is also checked
     with the validity criteria.")
   (xdoc::p
    "Besides, @('a') is Punycode:
     decoding it gives U+0080, a control character,
     whose Status is @('disallowed').
     So @('xn--a.com') has the error @(':v7')
     with or without the option."))

  (defrulel idna-convert-xn-label-of-ignore-invalid-punycode
    (implies
     (syntaxp (not (equal ignore ''nil)))
     (and (equal (mv-nth 0 (idna-convert-xn-label label ignore))
                 (mv-nth 0 (idna-convert-xn-label label nil)))
          (equal (mv-nth 1 (idna-convert-xn-label label ignore))
                 (mv-nth 1 (idna-convert-xn-label label nil)))
          (implies (not (mv-nth 1 (idna-convert-xn-label label nil)))
                   (equal (mv-nth 2 (idna-convert-xn-label label ignore))
                          (mv-nth 2 (idna-convert-xn-label label nil))))))
    :enable idna-convert-xn-label)

  (defrulel idna-convert-label-of-ignore-invalid-punycode
    (b* ((with (idna-options std3 hyphens check-bidi joiners transitional
                             ignore dns))
         (without (idna-options std3 hyphens check-bidi joiners transitional
                                nil dns)))
      (implies
       (syntaxp (not (equal ignore ''nil)))
       (and (equal (mv-nth 0 (idna-convert-label label with))
                   (mv-nth 0 (idna-convert-label label without)))
            (equal (mv-nth 1 (idna-convert-label label with))
                   (mv-nth 1 (idna-convert-label label without)))
            (equal (mv-nth 3 (idna-convert-label label with))
                   (mv-nth 3 (idna-convert-label label without)))
            (implies (not (mv-nth 1 (idna-convert-label label without)))
                     (equal (mv-nth 2 (idna-convert-label label with))
                            (mv-nth 2 (idna-convert-label label without)))))))
    :enable idna-convert-label)

  (defrulel idna-convert-labels-of-ignore-invalid-punycode
    (implies
     (syntaxp (not (equal ignore ''nil)))
     (equal (idna-convert-labels
             labels
             (idna-options std3 hyphens check-bidi joiners transitional
                           ignore dns))
            (idna-convert-labels
             labels
             (idna-options std3 hyphens check-bidi joiners transitional
                           nil dns))))
    :induct (idna-convert-labels labels
                                 (idna-options std3 hyphens check-bidi joiners
                                               transitional ignore dns))
    :enable idna-convert-labels)

  (defrulel idna-label-errors-of-ignore-invalid-punycode
    (implies
     (syntaxp (not (equal ignore ''nil)))
     (equal (idna-label-errors
             label
             label-transitional
             bidi
             (idna-options std3 hyphens check-bidi joiners transitional
                           ignore dns)
             ver)
            (idna-label-errors
             label
             label-transitional
             bidi
             (idna-options std3 hyphens check-bidi joiners transitional
                           nil dns)
             ver)))
    :enable idna-label-errors)

  (defrulel idna-check-labels-of-ignore-invalid-punycode
    (implies
     (syntaxp (not (equal ignore ''nil)))
     (iff (consp (idna-check-labels
                  labels
                  bidi
                  (idna-options std3 hyphens check-bidi joiners transitional
                                ignore dns)
                  ver))
          (consp (idna-check-labels
                  labels
                  bidi
                  (idna-options std3 hyphens check-bidi joiners transitional
                                nil dns)
                  ver))))
    :induct (idna-check-labels labels
                               bidi
                               (idna-options std3 hyphens check-bidi joiners
                                             transitional ignore dns)
                               ver)
    :enable idna-check-labels)

  (defrule idna-process-of-ignore-invalid-punycode
    (b* ((with (idna-options std3 hyphens check-bidi joiners transitional
                             t dns))
         (without (idna-options std3 hyphens check-bidi joiners transitional
                                nil dns))
         ((mv cps1 errors1) (idna-process cps with ver))
         ((mv cps2 errors2) (idna-process cps without ver)))
      (and (equal cps1 cps2)
           (iff (consp errors1) (consp errors2))))
    :enable idna-process)

  (defrule idna-to-ascii-of-ignore-invalid-punycode
    (b* ((with (idna-options std3 hyphens check-bidi joiners transitional
                             t dns))
         (without (idna-options std3 hyphens check-bidi joiners transitional
                                nil dns))
         ((mv cps1 errors1) (idna-to-ascii cps with ver))
         ((mv cps2 errors2) (idna-to-ascii cps without ver)))
      (and (equal cps1 cps2)
           (iff (consp errors1) (consp errors2))))
    :enable idna-to-ascii)

  (defrulel idna-ignore-invalid-punycode-example-at-version-fix
    (b* ((ver (version-fix ver))
         (options (change-idna-options (idna-test-options nil)
                                       :ignore-invalid-punycode t)))
      (and (equal (mv-list 2 (punycode-decode (acl2::string=>nats "a")))
                  (list t '(#x80)))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--a.com") options ver))
                  (list '(#x80 #x2E #x63 #x6F #x6D) '(:v7)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule idna-ignore-invalid-punycode-example
    (b* ((options (change-idna-options (idna-test-options nil)
                                       :ignore-invalid-punycode t)))
      (and (equal (mv-list 2 (punycode-decode (acl2::string=>nats "a")))
                  (list t '(#x80)))
           (equal (mv-list 2 (idna-to-unicode
                              (acl2::string=>nats "xn--a.com") options ver))
                  (list '(#x80 #x2E #x63 #x6F #x6D) '(:v7)))))
    :rule-classes nil
    :use idna-ignore-invalid-punycode-example-at-version-fix))
