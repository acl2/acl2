; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "abstract-syntax-trees")
(include-book "unicode-characters")

(include-book "std/strings/letter-uscore-chars" :dir :system)

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ preprocessor-lexemes
  :parents (preprocessor)
  :short "Lexemes used by the preprocessor."
  :long
  (xdoc::topstring
   (xdoc::p
    "These include not only preprocessing tokens,
     but also comments and white space (including new lines).")
   (xdoc::p
    "We introduce fixtypes for lexemes,
     along with operations on them.")
   (xdoc::p
    "Some of the predicates that we define are on optional lexemes,
     rather than on lexemes.
     This makes certain checks more convenient,
     because the functions to read lexemes return optional lexemes,
     with @('nil') representing no lexeme, i.e. end of file."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum pnumber
  :short "Fixtype of preprocessing numbers [C17:6.4.8] [C23:6.4.9]."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is like an abstract syntax for preprocessing numbers,
     corresponding to the rule for @('pp-number') in the ABNF grammar.
     We need to capture their structure, in order to do preprocessing.")
   (xdoc::p
    "The only difference between the C17 and C23 grammar rules is that
     the latter allows an optional single quote
     between a preprocessing number and a digit or non-digit.
     So C17 is a special case in which there is never such a quote.
     Note that, in the ABNF grammar rules,
     @('identifier-continue') in C23 is equivalent to
     either a @('digit') or @('nondigit'),
     and that @('identifier-nondigit') in C17 is equivalen to @('nodigit')."))
  (:digit ((digit character
                  :reqfix (if (dec-digit-char-p digit)
                              digit
                            #\0)))
   :require (dec-digit-char-p digit))
  (:dot-digit ((digit character
                      :reqfix (if (dec-digit-char-p digit)
                                  digit
                                #\0)))
   :require (dec-digit-char-p digit))
  (:number-digit ((number pnumber)
                  (squotep bool)
                  (digit character
                         :reqfix (if (dec-digit-char-p digit)
                                     digit
                                   #\0)))
   :require (dec-digit-char-p digit))
  (:number-nondigit ((number pnumber)
                     (squotep bool)
                     (nondigit character
                               :reqfix (if (str::letter/uscore-char-p nondigit)
                                           nondigit
                                         #\_)))
   :require (str::letter/uscore-char-p nondigit))
  (:number-locase-e-sign ((number pnumber)
                          (sign sign)))
  (:number-upcase-e-sign ((number pnumber)
                          (sign sign)))
  (:number-locase-p-sign ((number pnumber)
                          (sign sign)))
  (:number-upcase-p-sign ((number pnumber)
                          (sign sign)))
  (:number-dot ((number pnumber)))
  :pred pnumberp
  :prepwork ((set-induction-depth-limit 1)
             (local (in-theory (enable fix (:e str::letter/uscore-char-p))))))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-pnumber
  :short "An irrelevant preprocessing number."
  :type pnumberp
  :body (pnumber-digit #\0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum newline
  :short "Fixtype of new lines."
  :long
  (xdoc::topstring
   (xdoc::p
    "This corresponds to the rule @('new-line') in the ABNF grammar.
     Our preprocessor does not collapse them into a single new-line
     because it preserves white space, which includes new lines."))
  (:lf ())
  (:cr ())
  (:crlf ())
  :pred newlinep)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-newline
  :short "An irrelevant new line."
  :type newlinep
  :body (newline-lf))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum plexeme
  :short "Fixtype of preprocessing lexemes."
  :long
  (xdoc::topstring
   (xdoc::p
    "This consists of preprocessing tokens [C17:6.4] [C17:A.1.1],
     with the addition of comments and white space:
     these are all the preprocessing lexemes,
     although [C17] does not use the word `lexeme'.")
   (xdoc::p
    "We reuse some of the fixtypes for ASTs here.")
   (xdoc::p
    "For identifiers, we do not use @(tsee ident) from the ASTs,
     because in the preprocessor we do not need
     the kind of flexibility discussed in @(tsee ident).
     We use directly ACL2 strings.
     Although ACL2 does not support Unicode,
     ACL2 strings are isomorphic to byte sequences,
     and can thus represent any UTF-8 sequence,
     which in fact will be also displayed as expected
     in at least some popular Lisp implementations.
     Even though currently we only support ASCII identifiers,
     if we extend that in the future (perhaps subject to options),
     we can still use ACL2 strings to represent
     UTF-8-encoded Unicode strings with some non-ASCII characters.
     In the event that we extend our syntax for tools to
     some different character set than Unicode,
     we should be able to map that character set to Unicode.")
   (xdoc::p
    "A preprocessing lexeme for an identifier also includes
     a list of identifiers that describe the ``provenance'' of the identifier,
     namely the names of the macros whose expansion has led to
     the generation of this lexeme.
     This provenance list is empty for identifiers that occur in the file,
     but it is non-empty for identifiers generated by macro expansion.
     The order of the list is unimportant, and the list may have duplicates;
     it is treated as a set.
     We use a list with possible repetitions, instead of an oset,
     because the only operations we perform on it are
     adding elements (via @(tsee cons) or @(tsee append))
     and checking membership (via @(tsee member-equal)).")
   (xdoc::p
    "The @(':other') summand corresponds to
     the last alternative in the ABNF grammar rule for @('preprocessing-token'),
     as well as the prose description of the rule in [C17].
     It consists of the code of the Unicode character.")
   (xdoc::p
    "For (block and line) comments, we include the content,
     consisting of the codes of the Unicode characters.
     For block comments, these are all the characters
     from just after the opening @('/*') to just before the closing @('*/').
     For line comments, these are all the characters
     from just after the opening @('//') to just before the closing new line;
     recall that line comments exclude the ending new line [C17:6.4.9/2].")
   (xdoc::p
    "We keep the information about the three possible kinds of new-line,
     and of all other white space characters,
     according to the ABNF grammar rule for @('white-space-character').
     Since spaces (code 32) often occur in consecutive chunks,
     we represent them more efficiently as chunks, via positive counts."))
  (:header ((name header-name)))
  (:ident ((ident string)
           (provenance string-list)))
  (:number ((number pnumber)))
  (:char ((const cconst)))
  (:string ((literal stringlit)))
  (:punctuator ((punctuator string)))
  (:other ((char unichar)))
  (:block-comment ((content unichar-list)))
  (:line-comment ((content unichar-list)))
  (:newline ((chars newline)))
  (:spaces ((count pos)))
  (:horizontal-tab ())
  (:vertical-tab ())
  (:form-feed ())
  :pred plexemep)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-plexeme
  :short "An irrelevant preprocessing lexeme."
  :type plexemep
  :body (plexeme-ident "irrelevant" nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defoption plexeme-option
  plexeme
  :short "Fixtype of optional preprocessing lexemes."
  :pred plexeme-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist plexeme-list
  :short "Fixtype of lists of preprocessing lexemes."
  :elt-type plexeme
  :true-listp t
  :elementp-of-nil nil
  :pred plexeme-listp

  ///

  (defruled true-listp-when-plexeme-listp
    (implies (plexeme-listp x)
             (true-listp x))
    :induct t
    :enable plexeme-listp)

  (defruled cdr-of-plexeme-list-fix
    (equal (cdr (plexeme-list-fix x))
           (plexeme-list-fix (cdr x)))
    :enable plexeme-list-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist plexeme-option-list
  :short "Fixtype of lists of optional preprocessing lexemes."
  :elt-type plexeme-option
  :true-listp t
  :elementp-of-nil t
  :pred plexeme-option-listp

  ///

  (defrule plexeme-option-listp-when-plexeme-listp
    (implies (plexeme-listp x)
             (plexeme-option-listp x))
    :induct t
    :enable plexeme-option-listp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-tokenp ((lexeme plexemep))
  :returns (yes/no booleanp)
  :short "Check if a preprocessing lexeme is a token."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is according to the grammar rule for <i>preprocessing-token</i>
     [C17:6.4] [C17:A.1.1]."))
  (and (member-eq (plexeme-kind lexeme)
                  '(:header
                    :ident
                    :number
                    :char
                    :string
                    :punctuator
                    :other))
       t)

  ///

  (defruled plexeme-tokenp-alt-def
    (equal (plexeme-tokenp lexeme)
           (not (member-eq (plexeme-kind lexeme)
                           '(:block-comment
                             :line-comment
                             :newline
                             :spaces
                             :horizontal-tab
                             :vertical-tab
                             :form-feed))))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist plexeme-list-tokenp (x)
  :guard (plexeme-listp x)
  :short "Check if every preprocessing lexeme in a list is a token."
  (plexeme-tokenp x)
  :elementp-of-nil t
  ///
  (fty::deffixequiv plexeme-list-tokenp
    :args ((x plexeme-listp))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist plexeme-list-not-tokenp (x)
  :guard (plexeme-listp x)
  :short "Check if no preprocessing lexeme in a list is a token."
  (plexeme-tokenp x)
  :negatedp t
  :elementp-of-nil t
  ///
  (fty::deffixequiv plexeme-list-not-tokenp
    :args ((x plexeme-listp))))

;;;;;;;;;;;;;;;;;;;;

(define plexeme?-tokenp ((lexeme? plexeme-optionp))
  :returns (yes/no booleanp)
  :short "Check if an optional preprocessing lexeme is a token."
  (and lexeme?
       (plexeme-tokenp lexeme?))
  :inline t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-token/newline-p ((lexeme plexemep))
  :returns (yes/no booleanp)
  :short "Check if a preprocessing lexeme is a token or a new line."
  :long
  (xdoc::topstring
   (xdoc::p
    "During preprocessing, new-line characters are significant:
     see grammar rules in [C17:6.10/1].
     Preprocessing is largely line-oriented.
     In our preprocessor, new-line characters are captured as new-line lexemes
     (see @(tsee plexeme))."))
  (or (plexeme-tokenp lexeme)
      (plexeme-case lexeme :newline)))

;;;;;;;;;;;;;;;;;;;;

(std::deflist plexeme-list-token/newline-p (x)
  :guard (plexeme-listp x)
  :short "Check if every preprocessing lexeme in a list is a token or new line."
  (plexeme-token/newline-p x)
  :elementp-of-nil t
  ///
  (fty::deffixequiv plexeme-list-token/newline-p
    :args ((x plexeme-listp))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist plexeme-list-not-token/newline-p (x)
  :guard (plexeme-listp x)
  :short "Check if no preprocessing lexeme in a list is a token or new line."
  (plexeme-token/newline-p x)
  :negatedp t
  :elementp-of-nil t
  ///
  (fty::deffixequiv plexeme-list-not-token/newline-p
    :args ((x plexeme-listp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme?-endlinep ((lexeme? plexeme-optionp) (gcc/clang booleanp))
  :returns (yes/no booleanp)
  :short "Check if an optional preprocessing lexeme is an end of line."
  :long
  (xdoc::topstring
   (xdoc::p
    "The boolean flag passed as input says whether
     GCC or Clang extensions are enabled or not.
     If these extensions are not enabled,
     the C standard requires files to end with new line,
     i.e. a line cannot be ended by the end of file:
     see phase 3 in [C17:5.2.1.2].
     However, GCC relaxes this requirement "
    (xdoc::ahref "https://gcc.gnu.org/onlinedocs/cpp/Initial-processing.html"
                 "[CPPM:1.2]")
    ", and Clang expressly aims to be compatible with GCC as much as possible.
     Thus, if GCC or Clang extensions are enabled,
     we regard both new line and end of file (i.e. @('nil'))
     as line endings;
     if the extensions are not enabled, only new line."))
  (or (and lexeme?
           (plexeme-case lexeme? :newline))
      (and gcc/clang
           (not lexeme?))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-token/space-p ((lexeme plexemep))
  :returns (yes/no booleanp)
  :short "Check if a preprocessing lexeme is a token or a (single) space."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is used to represent, and facilitate comparison of,
     replacement lists of macros, as explained in more detail elsewhere."))
  (or (plexeme-tokenp lexeme)
      (and (plexeme-case lexeme :spaces)
           (equal (plexeme-spaces->count lexeme) 1))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist plexeme-list-token/space-p (x)
  :guard (plexeme-listp x)
  :short "Check if every preprocessing lexeme in a list
          is a token or (single) space."
  (plexeme-token/space-p x)
  :elementp-of-nil t
  ///
  (fty::deffixequiv plexeme-list-token/space-p
    :args ((x plexeme-listp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-commentp ((lexeme plexemep))
  :returns (yes/no booleanp)
  :short "Check if a preprocessing lexeme is a (block or line) comment."
  (and (member-eq (plexeme-kind lexeme) '(:block-comment :line-comment)) t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme?-identp ((lexeme? plexeme-optionp))
  :returns (yes/no booleanp)
  :short "Check if an optional preprocessing lexeme is an identifier."
  (and lexeme?
       (plexeme-case lexeme? :ident))
  :inline t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-punctuatorp ((lexeme plexemep) (punctuator stringp))
  :returns (yes/no booleanp)
  :short "Check if a preprocessing lexeme is a given punctuator."
  (and (plexeme-case lexeme :punctuator)
       (equal (plexeme-punctuator->punctuator lexeme)
              (str-fix punctuator))))

;;;;;;;;;;;;;;;;;;;;

(define plexeme?-punctuatorp ((lexeme? plexeme-optionp) (punctuator stringp))
  :returns (yes/no booleanp)
  :short "Check if an optional preprocessing lexeme is a specific punctuator."
  (and lexeme?
       (plexeme-punctuatorp lexeme? punctuator))
  :inline t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-hashp ((lexeme plexemep))
  :returns (yes/no booleanp)
  :short "Check if a preprocessing lexeme is a hash."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check if the lexeme is the punctuator @('#'),
     or also if the lexeme is the digraph @('%:') [C17:6.4.6/3]."))
  (and (plexeme-case lexeme :punctuator)
       (b* ((string (plexeme-punctuator->punctuator lexeme)))
         (or (equal string "#")
             (equal string "%:")))))

;;;;;;;;;;;;;;;;;;;;

(define plexeme?-hashp ((lexeme? plexeme-optionp))
  :returns (yes/no booleanp)
  :short "Check if an optional preprocessing lexeme is a hash."
  (and lexeme?
       (plexeme-hashp lexeme?))
  :inline t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-hashhashp ((lexeme plexemep))
  :returns (yes/no booleanp)
  :short "Check if a preprocessing lexeme is a double hash."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check if the lexeme is the punctuator @('##'),
     or also if the lexeme is the digraph @('%:%:') [C17:6.4.6/3]."))
  (and (plexeme-case lexeme :punctuator)
       (b* ((string (plexeme-punctuator->punctuator lexeme)))
         (or (equal string "##")
             (equal string "%:%:")))))

;;;;;;;;;;;;;;;;;;;;

(define plexeme?-hashhashp ((lexeme? plexeme-optionp))
  :returns (yes/no booleanp)
  :short "Check if an optional preprocessing lexeme is a double hash."
  (and lexeme?
       (plexeme-hashhashp lexeme?))
  :inline t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexemes-without-comments ((lexemes plexeme-listp))
  :returns (new-lexemes plexeme-listp)
  :short "Remove all the comments from a list of lexemes."
  (b* (((when (endp lexemes)) nil)
       (lexeme (car lexemes)))
    (if (plexeme-commentp lexeme)
        (plexemes-without-comments (cdr lexemes))
      (cons (plexeme-fix lexeme) (plexemes-without-comments (cdr lexemes))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexemes-without-nontokens ((lexemes plexeme-listp))
  :returns (new-lexemes plexeme-listp)
  :short "Remove all the non-tokens from a list of lexemes."
  (b* (((when (endp lexemes)) nil)
       (lexeme (car lexemes)))
    (if (plexeme-tokenp lexeme)
        (cons (plexeme-fix lexeme) (plexemes-without-nontokens (cdr lexemes)))
      (plexemes-without-nontokens (cdr lexemes))))

  ///

  (defret plexeme-list-tokenp-of-plexemes-without-nontokens
    (plexeme-list-tokenp new-lexemes)
    :hints (("Goal" :induct t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexeme-add-provenance ((prov string-listp) (lexeme plexemep))
  :returns (new-lexeme plexemep)
  :short "Add to the provenance of a lexeme, if it is an identifier."
  (if (plexeme-case lexeme :ident)
      (b* ((old-prov (plexeme-ident->provenance lexeme))
           (new-prov (append (string-list-fix prov) old-prov)))
        (change-plexeme-ident lexeme :provenance new-prov))
    (plexeme-fix lexeme)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define plexemes-add-provenance ((prov string-listp) (lexemes plexeme-listp))
  :returns (new-lexemes plexeme-listp)
  :short "Add to the provenance of all the identifiers in a list of lexemes."
  (cond ((endp lexemes) nil)
        (t (cons (plexeme-add-provenance prov (car lexemes))
                 (plexemes-add-provenance prov (cdr lexemes))))))
