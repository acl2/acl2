; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "token-tree-printer")
(include-book "parser-entry-points")

(include-book "kestrel/file-io-light/write-bytes-to-file" :dir :system)

(local (include-book "kestrel/typed-lists-light/nat-listp" :dir :system))

; See lexer.lisp for why :no-function nil (fty::reserrf uses __function__).
(acl2::controlled-configuration :no-function nil)

; These rules bridge the fty::defresult idiom to the underlying types,
; as in tokenizer.lisp and source-units.lisp.
(local (in-theory (enable acl2::nat-listp-when-result-not-error
                          byte-listp-when-result-not-error
                          token-tree-listp-when-result-not-error
                          source-textp-when-result-not-error
                          source-unitp-when-result-not-error
                          parsed-unitp-when-result-not-error
                          cratep-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ printer
  :parents (syntax-for-tools)
  :short "Printing Rust abstract syntax trees as text."
  :long
  (xdoc::topstring
   (xdoc::p
    "A text is a print of a crate,
     in an edition and a version of Rust (see @(see rust::versions)),
     when the crate is grammatical,
     has no lifetime or label whose name is reserved in the edition,
     and has token trees that glue to those of the text
     (see @(tsee print-of-crate-p)).
     This says what printing a crate is with the specification alone:
     the lexer and the tokenizer, the predicates of grammaticality,
     and the tokens of a tree; the parser has no part in it.
     Gluing is in it because a tree has two tokens
     where its text may have one:
     the tokens of the type @('Vec<Vec<u8>>') end with two @('>'),
     and the text that ends with @('>>') is a print of it.")
   (xdoc::p
    "Only the tokens that the syntax makes are glued.
     The token trees that a crate holds as they are,
     the input of a macro invocation and of an attribute
     and the body of a macro definition,
     are those of the text, but for spans
     (see @(tsee marked-token-tree-list-glues-p)):
     @('m!(a >> b)') and @('m!(a > > b)') are two crates,
     and each text is a print of its own crate and not of the other.")
   (xdoc::p
    "A text parses to a crate when the parser,
     applied to the text in the edition and the version,
     returns that crate
     but for the node information (see @(tsee parses-to-crate-p)).
     The functions that parse a source unit also reject the constructs
     that the version, in the edition, does not allow
     (see @(see version-restrictions)).
     That check is not in @(tsee print-of-crate-p),
     as it looks at the spans of the crate
     (see @(tsee impl-lifetime-restricted)),
     which are those of the text only in the crate
     that the parser returns.
     A crate that has such a construct has a print,
     which does not parse to it.")
   (xdoc::p
    "The printers of this book return a text
     only after checking it in both ways:
     it is a print of the crate, and it parses to the crate.
     So the round trips hold of what they return, by construction:
     the text that is printed of a crate parses to that crate
     (see @(tsee print-crate)),
     and the crate that it parses to is printed as the same text
     (see @(tsee print-crate-of-parse-text-of-print-crate)).
     They do not rely on theorems about the parser.
     The checks are what a printer does until such theorems are there:
     the soundness of the parser says that the first check succeeds
     on the text that a crate was parsed from,
     and its completeness, with the theorem of the plain print of tokens,
     that both succeed on the plain print of a printable crate.")
   (xdoc::p
    "@(tsee print-crate) prints a crate alone.
     Its text is the plain print of the tokens of the crate
     (see @(tsee token-tree-list-plain-print)):
     it has no layout.
     It does not look at node information,
     which is erased first.")
   (xdoc::p
    "@(tsee print-parsed-unit) prints a parsed source unit
     (see @(tsee parsed-unit)), which is a source unit with a crate.
     If the text of the source unit passes the two checks for the crate,
     which it does when the crate is the one that was parsed from it,
     the result is that text, as it was written,
     with its whitespace and its comments;
     @(tsee print-parsed-unit-to-bytes) then gives the bytes of the file.
     Otherwise the crate is printed alone.")
   (xdoc::p
    "@(tsee print-crate-to-bytes) gives the bytes of a file
     with the print of a crate alone;
     @(tsee print-parsed-unit-to-file) and @(tsee print-crate-to-file)
     write the bytes to a file."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What printing a crate is.

(define print-of-crate-p ((text nat-listp)
                          (crate cratep)
                          (edition rust::editionp)
                          (version rust::versionp))
  :returns (yes/no booleanp)
  :short "Check if a text is a print of a crate,
          in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text has token trees in the edition and the version
     (see @(tsee text-token-trees));
     the crate is grammatical (see @(tsee crate-grammaticalp));
     it has no lifetime or label whose name is reserved in the edition
     (see @(see reserved-lifetimes));
     and its token trees (see @(tsee crate-token-trees))
     glue to those of the text
     (see @(tsee marked-token-tree-list-glues-p)).")
   (xdoc::p
    "The node information of the crate has no part in this,
     but for the spans of the tokens that it holds, which gluing ignores."))
  (b* ((trees (text-token-trees text edition version)))
    (and (not (reserrp trees))
         (crate-grammaticalp crate)
         (not (consp (crate-reserved-lifetimes crate edition)))
         (marked-token-tree-list-glues-p (crate-token-trees crate) trees))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define parse-text ((text nat-listp)
                    (edition rust::editionp)
                    (version rust::versionp))
  :returns (parsed parsed-unit-resultp)
  :short "Parse a text, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is that of a source file, as a list of code points.
     It is taken as it is, as a source text without a byte order mark
     and without carriage returns removed (see @(tsee source-text)),
     and it is lexed, tokenized, and parsed
     (see @(tsee parse-source-text)).
     The source unit of the result has the empty label."))
  (parse-source-text (make-source-text :text text :bom nil :crs nil)
                     edition
                     version
                     ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define parses-to-crate-p ((text nat-listp)
                           (crate cratep)
                           (edition rust::editionp)
                           (version rust::versionp))
  :returns (yes/no booleanp)
  :short "Check if a text parses to a crate, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The parser returns a crate of the text (see @(tsee parse-text)),
     which is the given one but for the node information:
     the two have the same erasure (see @(see abstract-syntax-erasure))."))
  (b* ((parsed (parse-text text edition version)))
    (and (not (reserrp parsed))
         (equal (crate-erase-info (parsed-unit->crate parsed))
                (crate-erase-info crate)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Printing a crate alone.

(define print-crate ((crate cratep)
                     (edition rust::editionp)
                     (version rust::versionp))
  :returns (text acl2::nat-list-resultp)
  :short "Print a crate, in an edition and a version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The node information of the crate is erased,
     and the text is the plain print of the plain token trees of the result
     (see @(tsee crate-plain-token-trees)
     and @(tsee token-tree-list-plain-print)).
     The text is returned if it is a print of the crate without its
     node information (see @(tsee print-of-crate-p))
     and it parses to the crate (see @(tsee parses-to-crate-p)).")
   (xdoc::p
    "Otherwise the result is an error, which says why:
     the crate is not grammatical;
     it has a lifetime or a label, which the error holds,
     whose name is reserved in the edition;
     it has a token, which the error holds, that is not printable
     in the edition and the version (see @(tsee token-printable-p));
     the text does not parse, with the syntax error of the parser,
     as when the crate has a construct
     that the version, in the edition, does not allow
     (see @(see version-restrictions));
     or one of the two checks fails for another reason.")
   (xdoc::p
    "So the crate is used only through its erasure:
     two crates that differ in their node information alone
     are printed as the same text."))
  (b* ((erased (crate-erase-info crate))
       (trees (crate-plain-token-trees erased))
       (text (token-tree-list-plain-print trees))
       ((when (and (print-of-crate-p text erased edition version)
                   (parses-to-crate-p text crate edition version)))
        text)
       ((unless (crate-grammaticalp erased))
        (reserrf (list :not-grammatical)))
       (reserved (crate-reserved-lifetimes erased edition))
       ((when (consp reserved))
        (reserrf (list :reserved-lifetime (car reserved))))
       ((mv foundp token)
        (first-unprintable-token
         (token+span-list->token-list (token-tree-list->tokens trees))
         edition
         version))
       ((when foundp)
        (reserrf (list :unprintable-token token)))
       ((unless (print-of-crate-p text erased edition version))
        (reserrf (list :plain-print-is-not-a-print)))
       (parsed (parse-text text edition version))
       ((when (reserrp parsed))
        (reserrf (list :plain-print-does-not-parse
                       (error->syntax-error parsed)))))
    (reserrf (list :plain-print-parses-to-another-crate)))

  ///

  (defret parses-to-crate-p-of-print-crate
    (implies (not (reserrp text))
             (parses-to-crate-p text crate edition version)))

  (defret print-of-crate-p-of-print-crate
    (implies (not (reserrp text))
             (print-of-crate-p text (crate-erase-info crate) edition version)))

  (std::defretd print-crate-when-not-error
    (implies (not (reserrp text))
             (equal text
                    (token-tree-list-plain-print
                     (crate-plain-token-trees (crate-erase-info crate))))))

  (defruled print-crate-when-same-erasure
    (implies (equal (crate-erase-info crate1)
                    (crate-erase-info crate))
             (equal (print-crate crate1 edition version)
                    (print-crate crate edition version)))
    :enable parses-to-crate-p))

;;;;;;;;;;;;;;;;;;;;

(defrule print-crate-of-parse-text-of-print-crate
  :parents (print-crate)
  :short "The round trip and a half:
          a crate is printed, the text is parsed,
          and the crate that it parses to is printed as the same text."
  :long
  (xdoc::topstring
   (xdoc::p
    "If @(tsee print-crate) returns a text for a crate,
     the text parses, and the crate of the result,
     which is the first one but for the node information,
     is printed as that text."))
  (b* ((text (print-crate crate edition version))
       (parsed (parse-text text edition version)))
    (implies (not (reserrp text))
             (and (not (reserrp parsed))
                  (equal (crate-erase-info (parsed-unit->crate parsed))
                         (crate-erase-info crate))
                  (equal (print-crate (parsed-unit->crate parsed)
                                      edition
                                      version)
                         text))))
  :use (parses-to-crate-p-of-print-crate
        (:instance print-crate-when-same-erasure
                   (crate1 (parsed-unit->crate
                            (parse-text (print-crate crate edition version)
                                        edition
                                        version)))))
  :enable parses-to-crate-p
  :disable parses-to-crate-p-of-print-crate)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Printing a parsed source unit.

(define parsed-unit-text-is-print-p ((parsed parsed-unitp))
  :returns (yes/no booleanp)
  :short "Check if the text of a parsed source unit
          is a print of its crate and parses to it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text, the edition, and the version are those of the source unit
     (see @(tsee print-of-crate-p) and @(tsee parses-to-crate-p)).
     The text is lexed again:
     the lexemes of the source unit are not relied on.")
   (xdoc::p
    "This holds of the parsed source unit that the parser returns
     if the text is a print of the crate that it was parsed to,
     which the soundness of the parser says
     (see @(tsee print-parsed-unit-of-parse-source-text)).
     It holds too if the node information of the crate was changed
     and nothing else of the crate.
     It does not hold if the crate was changed otherwise."))
  (b* (((parsed-unit parsed))
       (text (source-unit-text parsed.unit))
       (edition (source-unit->edition parsed.unit))
       (version (source-unit->version parsed.unit)))
    (and (print-of-crate-p text parsed.crate edition version)
         (parses-to-crate-p text parsed.crate edition version))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-parsed-unit ((parsed parsed-unitp))
  :returns (text acl2::nat-list-resultp)
  :short "Print a parsed source unit."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the text of the source unit is a print of the crate
     and parses to it (see @(tsee parsed-unit-text-is-print-p)),
     the result is that text.
     Otherwise the crate is printed alone,
     in the edition and the version of the source unit
     (see @(tsee print-crate)).")
   (xdoc::p
    "Either way, a text that is returned parses to the crate."))
  (b* (((parsed-unit parsed))
       ((when (parsed-unit-text-is-print-p parsed))
        (source-unit-text parsed.unit)))
    (print-crate parsed.crate
                 (source-unit->edition parsed.unit)
                 (source-unit->version parsed.unit)))

  ///

  (defret parses-to-crate-p-of-print-parsed-unit
    (implies (not (reserrp text))
             (parses-to-crate-p text
                                (parsed-unit->crate parsed)
                                (source-unit->edition
                                 (parsed-unit->unit parsed))
                                (source-unit->version
                                 (parsed-unit->unit parsed))))
    :hints (("Goal" :in-theory (enable parsed-unit-text-is-print-p)))))

;;;;;;;;;;;;;;;;;;;;

; The crate that the parser returns of a source text
; depends on the text alone:
; not on the label, nor on the byte order mark and the carriage returns
; that the source text records.

(defruledl parse-text-of-source-text->text
  (b* ((parsed (parse-source-text source edition version label))
       (parsed0 (parse-text (source-text->text source) edition version)))
    (implies (not (reserrp parsed))
             (and (not (reserrp parsed0))
                  (equal (parsed-unit->crate parsed0)
                         (parsed-unit->crate parsed)))))
  :enable (parse-text
           parse-source-text
           source-unit-from-source-text
           parse-source-unit
           source-unit-token-trees
           source-unit-tokens
           not-reserrp-when-source-unitp
           not-reserrp-when-parsed-unitp))

(defruledl source-unit->edition-of-parse-source-text
  (b* ((parsed (parse-source-text source edition version label)))
    (implies (not (reserrp parsed))
             (equal (source-unit->edition (parsed-unit->unit parsed))
                    (rust::edition-fix edition))))
  :enable (parse-source-text
           source-unit-from-source-text
           not-reserrp-when-source-unitp
           not-reserrp-when-parsed-unitp))

(defruledl source-unit->version-of-parse-source-text
  (b* ((parsed (parse-source-text source edition version label)))
    (implies (not (reserrp parsed))
             (equal (source-unit->version (parsed-unit->unit parsed))
                    (rust::version-fix version))))
  :enable (parse-source-text
           source-unit-from-source-text
           not-reserrp-when-source-unitp
           not-reserrp-when-parsed-unitp))

(defruled parsed-unit-text-is-print-p-of-parse-source-text
  :parents (parsed-unit-text-is-print-p)
  :short "The text of a parsed source unit that the parser returns
          parses to its crate:
          what remains to check is that it is a print of the crate."
  (b* ((parsed (parse-source-text source edition version label)))
    (implies (not (reserrp parsed))
             (equal (parsed-unit-text-is-print-p parsed)
                    (print-of-crate-p (source-text->text source)
                                      (parsed-unit->crate parsed)
                                      edition
                                      version))))
  :enable (parsed-unit-text-is-print-p
           parses-to-crate-p
           source-unit-text
           source-unit->edition-of-parse-source-text
           source-unit->version-of-parse-source-text)
  :use parse-text-of-source-text->text)

(defrule print-parsed-unit-of-parse-source-text
  :parents (print-parsed-unit)
  :short "The round trip from a text:
          a source text is parsed,
          and the parsed source unit is printed as the text."
  :long
  (xdoc::topstring
   (xdoc::p
    "This holds if the text is a print of the crate that it parses to
     (see @(tsee print-of-crate-p)),
     which the soundness of the parser says of every text that parses.
     The other check is not a hypothesis:
     the text parses to the crate that it was parsed to."))
  (b* ((parsed (parse-source-text source edition version label)))
    (implies (and (not (reserrp parsed))
                  (print-of-crate-p (source-text->text source)
                                    (parsed-unit->crate parsed)
                                    edition
                                    version))
             (equal (print-parsed-unit parsed)
                    (source-text->text source))))
  :enable (print-parsed-unit
           source-unit-text
           parsed-unit-text-is-print-p-of-parse-source-text))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define text-to-file-bytes ((text nat-listp))
  :returns (bytes byte-list-resultp)
  :short "Bytes of a file that has a given text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is encoded in UTF-8.
     The bytes are returned if they are read as that text,
     without a byte order mark and without carriage returns removed
     (see @(tsee source-text-from-bytes)).
     Otherwise the result is an error:
     the text has a code point that is not a Unicode scalar value;
     it starts with a byte order mark, which reading would remove;
     or it has a carriage return before a line feed,
     which reading would remove."))
  (b* ((bytes (code-points-to-utf-8-bytes text))
       ((when (reserrp bytes)) (reserrf-push bytes))
       ((unless (equal (source-text-from-bytes bytes)
                       (make-source-text :text text :bom nil :crs nil)))
        (reserrf (list :not-the-text-of-a-file))))
    bytes)

  ///

  (defret source-text-from-bytes-of-text-to-file-bytes
    (implies (not (reserrp bytes))
             (equal (source-text-from-bytes bytes)
                    (make-source-text :text text :bom nil :crs nil)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-parsed-unit-to-bytes ((parsed parsed-unitp))
  :returns (bytes byte-list-resultp)
  :short "Print a parsed source unit as the bytes of a file."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the text of the source unit is a print of the crate
     and parses to it (see @(tsee parsed-unit-text-is-print-p)),
     the result is the bytes of the source text of the source unit
     (see @(tsee source-text-to-bytes)),
     with its byte order mark and its carriage returns, if it had any;
     they are returned if they are read as that source text,
     which they are when the source text was read from a file.
     Otherwise the result is the bytes of the text
     that @(tsee print-parsed-unit) returns
     (see @(tsee text-to-file-bytes))."))
  (b* (((parsed-unit parsed))
       ((source-unit unit) parsed.unit)
       (bytes (source-text-to-bytes unit.source))
       ((when (and (parsed-unit-text-is-print-p parsed)
                   (not (reserrp bytes))
                   (equal (source-text-from-bytes bytes) unit.source)))
        bytes)
       (text (print-parsed-unit parsed))
       ((when (reserrp text)) (reserrf-push text)))
    (text-to-file-bytes text)))

;;;;;;;;;;;;;;;;;;;;

(defrule print-parsed-unit-to-bytes-of-parse-bytes
  :parents (print-parsed-unit-to-bytes)
  :short "The round trip from a file:
          the bytes of a file are parsed,
          and the parsed source unit is printed as those bytes."
  :long
  (xdoc::topstring
   (xdoc::p
    "This holds if the text of the file
     is a print of the crate that it parses to
     (see @(tsee print-parsed-unit-of-parse-source-text)).
     The bytes that come back are all those of the file:
     its whitespace and its comments,
     its byte order mark and its carriage returns."))
  (b* ((parsed (parse-bytes bytes edition version label)))
    (implies (and (not (reserrp parsed))
                  (print-of-crate-p (source-text->text
                                     (source-text-from-bytes bytes))
                                    (parsed-unit->crate parsed)
                                    edition
                                    version))
             (equal (print-parsed-unit-to-bytes parsed)
                    (byte-list-fix bytes))))
  :enable (print-parsed-unit-to-bytes
           parse-bytes
           parsed-unit-text-is-print-p-of-parse-source-text
           not-reserrp-when-byte-listp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-crate-to-bytes ((crate cratep)
                              (edition rust::editionp)
                              (version rust::versionp))
  :returns (bytes byte-list-resultp)
  :short "Print a crate, in an edition and a version,
          as the bytes of a file."
  :long
  (xdoc::topstring
   (xdoc::p
    "The crate is printed alone (see @(tsee print-crate)),
     and the result is the bytes of a file that has that text
     (see @(tsee text-to-file-bytes)).
     The text has no line feed after its last token."))
  (b* ((text (print-crate crate edition version))
       ((when (reserrp text)) (reserrf-push text)))
    (text-to-file-bytes text)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Printing to a file.

(defruledl unsigned-byte-listp-8-is-byte-listp
  (equal (acl2::unsigned-byte-listp 8 x)
         (byte-listp x))
  :induct t
  :enable (acl2::unsigned-byte-listp byte-listp bytep))

(define write-file-bytes ((bytes byte-listp) (path stringp) state)
  :returns (mv (error fty::reserr-optionp) state)
  :short "Write bytes to a file."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file is created, or its content is replaced.
     The result is @('nil'), or an error if the file cannot be written.
     A relative path is relative to
     the connected book directory (see @(tsee cbd))."))
  (b* ((path (str-fix path))
       ((mv erp state) (acl2::write-bytes-to-file (byte-list-fix bytes)
                                                  path
                                                  'write-file-bytes
                                                  state))
       ((when erp) (mv (reserrf (list :cannot-write-file path)) state)))
    (mv nil state))
  :guard-hints
  (("Goal" :in-theory (enable unsigned-byte-listp-8-is-byte-listp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-parsed-unit-to-file ((parsed parsed-unitp)
                                   (path stringp)
                                   state)
  :returns (mv (error fty::reserr-optionp) state)
  :short "Print a parsed source unit to a file."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bytes that @(tsee print-parsed-unit-to-bytes) returns
     are written to the file (see @(tsee write-file-bytes)).
     The result is @('nil'), or an error
     if the parsed source unit is not printed
     or the file cannot be written.")
   (xdoc::p
    "A parsed source unit that the parser returned of a file,
     printed to another file, gives a file with the same bytes."))
  (b* ((bytes (print-parsed-unit-to-bytes parsed))
       ((when (reserrp bytes)) (mv (reserrf-push bytes) state)))
    (write-file-bytes bytes path state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-crate-to-file ((crate cratep)
                             (edition rust::editionp)
                             (version rust::versionp)
                             (path stringp)
                             state)
  :returns (mv (error fty::reserr-optionp) state)
  :short "Print a crate, in an edition and a version, to a file."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bytes that @(tsee print-crate-to-bytes) returns
     are written to the file (see @(tsee write-file-bytes)).
     The result is @('nil'), or an error
     if the crate is not printed or the file cannot be written."))
  (b* ((bytes (print-crate-to-bytes crate edition version))
       ((when (reserrp bytes)) (mv (reserrf-push bytes) state)))
    (write-file-bytes bytes path state)))
