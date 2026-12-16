; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "files")
(include-book "grammar-characters")
(include-book "unambiguity")
(include-book "ascii-identifiers")

(include-book "kestrel/utilities/strings/strings-codes" :dir :system)

(local (include-book "kestrel/arithmetic-light/ash" :dir :system))
(local (include-book "kestrel/bv/logand" :dir :system))
(local (include-book "kestrel/bv/logior" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(local (in-theory (enable* abstract-syntax-aidentp-rules)))
(local (in-theory (enable* abstract-syntax-unambp-rules)))

(local (include-book "kestrel/built-ins/disable" :dir :system))
(local (acl2::disable-most-builtin-logic-defuns))
(local (acl2::disable-builtin-rewrite-rules-for-defaults))
(set-induction-depth-limit 0)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled grammar-character-p-when-letter/digit/uscore-char-p
  (implies (str::letter/digit/uscore-char-p char)
           (grammar-character-p (char-code char)))
  :enable (str::letter/digit/uscore-char-p
           grammar-character-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled grammar-character-listp-when-letter/digit/uscore-charlist-p
  (implies (str::letter/digit/uscore-charlist-p chars)
           (grammar-character-listp (acl2::chars=>nats chars)))
  :induct t
  :enable (str::letter/digit/uscore-charlist-p
           acl2::chars=>nats))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ printer
  :parents (printing)
  :short "A printer of C from the abstract syntax."
  :long
  (xdoc::topstring
   (xdoc::p
    "We provide a (pretty-)printer that turns our "
    (xdoc::seetopic "abstract-syntax" "abstract syntax")
    " into C code, according to "
    (xdoc::seetopic "concrete-syntax" "our concrete syntax formulation")
    ". This printer is relatively simple initially,
     but we will make it more feature-rich in the future.")
   (xdoc::p
    "Our abstract syntax is broader than the concrete syntax,
     in the sense that it represents more constructs
     than allowed by the concrete syntax.
     For instance, identifiers in the abstract syntax can be anything
     (for the reasons explained in @(tsee ident)),
     but they follow certain restrictions in the concrete syntax.
     We plan to define, and use in the printer as guards,
     predicates over the abstract syntax that check whether
     the abstract syntax conforms to the concrete syntax.
     For now, we use run-time checks, where needed,
     to ensure that the abstract syntax matches the concrete syntax;
     in some cases we actually use weaker checks.
     If these run-time checks fail, we throw hard errors,
     which is not ideal in general,
     but we want to keep the printing functions's inputs and outputs
     simpler, without using "
    (xdoc::seetopic "acl2::error-value-tuples" "error-value tuples")
    " or other forms (like "
    (xdoc::seetopic "acl2::error-triple" "error triples")
    ") needed for non-hard errors.
     After all, a printer is not supposed to fail,
     and once we have the aforementioned guards, it will never fail.
     For now, we can regard calls to the printer
     with non-compliant abstract syntax a form of internal error,
     for which hard errors are generally appropriate.
     But we use the term `misusage error' in the hard error messages,
     to reflect the fact that the printer is being misused in some sense,
     as opposed to an `internal error' which is generally used for
     situations are due to some proper implementation error."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod priopt
  :short "Fixtype of printer options."
  :long
  (xdoc::topstring
   (xdoc::p
    "This fixtype collects options that control
     various aspects of how the C code is printed.")
   (xdoc::p
    "Currently we support the following options:")
   (xdoc::ul
    (xdoc::li
     "The indentation size,
      i.e. how much each indentation level moves the starting column.
      This is measured in number of spaces, as a positive integer.")
    (xdoc::li
     "A flag saying whether conditional expressions
      nested in other conditional expressions
      should be parenthesized or not.
      For instance, whether the expression"
     (xdoc::codeblock "a ? b ? c : d : e ? f : g")
     "should be printed as"
     (xdoc::codeblock "a ? (b ? c : d) : (e ? f : g)")
     "The two expressions are equivalent due to the precedence rules of C,
      but the second one is more readable.
      If the flag is @('t'), the printer adds the parentheses."))
   (xdoc::p
    "We may add more options in the future."))
  ((indent-size pos)
   (paren-nested-conds bool))
  :pred prioptp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define default-priopt ()
  :short "Default printer options."
  :long
  (xdoc::topstring
   (xdoc::p
    "For convenience, we provide a choice of default printer options,
     in the form of this nullary function,
     which can be passed to @(tsee print-fileset).")
   (xdoc::p
    "We set the indentation size to two spaces.")
   (xdoc::p
    "We do not add parentheses around nested conditionals."))
  (make-priopt :indent-size 2
               :paren-nested-conds nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod pristate
  :short "Fixtype of printer states."
  :long
  (xdoc::topstring
   (xdoc::p
    "Our printing functions take and return printer states.")
   (xdoc::p
    "The main content of a printer state is
     the bytes that form (the data of) the file being printed,
     in reverse order, which makes extending the data more efficent
     (by @(tsee cons)ing).")
   (xdoc::p
    "We keep track of the current indentation level,
     as a natural number starting from 0 (where 0 means left margin).
     This is used to print indented code, as typical.")
   (xdoc::p
    "We keep track of the printing options (see @(tsee priopt)).
     These do not change in the course of the printing,
     but they are convenient to keep in the printing state,
     to avoid passing them around as an extra parameter.
     They are set when the printing state is initially created,
     and they never change.")
   (xdoc::p
    "We include a field specifying the C dialect.
     This printer state component is set at the beginning and never changes.")
   (xdoc::p
    "In the future, we may make printer states richer,
     in order to support more elaborate printing strategies,
     e.g. involving a specified maximum number of columns,
     for which the printing state would need to keep track of
     the current number of columns and other information.")
   (xdoc::p
    "We could look into turning the printer state into a stobj in the future,
     if efficiency is an issue."))
  ((bytes-rev byte-list)
   (indent-level nat)
   (options priopt)
   (dialect c::dialect))
  :pred pristatep
  :layout :fulltree)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define init-pristate ((options prioptp) (dialect c::dialectp))
  :returns (pstate pristatep)
  :short "Initial printer state."
  :long
  (xdoc::topstring
   (xdoc::p
    "We pass the printing options and the C dialect,
     which must be provided externally.")
   (xdoc::p
    "Initially, no data has been printed, and the indentation level is 0."))
  (make-pristate :bytes-rev nil
                 :indent-level 0
                 :options options
                 :dialect dialect)
  :hooks (:fix)

  ///

  (defret pristate->dialect-of-init-pristate
    (equal (pristate->dialect pstate)
           (c::dialect-fix dialect))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Macros to concisely express theorems saying that
; the printing functions do not modify
; the dialect component of the printer state.

(local ; for non-recursive FN
 (defmacro defret-same-dialect (fn)
   `(defret ,(packn-pos (list 'pristate->dialect-of- fn) fn)
      (equal (pristate->dialect new-pstate)
             (pristate->dialect pstate)))))

(local ; for singly recursive FN
 (defmacro defret-rec-same-dialect (fn)
   `(defret ,(packn-pos (list 'pristate->dialect-of- fn) fn)
      (equal (pristate->dialect new-pstate)
             (pristate->dialect pstate))
      :hints (("Goal" :induct t)))))

(local ; used by the macro below
 (defun defret-mut-same-dialect-fn (fns)
   (b* (((when (endp fns)) nil)
        (fn (car fns))
        (event `(defret ,(packn-pos (list 'pristate->dialect-of- fn) fn)
                  (equal (pristate->dialect new-pstate)
                         (pristate->dialect pstate))
                  :fn ,fn))
        (events (defret-mut-same-dialect-fn (cdr fns))))
     (cons event events))))

(local  ; for mutually recursive FNS
 (defmacro defret-mut-same-dialect (name fns &key hints)
   `(defret-mutual ,name
      ,@(defret-mut-same-dialect-fn fns)
      ,@(and hints (list :hints hints)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define inc-pristate-indent ((pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Increase the printer state's indentation level by one."
  (change-pristate pstate :indent-level (1+ (pristate->indent-level pstate)))
  :hooks (:fix)

  ///

  (defret-same-dialect inc-pristate-ident))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define dec-pristate-indent ((pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Decrease the printer state's indentation level by one."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that the current indentation level is not 0,
     throwing a hard error if that happens
     (which would make the level negative when decremented).
     This is an internal error: it should never happen,
     but if it may happen if there is a bug in our printer."))
  (b* ((indent-level (pristate->indent-level pstate))
       ((when (= indent-level 0))
        (raise "Internal error: ~
                attempting to decrease a zero indentation level.")
        (pristate-fix pstate)))
    (change-pristate pstate :indent-level (1- indent-level)))
  :hooks (:fix)

  ///

  (defret-same-dialect dec-pristate-ident))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-char ((char natp) (pstate pristatep))
  :guard (grammar-character-p char)
  :returns (new-pstate pristatep)
  :short "Print a character."
  :long
  (xdoc::topstring
   (xdoc::p
    "The character is supplied as its code.")
   (xdoc::p
    "We UTF-8-encode the character code into one, two, three, or four bytes.")
   (xdoc::p
    "This is the most basic printing function in our printer.
     All other printing functions call this one, directly or indirectly."))
  (b* ((bytes-rev (pristate->bytes-rev pstate))
       (encoding (cond
                  ((< char #x80) (list char))
                  ((< char #x800) (list (logior (ash char -6)
                                                #b11000000)
                                        (logior (logand char
                                                        #b00111111)
                                                #b10000000)))
                  ((< char #x10000) (list (logior (ash char -12)
                                                  #b11100000)
                                          (logior (logand (ash char -6)
                                                          #b00111111)
                                                  #b10000000)
                                          (logior (logand char
                                                          #b00111111)
                                                  #b10000000)))
                  (t (list (logior (ash char -18)
                                   #b11110000)
                           (logior (logand (ash char -12)
                                           #b00111111)
                                   #b10000000)
                           (logior (logand (ash char -6)
                                           #b00111111)
                                   #b10000000)
                           (logior (logand char
                                           #b00111111)
                                   #b10000000)))))
       (new-bytes-rev (append (rev encoding) bytes-rev))
       (new-pstate (change-pristate pstate :bytes-rev new-bytes-rev)))
    new-pstate)
  :guard-hints (("Goal" :in-theory (enable grammar-character-p
                                           bytep
                                           unsigned-byte-p
                                           integer-range-p)))

  ///

  (fty::deffixequiv print-char
    :args ((pstate pristatep)))

  (defret-same-dialect print-char))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-chars ((chars nat-listp) (pstate pristatep))
  :guard (grammar-character-listp chars)
  :returns (new-pstate pristatep)
  :short "Print zero or more characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters are supplied in a list (of their codes).
     They are printed from left to right."))
  (b* (((when (endp chars)) (pristate-fix pstate))
       (pstate (print-char (car chars) pstate)))
    (print-chars (cdr chars) pstate))

  ///

  (fty::deffixequiv print-chars
    :args ((pstate pristatep)))

  (defret-rec-same-dialect print-chars))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-new-line ((pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a new-line character."
  :long
  (xdoc::topstring
   (xdoc::p
    "For now we print a single line feed character, which has code 10.
     In the future, we could support a printer option
     for the kind of new line character to use.
     Our parser supports
     (i) line feeds,
     (ii) carriage returns, and
     (iii) line feeds immediately followed by carriage returns."))
  (print-char 10 pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-new-line))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-indent ((pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an indentation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This should be called at the beginning of a line,
     i.e. at the very beginning of printing
     (which will be a no-op, since the indentation level is initially 0),
     or after printing a new-line character.")
   (xdoc::p
    "We multiply the indentation level by the number of spaces for each level,
     and we print those many spaces (the code of the space character is 32).
     This is zero spaces, at indent level 0."))
  (b* (((pristate pstate) pstate)
       (spaces-to-print (* pstate.indent-level
                           (priopt->indent-size pstate.options))))
    (print-chars (repeat spaces-to-print 32) pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-indent))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-astring ((string stringp) (pstate pristatep))
  :guard (grammar-character-listp (acl2::string=>nats string))
  :returns (new-pstate pristatep)
  :short "Print the characters from an ACL2 string."
  :long
  (xdoc::topstring
   (xdoc::p
    "This provides the convenience to use ACL2 strings,
     instead of using character codes.")
   (xdoc::p
    "Since most of the C syntax is ASCII,
     this printing function is used to print most of the code.")
   (xdoc::p
    "Note that an ACL2 string can contain characters that,
     when converted to natural numbers, are larger than 127,
     and therefore are not ASCII.
     But we always call this printing function with ASCII strings."))
  (print-chars (acl2::string=>nats string) pstate)

  ///

  (fty::deffixequiv print-astring
    :args ((pstate pristatep)))

  (defret-same-dialect print-atring))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dec-digit-achar ((achar dec-digit-char-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an ACL2 decimal digit character."
  :long
  (xdoc::topstring
   (xdoc::p
    "We turn the character into its code and print it.
     Note that we do not need the numeric value of the character;
     we just need to print the character itself.")
   (xdoc::p
    "This is essentially the same code as
     @(tsee print-oct-digit-achar) and @(tsee print-hex-digit-achar),
     but it has a stronger guard than if we used
     a more general function to print an ACL2 character."))
  (print-char (char-code achar) pstate)
  :guard-hints (("Goal" :in-theory (enable grammar-character-p
                                           dec-digit-char-p)))

  ///

  (fty::deffixequiv print-dec-digit-achar
    :args ((pstate pristatep)))

  (defret-same-dialect print-dec-digit-achar))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dec-digit-achars ((achars dec-digit-char-listp)
                                (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print zero or more ACL2 decimal digit characters."
  (b* (((when (endp achars)) (pristate-fix pstate))
       (pstate (print-dec-digit-achar (car achars) pstate)))
    (print-dec-digit-achars (cdr achars) pstate))

  ///

  (fty::deffixequiv print-dec-digit-achars
    :args ((pstate pristatep)))

  (defret-rec-same-dialect print-dec-digit-achars))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-oct-digit-achar ((achar oct-digit-char-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an ACL2 octal digit character."
  :long
  (xdoc::topstring
   (xdoc::p
    "We turn the character into its code and print it.
     Note that we do not need the numeric value of the character;
     we just need to print the character itself.")
   (xdoc::p
    "This is essentially the same code as
     @(tsee print-dec-digit-achar) and @(tsee print-hex-digit-achar),
     but it has a stronger guard than if we used
     a more general function to print an ACL2 character."))
  (print-char (char-code achar) pstate)
  :guard-hints (("Goal" :in-theory (enable grammar-character-p
                                           oct-digit-char-p)))

  ///

  (fty::deffixequiv print-oct-digit-achar
    :args ((pstate pristatep)))

  (defret-same-dialect print-oct-digit-achar))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-oct-digit-achars ((achars oct-digit-char-listp)
                                (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print zero or more ACL2 octal digit characters."
  (b* (((when (endp achars)) (pristate-fix pstate))
       (pstate (print-oct-digit-achar (car achars) pstate)))
    (print-oct-digit-achars (cdr achars) pstate))

  ///

  (fty::deffixequiv print-oct-digit-achars
    :args ((pstate pristatep)))

  (defret-rec-same-dialect print-oct-digit-achars))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hex-digit-achar ((achar hex-digit-char-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an ACL2 hexadecimal digit character."
  :long
  (xdoc::topstring
   (xdoc::p
    "We turn the character into its code and print it.
     Note that we do not need the numeric value of the character;
     we just need to print the character itself.")
   (xdoc::p
    "This is essentially the same code as
     @(tsee print-dec-digit-achar) and @(tsee print-oct-digit-achar),
     but it has a stronger guard than if we used
     a more general function to print an ACL2 character."))
  (print-char (char-code achar) pstate)
  :guard-hints (("Goal" :in-theory (enable grammar-character-p
                                           hex-digit-char-p)))

  ///

  (fty::deffixequiv print-hex-digit-achar
    :args ((pstate pristatep)))

  (defret-same-dialect print-hex-digit-achar))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hex-digit-achars ((achars hex-digit-char-listp)
                                (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print zero or more ACL2 hexadecimal digit characters."
  (b* (((when (endp achars)) (pristate-fix pstate))
       (pstate (print-hex-digit-achar (car achars) pstate)))
    (print-hex-digit-achars (cdr achars) pstate))

  ///

  (fty::deffixequiv print-hex-digit-achars
    :args ((pstate pristatep)))

  (defret-rec-same-dialect print-hex-digit-achars))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-ident ((ident identp) (pstate pristatep))
  :guard (ident-aidentp ident (pristate->dialect pstate))
  :returns (new-pstate pristatep)
  :short "Print an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @(tsee ident-aidentp) guard ensures that
     the identifier contains an ACL2 string consisting of
     one or more characters satisfying @(tsee grammar-character-p)."))
  (b* ((string (ident->unwrap ident))
       (chars (acl2::string=>nats string)))
    (print-chars chars pstate))
  :guard-hints
  (("Goal"
    :in-theory
    (enable ident-aidentp
            ascii-ident-stringp
            grammar-character-listp-when-letter/digit/uscore-charlist-p
            acl2::string=>nats
            c::paident-char-listp)))
  :hooks (:fix)

  ///

  (defret-same-dialect print-ident))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-ident-list ((idents ident-listp) (pstate pristatep))
  :guard (and (consp idents)
              (ident-list-aidentp idents (pristate->dialect pstate)))
  :returns (new-pstate pristatep)
  :short "Print a list of one or more identifiers, separated by commas."
  :long
  (xdoc::topstring
   (xdoc::p
    "In our abstract syntax, @(tsee ident-list) is used
     in places whose corresponding concrete syntax
     separates them with commas;
     thus, it is appropriate to print them separated by commas."))
  (b* (((unless (mbt (consp idents))) (pristate-fix pstate))
       (pstate (print-ident (car idents) pstate))
       ((when (endp (cdr idents))) pstate)
       (pstate (print-astring ", " pstate)))
    (print-ident-list (cdr idents) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-ident-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-lsuffix ((lsuffix lsuffixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a length suffix."
  (lsuffix-case
   lsuffix
   :locase-l (print-astring "l" pstate)
   :upcase-l (print-astring "L" pstate)
   :locase-ll (print-astring "ll" pstate)
   :upcase-ll (print-astring "LL" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-lsuffix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-usuffix ((usuffix usuffixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an unsigned suffix."
  (usuffix-case
   usuffix
   :locase-u (print-astring "u" pstate)
   :upcase-u (print-astring "U" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-usuffix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-isuffix ((isuffix isuffixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an integer suffix."
  (isuffix-case
   isuffix
   :u (print-usuffix isuffix.unsigned pstate)
   :l (print-lsuffix isuffix.length pstate)
   :ul (b* ((pstate (print-usuffix isuffix.unsigned pstate))
            (pstate (print-lsuffix isuffix.length pstate)))
         pstate)
   :lu (b* ((pstate (print-lsuffix isuffix.length pstate))
            (pstate (print-usuffix isuffix.unsigned pstate)))
         pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-isuffix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-isuffix-option ((isuffix? isuffix-optionp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an optional integer suffix."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there is no suffix, we print nothing."))
  (isuffix-option-case
   isuffix?
   :some (print-isuffix isuffix?.val pstate)
   :none (pristate-fix pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-isuffix-option))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hprefix ((hprefix hprefixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a hexadecimal prefix."
  (hprefix-case
   hprefix
   :locase-0x (print-astring "0x" pstate)
   :upcase-0x (print-astring "0X" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-hprefix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dec/oct/hex-const ((dohconst dec/oct/hex-constp)
                                 (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a decimal, octal, or hexadecimal constant."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a decimal constant,
     the abstract syntax gives us the value (a positive integer),
     which we convert to ACL2 decimal digit characters,
     which we print.")
   (xdoc::p
    "For an octal constant,
     first we print the leading zeros.
     We convert the value, which is a non-negative integer,
     into octal digits, using an auxiliary function from the library
     that turns 0 into @('nil'), which is what we want,
     because the octal constant @('0') is represented as
     one leading zero and value zero.")
   (xdoc::p
    "For a hexadecimal constant,
     first we print the prefix.
     We ensure that there is at least one digit
     (otherwise it is not a syntactically valid hexadecimal constant),
     and we print them."))
  (dec/oct/hex-const-case
   dohconst
   :dec (print-dec-digit-achars (str::nat-to-dec-chars dohconst.value) pstate)
   :oct (b* ((pstate (print-oct-digit-achars
                      (repeat dohconst.leading-zeros #\0)
                      pstate))
             (pstate (print-oct-digit-achars
                      (str::nat-to-oct-chars-aux dohconst.value nil)
                      pstate)))
          pstate)
   :hex (b* (((unless dohconst.digits)
              (raise "Misusage error: ~
                      the hexadecimal constant has no digits.")
              (pristate-fix pstate))
             (pstate (print-hprefix dohconst.prefix pstate))
             (pstate (print-hex-digit-achars dohconst.digits pstate)))
          pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-dec/oct/hex-const))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-iconst ((iconst iconstp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an integer constant."
  (b* (((iconst iconst) iconst)
       (pstate (print-dec/oct/hex-const iconst.core pstate))
       (pstate (print-isuffix-option iconst.suffix? pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-iconst))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-fsuffix ((fsuffix fsuffixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a floating suffix."
  (fsuffix-case
   fsuffix
   :locase-f (print-astring "f" pstate)
   :upcase-f (print-astring "F" pstate)
   :locase-l (print-astring "l" pstate)
   :upcase-l (print-astring "L" pstate)
   :locase-f16 (b* ((pstate (print-astring "f16" pstate))
                    (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                 pstate)
   :locase-f32 (b* ((pstate (print-astring "f32" pstate))
                    (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                 pstate)
   :locase-f64 (b* ((pstate (print-astring "f64" pstate))
                    (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                 pstate)
   :locase-f128 (b* ((pstate (print-astring "f128" pstate))
                     (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                  pstate)
   :upcase-f16 (b* ((pstate (print-astring "F16" pstate))
                    (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                 pstate)
   :upcase-f32 (b* ((pstate (print-astring "F32" pstate))
                    (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                 pstate)
   :upcase-f64 (b* ((pstate (print-astring "F64" pstate))
                    (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                 pstate)
   :upcase-f128 (b* ((pstate (print-astring "F128" pstate))
                     (pstate (if fsuffix.x (print-astring "x" pstate) pstate)))
                  pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-fsuffix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-fsuffix-option ((fsuffix? fsuffix-optionp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an optional floating suffix."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there is no suffix, we print nothing."))
  (fsuffix-option-case
   fsuffix?
   :some (print-fsuffix fsuffix?.val pstate)
   :none (pristate-fix pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-fsuffix-option))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-sign ((sign signp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a sign."
  (sign-case
   sign
   :plus (print-astring "+" pstate)
   :minus (print-astring "-" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-sign))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-sign-option ((sign? sign-optionp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an optional sign."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there is no sign, we print nothing."))
  (sign-option-case
   sign?
   :some (print-sign sign?.val pstate)
   :none (pristate-fix pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-sign-option))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dexprefix ((prefix dexprefixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a decimal exponent prefix."
  (dexprefix-case
   prefix
   :locase-e (print-astring "e" pstate)
   :upcase-e (print-astring "E" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-dexprefix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-bexprefix ((prefix bexprefixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a binary exponent prefix."
  (bexprefix-case
   prefix
   :locase-p (print-astring "p" pstate)
   :upcase-p (print-astring "P" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-bexprefix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dexpo ((expo dexpop) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a decimal exponent."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that there is at least one digit."))
  (b* (((dexpo expo) expo)
       (pstate (print-dexprefix expo.prefix pstate))
       (pstate (print-sign-option expo.sign? pstate))
       ((unless expo.digits)
        (raise "Misusage error: ~
                the decimal exponent has no digits.")
        pstate)
       (pstate (print-dec-digit-achars expo.digits pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-dexpo))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dexpo-option ((expo? dexpo-optionp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an optional decimal exponent."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there is no decimal exponent, we print nothing."))
  (dexpo-option-case
   expo?
   :some (print-dexpo expo?.val pstate)
   :none (pristate-fix pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-dexpo-option))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-bexpo ((expo bexpop) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a binary exponent."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that there is at least one digit."))
  (b* (((bexpo expo) expo)
       (pstate (print-bexprefix expo.prefix pstate))
       (pstate (print-sign-option expo.sign? pstate))
       ((unless expo.digits)
        (raise "Misusage error: ~
                the binary exponent has no digits.")
        pstate)
       (pstate (print-dec-digit-achars expo.digits pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-bexpo))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dec-frac-const ((dfconst dec-frac-constp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a decimal fractional constant."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that there is at least one digit,
     before or after the fractional point."))
  (b* (((dec-frac-const dfconst) dfconst)
       ((unless (or dfconst.before
                    dfconst.after))
        (raise "Misusage error: ~
                the decimal fractional constant has no digits.")
        (pristate-fix pstate))
       (pstate (print-dec-digit-achars dfconst.before pstate))
       (pstate (print-astring "." pstate))
       (pstate (print-dec-digit-achars dfconst.after pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-dec-frac-const))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hex-frac-const ((hfconst hex-frac-constp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a hexadecimal fractional constant."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that there is at least one digit,
     before or after the fractional point."))
  (b* (((hex-frac-const hfconst) hfconst)
       ((unless (or hfconst.before
                    hfconst.after))
        (raise "Misusage error: ~
                the hexadecimal fractional constant has no digits.")
        (pristate-fix pstate))
       (pstate (print-hex-digit-achars hfconst.before pstate))
       (pstate (print-astring "." pstate))
       (pstate (print-hex-digit-achars hfconst.after pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-hex-frac-const))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-dec-core-fconst ((fconst dec-core-fconstp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a decimal core floating constant."
  :long
  (xdoc::topstring
   (xdoc::p
    "For an integer one, we ensure that there is at least one digit.
     For a fractional one, the check is performed
     in @(tsee print-dec-frac-const)."))
  (dec-core-fconst-case
   fconst
   :frac (b* ((pstate (print-dec-frac-const fconst.significand pstate))
              (pstate (print-dexpo-option fconst.expo? pstate)))
           pstate)
   :int (b* (((unless fconst.significand)
              (raise "Misusage error: ~
                      the integer decimal core floating constant ~
                      has no digits in the significand.")
              (pristate-fix pstate))
             (pstate (print-dec-digit-achars fconst.significand pstate))
             (pstate (print-dexpo fconst.expo pstate)))
          pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-dec-core-fconst))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hex-core-fconst ((fconst hex-core-fconstp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a hexadecimal core floating constant."
  :long
  (xdoc::topstring
   (xdoc::p
    "For an integer one, we ensure that there is at least one digit.
     For a fractional one, the check is performed
     in @(tsee print-hex-frac-const)."))
  (hex-core-fconst-case
   fconst
   :frac (b* ((pstate (print-hex-frac-const fconst.significand pstate))
              (pstate (print-bexpo fconst.expo pstate)))
           pstate)
   :int (b* (((unless fconst.significand)
              (raise "Misusage error: ~
                      the integer hexadecimal core floating constant ~
                      has no digits in the significand.")
              (pristate-fix pstate))
             (pstate (print-hex-digit-achars fconst.significand pstate))
             (pstate (print-bexpo fconst.expo pstate)))
          pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-hex-core-fconst))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-fconst ((fconst fconstp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a floating constant."
  (fconst-case
   fconst
   :dec (b* ((pstate (print-dec-core-fconst fconst.core pstate))
             (pstate (print-fsuffix-option fconst.suffix? pstate)))
          pstate)
   :hex (b* ((pstate (print-hprefix fconst.prefix pstate))
             (pstate (print-hex-core-fconst fconst.core pstate))
             (pstate (print-fsuffix-option fconst.suffix? pstate)))
          pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-fconst))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-simple-escape ((esc simple-escapep) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a simple escape."
  (simple-escape-case
   esc
   :squote (print-astring "\\'" pstate)   ; \'
   :dquote (print-astring "\\\"" pstate)  ; \"
   :qmark (print-astring "\\?" pstate)    ; \?
   :bslash (print-astring "\\\\" pstate)  ; \\
   :a (print-astring "\\a" pstate)        ; \a
   :b (print-astring "\\b" pstate)        ; \b
   :f (print-astring "\\f" pstate)        ; \f
   :n (print-astring "\\n" pstate)        ; \n
   :r (print-astring "\\r" pstate)        ; \r
   :t (print-astring "\\t" pstate)        ; \t
   :v (print-astring "\\v" pstate)        ; \v
   :percent (print-astring "\\%" pstate)) ; \%
  :hooks (:fix)

  ///

  (defret-same-dialect print-simple-escape))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-oct-escape ((esc oct-escapep) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an octal escape."
  (b* ((pstate (print-astring "\\" pstate))
       (pstate
        (oct-escape-case
         esc
         :one (print-oct-digit-achar esc.digit pstate)
         :two (b* ((pstate (print-oct-digit-achar esc.digit1 pstate))
                   (pstate (print-oct-digit-achar esc.digit2 pstate)))
                pstate)
         :three (b* ((pstate (print-oct-digit-achar esc.digit1 pstate))
                     (pstate (print-oct-digit-achar esc.digit2 pstate))
                     (pstate (print-oct-digit-achar esc.digit3 pstate)))
                  pstate))))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-oct-escape))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hex-quad ((quad hex-quad-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a quadruple of hexadecimal digits."
  (b* (((hex-quad quad) quad)
       (pstate (print-hex-digit-achar quad.1st pstate))
       (pstate (print-hex-digit-achar quad.2nd pstate))
       (pstate (print-hex-digit-achar quad.3rd pstate))
       (pstate (print-hex-digit-achar quad.4th pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-hex-quad))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-univ-char-name ((ucname univ-char-name-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a universal character name."
  (univ-char-name-case
   ucname
   :locase-u (b* ((pstate (print-astring "\\u" pstate)) ; \u
                  (pstate (print-hex-quad ucname.quad pstate)))
               pstate)
   :upcase-u (b* ((pstate (print-astring "\\U" pstate)) ; \U
                  (pstate (print-hex-quad ucname.quad1 pstate))
                  (pstate (print-hex-quad ucname.quad2 pstate)))
               pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-univ-char-name))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-escape ((esc escapep) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an escape sequence."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that there is at least one digit
     in a hexadecimal escape sequence."))
  (escape-case
   esc
   :simple (print-simple-escape esc.escape pstate)
   :oct (print-oct-escape esc.escape pstate)
   :hex (b* ((pstate (print-astring "\\x" pstate)) ; \x
             ((unless esc.escape)
              (raise "Misusage error: ~
                      hexadecimal escape sequence has no digits.")
              pstate)
             (pstate (print-hex-digit-achars esc.escape pstate)))
          pstate)
   :univ (print-univ-char-name esc.escape pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-escape))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-eprefix ((eprefix eprefixp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an encoding prefix."
  (eprefix-case
   eprefix
   :locase-u8 (print-astring "u8" pstate)
   :locase-u (print-astring "u" pstate)
   :upcase-u (print-astring "U" pstate)
   :upcase-l (print-astring "L" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-eprefix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-eprefix-option ((eprefix? eprefix-optionp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an optional encoding prefix."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there is no prefix, we print nothing."))
  (eprefix-option-case
   eprefix?
   :some (print-eprefix eprefix?.val pstate)
   :none (pristate-fix pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-eprefix-option))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-c-char ((cchar c-char-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a character or escape sequence usable in character constants."
  :long
  (xdoc::topstring
   (xdoc::p
    "The abstract syntax puts no limitation on the character (code),
     but here we check that it satisfies
     the requirements in the concrete syntax.
     It must be a character in the grammar,
     and in addition it must not be
     a single quote, a backslash, or a new-line character.
     The latter check encompasses not only line feed, but also carriage return:
     recall that both are allowed in our grammar,
     and that we allow three kinds of new-line characters
     (line feed alone,
     carriage return alone,
     or line feed followed by carriage return)."))
  (c-char-case
   cchar
   :char (b* (((unless (and (grammar-character-p cchar.code)
                            (not (= cchar.code (char-code #\'))) ; '
                            (not (= cchar.code (char-code #\\))) ; \
                            (not (= cchar.code 10))              ; LF
                            (not (= cchar.code 13))))            ; CR
               (raise "Misusage error: ~
                       the character code ~x0 is disallowed ~
                       in a character constant."
                      cchar.code)
               (pristate-fix pstate)))
           (print-char cchar.code pstate))
   :escape (print-escape cchar.escape pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-c-char))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-c-char-list ((cchars c-char-listp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a list of zero or more characters or escape sequences
          usable in character constants."
  (b* (((when (endp cchars)) (pristate-fix pstate))
       (pstate (print-c-char (car cchars) pstate)))
    (print-c-char-list (cdr cchars) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-c-char-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-cconst ((cconst cconstp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a character constant."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that there is at least one character or escape sequence."))
  (b* (((cconst cconst) cconst)
       (pstate (print-eprefix-option cconst.prefix? pstate))
       (pstate (print-astring "'" pstate))
       ((unless cconst.cchars)
        (raise "Misusage error: ~
                the character constant has no characters or escape sequences.")
        pstate)
       (pstate (print-c-char-list cconst.cchars pstate))
       (pstate (print-astring "'" pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-cconst))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-const ((const constp) (pstate pristatep))
  :guard (const-aidentp const (pristate->dialect pstate))
  :returns (new-pstate pristatep)
  :short "Print a constant."
  (const-case
   const
   :int (print-iconst const.iconst pstate)
   :float (print-fconst const.fconst pstate)
   :enum (print-ident const.ident pstate)
   :char (print-cconst const.cconst pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-const))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-s-char ((schar s-char-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a character or escape sequence usable in string literals."
  :long
  (xdoc::topstring
   (xdoc::p
    "The abstract syntax puts no limitation on the character (code),
     but here we check that it satisfies
     the requirements in the concrete syntax.
     It must be a character in the grammar,
     and in addition it must not be
     a double quote, a backslash, or a new-line character.
     The latter check encompasses not only line feed, but also carriage return:
     recall that both are allowed in our grammar,
     and that we allow three kinds of new-line characters
     (line feed alone,
     carriage return alone,
     or line feed followed by carriage return)."))
  (s-char-case
   schar
   :char (b* (((unless (and (grammar-character-p schar.code)
                            (not (= schar.code (char-code #\"))) ; "
                            (not (= schar.code (char-code #\\))) ; \
                            (not (= schar.code 10))              ; LF
                            (not (= schar.code 13))))            ; CR
               (raise "Misusage error: ~
                       the character code ~x0 is disallowed ~
                       in a string literal."
                      schar.code)
               (pristate-fix pstate)))
           (print-char schar.code pstate))
   :escape (print-escape schar.escape pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-s-char))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-s-char-list ((schars s-char-listp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a list of zero or more characters or escape sequences
          usable in string literals."
  (b* (((when (endp schars)) (pristate-fix pstate))
       (pstate (print-s-char (car schars) pstate)))
    (print-s-char-list (cdr schars) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-s-char-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-stringlit ((stringlit stringlitp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a string literal."
  (b* (((stringlit stringlit) stringlit)
       (pstate (print-eprefix-option stringlit.prefix? pstate))
       (pstate (print-astring "\"" pstate))
       (pstate (print-s-char-list stringlit.schars pstate))
       (pstate (print-astring "\"" pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-stringlit))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-stringlit-list ((strings stringlit-listp) (pstate pristatep))
  :guard (consp strings)
  :returns (new-pstate pristatep)
  :short "Print a list of one or more string literals, separated by spaces."
  (b* (((unless (mbt (consp strings))) (pristate-fix pstate))
       (pstate (print-stringlit (car strings) pstate))
       ((when (endp (cdr strings))) pstate)
       (pstate (print-astring " " pstate)))
    (print-stringlit-list (cdr strings) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-stringlit-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-h-char ((hchar h-char-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a character usable in header names in angle brackets."
  :long
  (xdoc::topstring
   (xdoc::p
    "The abstract syntax puts no limitation on the character (code),
     but here we check that it satisfies
     the requirements in the concrete syntax.
     It must be a character in the grammar,
     and in addition it must not be
     a greater-than or a new-line character.
     The latter check encompasses not only line feed, but also carriage return:
     recall that both are allowed in our grammar,
     and that we allow three kinds of new-line characters
     (line feed alone,
     carriage return alone,
     or line feed followed by carriage return)."))
  (b* ((code (h-char->code hchar))
       ((unless (and (grammar-character-p code)
                     (not (= code (char-code #\>))) ; >
                     (not (= code 10))              ; LF
                     (not (= code 13))))            ; CR
        (raise "Misusage error: ~
                the character code ~x0 is disallowed ~
                in a header in between angle brackets."
               code)
        (pristate-fix pstate)))
    (print-char code pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-h-char))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-h-char-list ((hchars h-char-listp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a list of zero or more characters
          usable in header names in angle brackets."
  (b* (((when (endp hchars)) (pristate-fix pstate))
       (pstate (print-h-char (car hchars) pstate)))
    (print-h-char-list (cdr hchars) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-h-char-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-q-char ((qchar q-char-p) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a character usable in header names in double quotes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The abstract syntax puts no limitation on the character (code),
     but here we check that it satisfies
     the requirements in the concrete syntax.
     It must be a character in the grammar,
     and in addition it must not be
     a double quote or a new-line character.
     The latter check encompasses not only line feed, but also carriage return:
     recall that both are allowed in our grammar,
     and that we allow three kinds of new-line characters
     (line feed alone,
     carriage return alone,
     or line feed followed by carriage return)."))
  (b* ((code (q-char->code qchar))
       ((unless (and (grammar-character-p code)
                     (not (= code (char-code #\"))) ; "
                     (not (= code 10))              ; LF
                     (not (= code 13))))            ; CR
        (raise "Misusage error: ~
                the character code ~x0 is disallowed ~
                in a header in between double quotes."
               code)
        (pristate-fix pstate)))
    (print-char code pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-q-char))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-q-char-list ((qchars q-char-listp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a list of zero or more characters
          usable in header names in double quotes."
  (b* (((when (endp qchars)) (pristate-fix pstate))
       (pstate (print-q-char (car qchars) pstate)))
    (print-q-char-list (cdr qchars) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-q-char-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-header-name ((hname header-namep) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Printe a header name."
  (header-name-case
   hname
   :angles (b* ((pstate (print-astring "<" pstate))
                (pstate (print-h-char-list hname.chars pstate))
                (pstate (print-astring ">" pstate)))
             pstate)
   :quotes (b* ((pstate (print-astring "\"" pstate))
                (pstate (print-q-char-list hname.chars pstate))
                (pstate (print-astring "\"" pstate)))
             pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-header-name))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-unop ((op unopp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a unary operator."
  (unop-case
   op
   :address (print-astring "&" pstate)
   :indir (print-astring "*" pstate)
   :plus (print-astring "+" pstate)
   :minus (print-astring "-" pstate)
   :bitnot (print-astring "~" pstate)
   :lognot (print-astring "!" pstate)
   :preinc (print-astring "++" pstate)
   :predec (print-astring "--" pstate)
   :postinc (print-astring "++" pstate)
   :postdec (print-astring "--" pstate)
   :sizeof (print-astring "sizeof" pstate)
   :alignof (keyword-uscores-case
             op.uscores
             :none (print-astring "_Alignof" pstate)
             :start (print-astring "__alignof" pstate)
             :both (print-astring "__alignof__" pstate))
   :real (print-astring "__real__" pstate)
   :imag (print-astring "__imag__" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-unop))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-binop ((op binopp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a binary operator."
  (binop-case
   op
   :mul (print-astring "*" pstate)
   :div (print-astring "/" pstate)
   :rem (print-astring "%" pstate)
   :add (print-astring "+" pstate)
   :sub (print-astring "-" pstate)
   :shl (print-astring "<<" pstate)
   :shr (print-astring ">>" pstate)
   :lt (print-astring "<" pstate)
   :gt (print-astring ">" pstate)
   :le (print-astring "<=" pstate)
   :ge (print-astring ">=" pstate)
   :eq (print-astring "==" pstate)
   :ne (print-astring "!=" pstate)
   :bitand (print-astring "&" pstate)
   :bitxor (print-astring "^" pstate)
   :bitior (print-astring "|" pstate)
   :logand (print-astring "&&" pstate)
   :logor (print-astring "||" pstate)
   :asg (print-astring "=" pstate)
   :asg-mul (print-astring "*=" pstate)
   :asg-div (print-astring "/=" pstate)
   :asg-rem (print-astring "%=" pstate)
   :asg-add (print-astring "+=" pstate)
   :asg-sub (print-astring "-=" pstate)
   :asg-shl (print-astring "<<=" pstate)
   :asg-shr (print-astring ">>=" pstate)
   :asg-and (print-astring "&=" pstate)
   :asg-xor (print-astring "^=" pstate)
   :asg-ior (print-astring "|=" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-binop))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-inc/dec-op ((op inc/dec-opp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an increment or decrement operator."
  (inc/dec-op-case
   op
   :inc (print-astring "++" pstate)
   :dec (print-astring "--" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-inc/dec-op))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-inc/dec-op-list ((ops inc/dec-op-listp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a list of zero or more increment or decrement operators."
  :long
  (xdoc::topstring
   (xdoc::p
    "We separate any two consecutive ones with a space."))
  (b* (((when (endp ops)) (pristate-fix pstate))
       (pstate (print-inc/dec-op (car ops) pstate))
       ((when (endp (cdr ops))) pstate)
       (pstate (print-astring " " pstate)))
    (print-inc/dec-op-list (cdr ops) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-inc/dec-op-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-stor-spec ((stor-spec stor-specp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a storage class specifier."
  (stor-spec-case
   stor-spec
   :typedef (print-astring "typedef" pstate)
   :extern (print-astring "extern" pstate)
   :static (print-astring "static" pstate)
   :thread-local (if stor-spec.uscore
                     (print-astring "_Thread_local" pstate)
                   (print-astring "thread_local" pstate))
   :auto (print-astring "auto" pstate)
   :register (print-astring "register" pstate)
   :thread (print-astring "__thread" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-stor-spec))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-type-qual ((tyqual type-qualp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a type qualifier."
  (type-qual-case
   tyqual
   :const (print-astring "const" pstate)
   :restrict (keyword-uscores-case
              tyqual.uscores
              :none (print-astring "restrict" pstate)
              :start (print-astring "__restrict" pstate)
              :both (print-astring "__restrict__" pstate))
   :volatile (keyword-uscores-case
              tyqual.uscores
              :none (print-astring "volatile" pstate)
              :start (print-astring "__volatile" pstate)
              :both (print-astring "__volatile__" pstate))
   :atomic (print-astring "_Atomic" pstate)
   :seg-fs (print-astring "__seg_fs" pstate)
   :seg-gs (print-astring "__seg_gs" pstate)
   :nonnull (print-astring "_Nonnull" pstate)
   :null-unspecified (print-astring "_Null_unspecified" pstate)
   :nullable (print-astring "_Nullable" pstate)
   :nullable-result (print-astring "_Nullable_result" pstate)
   :capability (print-astring "__capability" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-type-qual))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-fun-spec ((funspec fun-specp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a function specifier."
  (fun-spec-case
   funspec
   :inline (keyword-uscores-case
            funspec.uscores
            :none (print-astring "inline" pstate)
            :start (print-astring "__inline" pstate)
            :both (print-astring "__inline__" pstate))
   :noreturn (print-astring "_Noreturn" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-fun-spec))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-asm-name-spec ((asmspec asm-name-specp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an assembler name specifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "We check that there is at least one string literal."))
  (b* (((asm-name-spec asmspec) asmspec)
       (pstate (keyword-uscores-case
                asmspec.uscores
                :none (print-astring "asm (" pstate)
                :start (print-astring "__asm (" pstate)
                :both (print-astring "__asm__ (" pstate)))
       ((unless (consp asmspec.strings))
        (raise "Misusage error: ~
                no string literals in assembler name specifier.")
        pstate)
       (pstate (print-stringlit-list asmspec.strings pstate))
       (pstate (print-astring ")" pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-asm-name-spec))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-asm-qual ((qual asm-qualp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an assembler qualifier."
  (asm-qual-case
   qual
   :volatile (keyword-uscores-case
              qual.uscores
              :none (print-astring "volatile" pstate)
              :start (print-astring "__volatile" pstate)
              :both (print-astring "__volatile__" pstate))
   :inline (keyword-uscores-case
            qual.uscores
            :none (print-astring "inline" pstate)
            :start (print-astring "__inline" pstate)
            :both (print-astring "__inline__" pstate))
   :goto (print-astring "goto" pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-asm-qual))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-asm-qual-list ((quals asm-qual-listp) (pstate pristatep))
  :guard (consp quals)
  :returns (new-pstate pristatep)
  :short "Print a list of one or more assembler specifiers."
  (b* (((unless (mbt (consp quals))) (pristate-fix pstate))
       (pstate (print-asm-qual (car quals) pstate))
       ((when (endp (cdr quals))) pstate)
       (pstate (print-astring " " pstate)))
    (print-asm-qual-list (cdr quals) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-asm-qual-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-asm-clobber ((clobber asm-clobberp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print an assembler clobber."
  (b* ((strings (asm-clobber->strings clobber))
       ((unless (consp strings))
        (raise "Misusage error: ~
                no string literals in assembler clobber.")
        (pristate-fix pstate)))
    (print-stringlit-list strings pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-asm-clobber))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-asm-clobber-list ((clobbers asm-clobber-listp) (pstate pristatep))
  :guard (consp clobbers)
  :returns (new-pstate pristatep)
  :short "Print a list of one or more assembler clobbers, separated by commas."
  (b* (((unless (mbt (consp clobbers))) (pristate-fix pstate))
       (pstate (print-asm-clobber (car clobbers) pstate))
       ((when (endp (cdr clobbers))) pstate)
       (pstate (print-astring ", " pstate)))
    (print-asm-clobber-list (cdr clobbers) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-asm-clobber-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-attrib-name ((attrname attrib-namep) (pstate pristatep))
  :guard (attrib-name-aidentp attrname (pristate->dialect pstate))
  :returns (new-pstate pristatep)
  :short "Print an attribute name."
  (attrib-name-case
   attrname
   :ident (print-ident attrname.ident pstate)
   :keyword (b* ((chars (acl2::string=>nats attrname.keyword))
                 ((unless (grammar-character-listp chars))
                  (raise "Misusage error: ~
                          the attribute name keyword consists of ~
                          the character codes ~x0, ~
                          not all of which are allowed by the ABNF grammar."
                         chars)
                  (pristate-fix pstate)))
              (print-astring attrname.keyword pstate)))
  :hooks (:fix)

  ///

  (defret-same-dialect print-attrib-name))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-label-declaration ((labels ident-listp) (pstate pristatep))
  :guard (and (consp labels)
              (ident-list-aidentp labels (pristate->dialect pstate)))
  :returns (new-pstate pristatep)
  :short "Print a label declaration consisting of one or more labels."
  (b* ((pstate (print-indent pstate))
       (pstate (print-astring "__label__ " pstate))
       (pstate (print-ident-list labels pstate))
       (pstate (print-astring ";" pstate))
       (pstate (print-new-line pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-label-declaration))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-label-declaration-list ((labelss ident-list-listp)
                                      (pstate pristatep))
  :guard (ident-list-list-aidentp labelss (pristate->dialect pstate))
  :returns (new-pstate pristatep)
  :short "Print zero or more label declarations."
  (b* (((when (endp labelss)) (pristate-fix pstate))
       (labels (car labelss))
       ((unless (consp labels))
        (raise "Misusage error: ~
                empty list of labels in a label declaration.")
        (pristate-fix pstate))
       (pstate (print-label-declaration labels pstate)))
    (print-label-declaration-list (cdr labelss) pstate))
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-label-declaration-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines print-exprs/decls/stmts
  :short "Print expressions, declarations, statements, and related entities."

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-expr ((expr exprp)
                      (expected-prio expr-priorityp)
                      (pstate pristatep))
    :guard (and (expr-unambp expr)
                (expr-aidentp expr (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "The tree structure of the abstract syntax of C expressions
       describes the grouping of nested subexpressions.
       For instance, the tree")
     (xdoc::codeblock
      "(expr-binary (binop-mul)"
      "             (expr-binary (binop-add)"
      "                          (expr-ident (ident \"x\") ...)"
      "                          (expr-ident (ident \"y\") ...))"
      "             (expr-ident (ident \"z\") ...)"
      "             ...)")
     (xdoc::p
      "(where @('...') is the additional information, irrelevant here)
       represents the expression @('(x + y) * z').
       When this expression is written in concrete syntax as just done,
       parentheses must be added,
       because @('*') binds tighter (i.e. has a higher priority) than @('+').")
     (xdoc::p
      "The relative priorities of C operators are implicitly defined
       by the grammar rules for expressions,
       which also define the left vs. right associativity
       of binary operators.
       For instance, the rules in [C17:6.5.5] and [C17:6.5.6] tell us that
       (i) @('*') binds tighter than @('+') and
       (ii) @('+') is left-associative:")
     (xdoc::ul
      (xdoc::li
       "Consider an expression @('x + y * z').
        In order to parse this as a <i>multiplicative-expression</i>,
        @('x + y') would have to be a <i>multiplicative-expression</i>),
        which is not.
        Thus, the expression can only be parsed
        as an <i>additive-expression</i>.")
      (xdoc::li
       "Consider an expression @('x * y + z').
        In order to parse this as a <i>multiplicative-expression</i>,
        @('y + z') would have to be a <i>cast-expression</i>,
        which is not.
        Thus, the expression can only be parsed
        as an <i>additive-expression</i>.")
      (xdoc::li
       "Consider an expression @('x + y + z').
        In order to right-associate it (i.e. @('x + (y + z)')),
        @('y + z') would have to be a <i>multiplicative-expression</i>,
        which is not.
        Thus, the expression can only be left-associated
        (i.e. @('(x + y) + z'))."))
     (xdoc::p
      "Our printer adds parentheses
       based on the relative priorities of the C operators
       and the left or right associativity of the C binary operators,
       following the grammar.")
     (xdoc::p
      "The function @(tsee expr-priority) classifies expressions
       according to certain nonterminals of the C grammar.
       For instance, the priority of additive expressions
       corresponds to the nonterminal <i>additive-expression</i>.
       The function @(tsee expr->priority) defines a mapping
       from the expressions of our abstract syntax to their priorities,
       e.g. @('(expr-binary (binop-add) ... ... ...)')
       and @('(expr-binary (binop-sub) ... ... ...)')
       are mapped to @('expr-priority-add'),
       the priority of additive expressions.
       The function @(tsee expr-priority-<=) defines
       a total order on expression priorities:
       see that function's documentation for details of
       how that total order is defined in relation to the grammar.")
     (xdoc::p
      "Besides the abstract syntactic expression to print,
       this printer function for expression has an argument
       that is the priority of the expression that must be printed
       at that point.
       At the top level, this second argument is
       the priority of top-level expressions,
       i.e. the priority that corresponds to
       the nonterminal <i>expression</i> [C17:6.5.17].
       As we descend into subexpressions,
       the second argument of this function is changed according to
       the grammar rule corresponding to the super-expression.
       For instance, when printing the left and right subexpressions
       of a super-expression @('(expr-binary (binop-add) left right ...)'),
       we recursively call the printer twice,
       once on @('left') and once on @('right').
       Because of the grammar rule
       <i>additive-expression:
          additive-expression <tt>+</tt> multiplicative-expression</i>
       that corresponds to the super-expression,
       the recursive call on @('left') will have as second argument
       the priority of <i>additive-expression</i>,
       while the recursive call on @('right') will have as second argument
       the priority of <i>multiplicative-expression</i>.
       The second argument of the printer is used as follows:
       the printer compares the second argument
       (i.e. the expected priority of the expression)
       with the priority of the expression passed as first argument
       (i.e. the actual priority of the expression),
       according to the total order on expression priorities;
       if the actual priority is greater than or equal to the expected priority,
       the expression is printed without parentheses,
       otherwise parentheses are added.
       The reason why no parentheses are needed in the first case is that
       the nonterminal for the expected priority can be expanded,
       possibly in multiple steps,
       into the nonterminal for the actual priority:
       or conversely, the actual expression can be parsed
       into an expression of the expected priority.
       The expansion is based on the grammar (sub)rules
       discussed in @(tsee expr-priority-<=).
       On the other hand,
       if the actual priority is less than the expected priority,
       there is no such possibility;
       by adding parentheses, we change the priority of the actual expression
       into the one at the top of the total order,
       i.e. the priority corresponding to <i>primary-expression</i>,
       which again lets the parenthesized expression be parsed
       into an expression of the expected priority.")
     (xdoc::p
      "For instance, consider the abstract syntax tree for @('(x + y) * z'),
       shown earlier as motivating example.
       Assume that it is printed as a top-level expression,
       i.e. that the second argument is the priority of <i>expression</i>
       (the expected priority).
       Since the actual priority of the expression is
       the one for <i>multiplicative-expression</i>,
       which is greater than or equal to the one for <i>expression</i>
       (via
       <i>assignment-expression</i>,
       <i>conditional-expression</i>,
       <i>logical-OR-expression</i>,
       <i>logical-AND-expression</i>,
       <i>inclusive-OR-expression</i>,
       <i>exclusive-OR-expression</i>,
       <i>AND-expression</i>,
       <i>equality-expression</i>,
       <i>relational-expression</i>,
       <i>shift-expression</i>, and
       <i>additive-expression</i>),
       no parentheses are printed at the top level.
       When printing the left subexpression @('x + y'),
       the expected priority is <i>multiplicative-expression</i>:
       since the actual priority of @('x + y') is <i>additive-expression</i>,
       which is less than the expected priority,
       parentheses must be added,
       as mentioned when the example was first presented.
       On the other hand, when printing the right subexpression @('z'),
       the expected priority is <i>cast-expression</i>:
       since the actual priority of @('z') is <i>primary-expression</i>,
       which is greater than the expected priority,
       no parentheses are printed.")
     (xdoc::p
      "The total order on expression priority only considers,
       as explained in @(tsee expr-priority-<=),
       (sub)rules of the form <i>nonterm1: nonterm2</i>
       where <i>nonterm2</i> is a single nonterminal.
       Rule definientia that are not single terminals
       are captured as tree structures in our abstract syntax,
       and thus have their own explicit priority.
       On the other hand, single-nonterminal definientia
       do not correspond to any tree structure,
       but rather allow the same expression to have, in effect,
       different priorities (a form of subtyping).")
     (xdoc::p
      "We treat the printing of conditional expressions
       slightly differently based on the printer option
       about parenthesizing nested conditional expressions.
       The difference is in the expected priority
       used for the `then' and `else' subexpressions.
       If that flag is not set,
       we print things with minimal parentheses,
       and therefore we use
       the lowest expression priority
       for `then' and the conditional grade for `else',
       consistently with the grammar rule for conditional expressions.
       This means that if the `then' and/or `else' is a conditional expression,
       it is not parenthesized.
       If instead the flag is set,
       then we use a higher-priority for both `then' and `else',
       precisely the priority just one higher than conditional expressions,
       namely the priority of logical disjunction.
       This means that if the `then' and/or `else' is a conditional expression,
       it is parenthesized, in order to raise its priority."))
    (b* ((actual-prio (expr->priority expr))
         (parenp (expr-priority-< actual-prio expected-prio))
         (pstate (if parenp
                     (print-astring "(" pstate)
                   pstate))
         (pstate
          (expr-case
           expr
           :ident (print-ident expr.ident pstate)
           :const (print-const expr.const pstate)
           :string
           (b* (((unless expr.strings)
                 (raise "Misusage error: ~
                         empty list of string literals.")
                 (pristate-fix pstate)))
             (print-stringlit-list expr.strings pstate))
           :paren
           (b* ((pstate (print-astring "(" pstate))
                (pstate (print-expr expr.inner (expr-priority-expr) pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :gensel
           (b* ((pstate (print-astring "_Generic(" pstate))
                (pstate (print-expr expr.control (expr-priority-asg) pstate))
                (pstate (print-astring ", " pstate))
                ((unless expr.assocs)
                 (raise "Misusage error: ~
                         empty generic association list.")
                 pstate)
                (pstate (print-genassoc-list expr.assocs pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :arrsub
           (b* ((pstate (print-expr expr.arg1 (expr-priority-postfix) pstate))
                (pstate (print-astring "[" pstate))
                (pstate (print-expr expr.arg2 (expr-priority-expr) pstate))
                (pstate (print-astring "]" pstate)))
             pstate)
           :funcall
           (b* ((pstate (print-expr expr.fun (expr-priority-postfix) pstate))
                (pstate (print-astring "(" pstate))
                (pstate (if expr.args
                            (print-expr-list expr.args pstate)
                          pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :member
           (b* ((pstate (print-expr expr.arg (expr-priority-postfix) pstate))
                (pstate (print-astring "." pstate))
                (pstate (print-ident expr.name pstate)))
             pstate)
           :memberp
           (b* ((pstate (print-expr expr.arg (expr-priority-postfix) pstate))
                (pstate (print-astring "->" pstate))
                (pstate (print-ident expr.name pstate)))
             pstate)
           :complit
           (b* ((pstate (print-astring "(" pstate))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ") {" pstate))
                (pstate
                 (if (consp expr.elems)
                     (b* ((pstate (print-desiniter-list expr.elems pstate))
                          (pstate (if expr.final-comma
                                      (print-astring ", }" pstate)
                                    (print-astring "}" pstate))))
                       pstate)
                   (print-astring " }" pstate))))
             pstate)
           :unary
           (if (or (unop-case expr.op :postinc)
                   (unop-case expr.op :postdec))
               (b* ((pstate
                     (print-expr expr.arg (expr-priority-postfix) pstate))
                    (pstate (print-unop expr.op pstate)))
                 pstate)
             (b* ((pstate (print-unop expr.op pstate))
                  ;; We add a space:
                  ;; - After sizeof/alignof unless the argument is
                  ;;   a parenthesized expression,
                  ;;   in which case we print sizeof/alignof(expr).
                  ;;   This is a bit more than needed
                  ;;   just to avoid ambiguity in the printed code:
                  ;;   we could avoid the space in other cases,
                  ;;   besides parenthesized expressions as arguments;
                  ;;   but the resulting code may look confusing
                  ;;   in those other cases without the space.
                  ;; - After + if the argument starts with +,
                  ;;   otherwise + + would be lexed as ++,
                  ;;   or + ++ would be lexed as ++ +.
                  ;; - After - if the argument starts with -,
                  ;;   otherwise - - would be lexed as --,
                  ;;   or - -- would be lexed as -- -.
                  ;; - After & if the argument starts with &,
                  ;;   otherwise & & would be lexed as &&,
                  ;;   or & && would be lexed as && &.
                  (spacep (or (and (or (unop-case expr.op :sizeof)
                                       (unop-case expr.op :alignof))
                                   (not (expr-case expr.arg :paren)))
                              (and (unop-case expr.op :plus)
                                   (expr-case expr.arg :unary)
                                   (unop-case (expr-unary->op expr.arg)
                                              '(:plus :preinc)))
                              (and (unop-case expr.op :minus)
                                   (expr-case expr.arg :unary)
                                   (unop-case (expr-unary->op expr.arg)
                                              '(:minus :predec)))
                              (and (unop-case expr.op :address)
                                   (or (and (expr-case expr.arg :unary)
                                            (unop-case (expr-unary->op expr.arg)
                                                       :address))
                                       (expr-case expr.arg :label-addr)))))
                  (pstate (if spacep
                              (print-astring " " pstate)
                            pstate))
                  (arg-priority (if (or (unop-case expr.op :preinc)
                                        (unop-case expr.op :predec)
                                        (unop-case expr.op :sizeof)
                                        (unop-case expr.op :alignof))
                                    (expr-priority-unary)
                                  (expr-priority-cast)))
                  (pstate (print-expr expr.arg arg-priority pstate)))
               pstate))
           :label-addr
           (b* ((pstate (print-astring "&&" pstate))
                (pstate (print-ident expr.arg pstate)))
             pstate)
           :sizeof
           (b* ((pstate (print-astring "sizeof(" pstate))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :sizeof-ambig (prog2$ (impossible) (pristate-fix pstate))
           :alignof
           (b* ((pstate (keyword-uscores-case
                         expr.uscores
                         :none (print-astring "_Alignof(" pstate)
                         :start (print-astring "__alignof(" pstate)
                         :both (print-astring "__alignof__(" pstate)))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :alignof-ambig (prog2$ (impossible) (pristate-fix pstate))
           :cast
           (b* ((pstate (print-astring "(" pstate))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ") " pstate))
                (pstate (print-expr expr.arg (expr-priority-cast) pstate)))
             pstate)
           :binary
           (b* (((mv expected-arg1-prio expected-arg2-prio)
                 (binop-expected-priorities expr.op))
                (pstate (print-expr expr.arg1 expected-arg1-prio pstate))
                (pstate (print-astring " " pstate))
                (pstate (print-binop expr.op pstate))
                (pstate (print-astring " " pstate))
                (pstate (print-expr expr.arg2 expected-arg2-prio pstate)))
             pstate)
           :cond
           (b* ((raise-prio
                 (priopt->paren-nested-conds (pristate->options pstate)))
                (pstate (print-expr expr.test (expr-priority-logor) pstate))
                (pstate (print-astring " ? " pstate))
                (pstate (expr-option-case
                         expr.then
                         :some (b* ((pstate
                                     (print-expr expr.then.val
                                                 (if raise-prio
                                                     (expr-priority-logor)
                                                   (expr-priority-expr))
                                                 pstate))
                                    (pstate (print-astring " " pstate)))
                                 pstate)
                         :none pstate))
                (pstate (print-astring ": " pstate))
                (pstate (print-expr expr.else
                                    (if raise-prio
                                        (expr-priority-logor)
                                      (expr-priority-cond))
                                    pstate)))
             pstate)
           :comma
           (b* ((pstate (print-expr expr.first (expr-priority-expr) pstate))
                (pstate (print-astring ", " pstate))
                (pstate (print-expr expr.next (expr-priority-asg) pstate)))
             pstate)
           :cast/call-ambig (prog2$ (impossible) (pristate-fix pstate))
           :cast/mul-ambig (prog2$ (impossible) (pristate-fix pstate))
           :cast/add-ambig (prog2$ (impossible) (pristate-fix pstate))
           :cast/sub-ambig (prog2$ (impossible) (pristate-fix pstate))
           :cast/and-ambig (prog2$ (impossible) (pristate-fix pstate))
           :cast/logand-ambig (prog2$ (impossible) (pristate-fix pstate))
           :stmt
           (b* ((pstate (print-astring "(" pstate))
                (pstate (print-comp-stmt expr.stmt pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :tycompat
           (b* ((pstate (print-astring "__builtin_types_compatible_p(" pstate))
                (pstate (print-tyname expr.type1 pstate))
                (pstate (print-astring ", " pstate))
                (pstate (print-tyname expr.type2 pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :offsetof
           (b* ((pstate (print-astring "__builtin_offsetof(" pstate))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ", " pstate))
                (pstate (print-member-designor expr.member pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :va-arg
           (b* ((pstate (print-astring "__builtin_va_arg(" pstate))
                (pstate (print-expr expr.list (expr-priority-asg) pstate))
                (pstate (print-astring ", " pstate))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :convertvector
           (b* ((pstate (print-astring "__builtin_convertvector(" pstate))
                (pstate (print-expr expr.vec (expr-priority-asg) pstate))
                (pstate (print-astring ", " pstate))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :bit-cast
           (b* ((pstate (print-astring "__builtin_bit_cast(" pstate))
                (pstate (print-tyname expr.type pstate))
                (pstate (print-astring ", " pstate))
                (pstate (print-expr expr.arg (expr-priority-expr) pstate))
                (pstate (print-astring ")" pstate)))
             pstate)
           :extension
           (b* ((pstate (print-astring "__extension__ " pstate))
                (pstate (print-expr expr.expr (expr-priority-cast) pstate)))
             pstate)))
         (pstate (if parenp
                     (print-astring ")" pstate)
                   pstate)))
      pstate)
    :measure (expr-count expr))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-expr-list ((exprs expr-listp) (pstate pristatep))
    :guard (and (consp exprs)
                (expr-list-unambp exprs)
                (expr-list-aidentp exprs (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more expressions, separated by commas."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is used to print argument expressions of function calls,
       as well as parameters of GCC attributes
       if GCC/Clang extensions are supported.")
     (xdoc::p
      "The case of an empty expression list
       is handled in @(tsee print-expr).
       This function is called when there is at least one.")
     (xdoc::p
      "This is why we separate the expressions with commas.
       Since the grammar rule for @('argument-expression-list')
       uses assignment expressions,
       we pass that priority to @(tsee print-expr)."))
    (b* (((unless (mbt (consp exprs))) (pristate-fix pstate))
         (pstate (print-expr (car exprs) (expr-priority-asg) pstate))
         ((when (endp (cdr exprs))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-expr-list (cdr exprs) pstate))
    :measure (expr-list-count exprs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-const-expr ((cexpr const-exprp) (pstate pristatep))
    :guard (and (const-expr-unambp cexpr)
                (const-expr-aidentp cexpr (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a constant expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "A constant expression is
       a synonym of a conditional expression in the grammar,
       so we use that as priority."))
    (print-expr (const-expr->expr cexpr) (expr-priority-cond) pstate)
    :measure (const-expr-count cexpr))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-genassoc ((genassoc genassocp) (pstate pristatep))
    :guard (and (genassoc-unambp genassoc)
                (genassoc-aidentp genassoc (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a generic association."
    (genassoc-case
     genassoc
     :type
     (b* ((pstate (print-tyname genassoc.type pstate))
          (pstate (print-astring ": " pstate))
          (pstate (print-expr genassoc.expr (expr-priority-asg) pstate)))
       pstate)
     :default
     (b* ((pstate (print-astring "default: " pstate))
          (pstate (print-expr genassoc.expr (expr-priority-asg) pstate)))
       pstate))
    :measure (genassoc-count genassoc))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-genassoc-list ((genassocs genassoc-listp) (pstate pristatep))
    :guard (and (consp genassocs)
                (genassoc-list-unambp genassocs)
                (genassoc-list-aidentp genassocs (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more generic associations,
            separated by commas."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is called by @(tsee print-expr),
       which ensures that the list is not empty."))
    (b* (((unless (mbt (consp genassocs))) (pristate-fix pstate))
         (pstate (print-genassoc (car genassocs) pstate))
         ((when (endp (cdr genassocs))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-genassoc-list (cdr genassocs) pstate))
    :measure (genassoc-list-count genassocs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-member-designor ((memdes member-designorp) (pstate pristatep))
    :guard (and (member-designor-unambp memdes)
                (member-designor-aidentp memdes (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a member designator."
    (member-designor-case
     memdes
     :ident (print-ident memdes.ident pstate)
     :dot (b* ((pstate (print-member-designor memdes.member pstate))
               (pstate (print-astring "." pstate))
               (pstate (print-ident memdes.name pstate)))
            pstate)
     :sub (b* ((pstate (print-member-designor memdes.member pstate))
               (pstate (print-astring "[" pstate))
               (pstate (print-expr memdes.index (expr-priority-expr) pstate))
               (pstate (print-astring "]" pstate)))
            pstate))
    :measure (member-designor-count memdes))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-type-spec ((tyspec type-specp)
                           (inlinep booleanp)
                           (pstate pristatep))
    :guard (and (type-spec-unambp tyspec)
                (type-spec-aidentp tyspec (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a type specifier."
    :long
    (xdoc::topstring
     (xdoc::p
      "The @('inlinep') flag is always @('t') except when
       the type specifier is a structure or union specifier
       and additional conditions are satisfied (see callers)."))
    (type-spec-case
     tyspec
     :void (print-astring "void" pstate)
     :char (print-astring "char" pstate)
     :short (print-astring "short" pstate)
     :int (print-astring "int" pstate)
     :long (print-astring "long" pstate)
     :float (print-astring "float" pstate)
     :double (print-astring "double" pstate)
     :signed (keyword-uscores-case
              tyspec.uscores
              :none (print-astring "signed" pstate)
              :start (print-astring "__signed" pstate)
              :both (print-astring "__signed__" pstate))
     :unsigned (print-astring "unsigned" pstate)
     :bool (if tyspec.uscore
               (print-astring "_Bool" pstate)
             (print-astring "bool" pstate))
     :complex (keyword-uscores-case
               tyspec.uscores
               :none (print-astring "_Complex" pstate)
               :start (print-astring "__complex" pstate)
               :both (print-astring "__complex__" pstate))
     :atomic (b* ((pstate (print-astring "_Atomic(" pstate))
                  (pstate (print-tyname tyspec.type pstate))
                  (pstate (print-astring ")" pstate)))
               pstate)
     :struct (b* ((pstate (print-astring "struct " pstate))
                  (pstate (print-struni-spec tyspec.spec inlinep pstate)))
               pstate)
     :union (b* ((pstate (print-astring "union " pstate))
                 (pstate (print-struni-spec tyspec.spec inlinep pstate)))
              pstate)
     :enum (b* ((pstate (print-astring "enum " pstate))
                (pstate (print-enum-spec tyspec.spec pstate)))
             pstate)
     :typedef (print-ident tyspec.name pstate)
     :int128 (print-astring "__int128" pstate)
     :locase-float128 (print-astring "__float128" pstate)
     :float16 (print-astring "_Float16" pstate)
     :float16x (print-astring "_Float16x" pstate)
     :float32 (print-astring "_Float32" pstate)
     :float32x (print-astring "_Float32x" pstate)
     :float64 (print-astring "_Float64" pstate)
     :float64x (print-astring "_Float64x" pstate)
     :float128 (print-astring "_Float128" pstate)
     :float128x (print-astring "_Float128x" pstate)
     :bf16 (print-astring "__bf16" pstate)
     :struct-empty (b* ((pstate (print-astring "struct" pstate))
                        (pstate (if (consp tyspec.attribs)
                                    (b* ((pstate (print-astring " " pstate))
                                         (pstate (print-attrib-spec-list
                                                  tyspec.attribs pstate)))
                                      pstate)
                                  pstate))
                        (pstate (if tyspec.name?
                                    (b* ((pstate (print-astring " " pstate))
                                         (pstate (print-ident tyspec.name?
                                                              pstate)))
                                      pstate)
                                  pstate))
                        (pstate (print-astring " { }" pstate)))
                     pstate)
     :typeof-expr
     (b* ((pstate (keyword-uscores-case
                   tyspec.uscores
                   :none (print-astring "typeof(" pstate)
                   :start (print-astring "__typeof(" pstate)
                   :both (print-astring "__typeof__(" pstate)))
          (pstate (print-expr tyspec.expr (expr-priority-expr) pstate))
          (pstate (print-astring ")" pstate)))
       pstate)
     :typeof-type
     (b* ((pstate (keyword-uscores-case
                   tyspec.uscores
                   :none (print-astring "typeof(" pstate)
                   :start (print-astring "__typeof(" pstate)
                   :both (print-astring "__typeof__(" pstate)))
          (pstate (print-tyname tyspec.type pstate))
          (pstate (print-astring ")" pstate)))
       pstate)
     :typeof-ambig (prog2$ (impossible) (pristate-fix pstate))
     :auto-type (print-astring "__auto_type" pstate)
     :intcap (print-astring "__intcap" pstate))
    :measure (type-spec-count tyspec))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-spec/qual ((specqual spec/qual-p) (pstate pristatep))
    :guard (and (spec/qual-unambp specqual)
                (spec/qual-aidentp specqual (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a specifier or qualifier."
    (spec/qual-case
     specqual
     :typespec (print-type-spec specqual.spec t pstate)
     :typequal (print-type-qual specqual.qual pstate)
     :align (print-align-spec specqual.spec pstate)
     :attrib (print-attrib-spec specqual.spec pstate))
    :measure (spec/qual-count specqual))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-spec/qual-list ((specquals spec/qual-listp) (pstate pristatep))
    :guard (and (consp specquals)
                (spec/qual-list-unambp specquals)
                (spec/qual-list-aidentp specquals (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more specifiers and qualifiers,
            separated by spaces."
    (b* (((unless (mbt (consp specquals))) (pristate-fix pstate))
         (pstate (print-spec/qual (car specquals) pstate))
         ((when (endp (cdr specquals))) pstate)
         (pstate (print-astring " " pstate)))
      (print-spec/qual-list (cdr specquals) pstate))
    :measure (spec/qual-list-count specquals))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-align-spec ((alignspec align-specp) (pstate pristatep))
    :guard (and (align-spec-unambp alignspec)
                (align-spec-aidentp alignspec (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an alignment specifier."
    (b* ((uscore (align-spec-case
                  alignspec
                  :alignas-type alignspec.uscore
                  :alignas-expr alignspec.uscore
                  :alignas-ambig alignspec.uscore))
         (pstate (if uscore
                     (print-astring "_Alignas(" pstate)
                   (print-astring "alignas(" pstate)))
         (pstate
          (align-spec-case
           alignspec
           :alignas-type (print-tyname alignspec.type pstate)
           :alignas-expr (print-const-expr alignspec.expr pstate)
           :alignas-ambig (prog2$ (impossible) (pristate-fix pstate))))
         (pstate (print-astring ")" pstate)))
      pstate)
    :measure (align-spec-count alignspec))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-decl-spec ((declspec decl-specp)
                           (inlinep booleanp)
                           (pstate pristatep))
    :guard (and (decl-spec-unambp declspec)
                (decl-spec-aidentp declspec (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a declaration specifier."
    :long
    (xdoc::topstring
     (xdoc::p
      "The @('inlinep') flag is always @('t') except when
       the declaration is a type specifier
       that is a structure or union specifier
       and additional conditions are satisfied (see callers)."))
    (decl-spec-case
     declspec
     :stoclass (print-stor-spec declspec.spec pstate)
     :typespec (print-type-spec declspec.spec inlinep pstate)
     :typequal (print-type-qual declspec.qual pstate)
     :function (print-fun-spec declspec.spec pstate)
     :align (print-align-spec declspec.spec pstate)
     :attrib (print-attrib-spec declspec.spec pstate)
     :stdcall (print-astring "__stdcall" pstate)
     :declspec (b* ((pstate (print-astring "__declspec(" pstate))
                    (pstate (print-ident declspec.arg pstate))
                    (pstate (print-astring ")" pstate)))
                 pstate))
    :measure (decl-spec-count declspec))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-decl-spec-list ((declspecs decl-spec-listp)
                                (inlinep booleanp)
                                (pstate pristatep))
    :guard (and (consp declspecs)
                (decl-spec-list-unambp declspecs)
                (decl-spec-list-aidentp declspecs
                                        (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more declaration specifiers,
            separated by spaces."
    :long
    (xdoc::topstring
     (xdoc::p
      "The @('inlinep') flag is always @('t') except when
       the list consists of one declaration specifier
       that is a type specifier that is a structure or union specifier
       and additional conditions are satisfied (see callers)."))
    (b* (((unless (mbt (consp declspecs))) (pristate-fix pstate))
         (pstate (print-decl-spec (car declspecs) inlinep pstate))
         ((when (endp (cdr declspecs))) pstate)
         (pstate (print-astring " " pstate)))
      (print-decl-spec-list (cdr declspecs) inlinep pstate))
    :measure (decl-spec-list-count declspecs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-typequal/attribspec ((tyqualattrib typequal/attribspec-p)
                                     (pstate pristatep))
    :guard (typequal/attribspec-aidentp tyqualattrib
                                        (pristate->dialect pstate))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a type qualifier or attribute specifier."
    (typequal/attribspec-case
     tyqualattrib
     :type (print-type-qual tyqualattrib.qual pstate)
     :attrib (print-attrib-spec tyqualattrib.spec pstate))
    :measure (typequal/attribspec-count tyqualattrib))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-typequal/attribspec-list
    ((tyqualattribs typequal/attribspec-listp)
     (pstate pristatep))
    :guard (and (consp tyqualattribs)
                (typequal/attribspec-list-aidentp
                 tyqualattribs (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more
            type qualifiers and attribute specifiers,
            separated by spaces."
    (b* (((unless (mbt (consp tyqualattribs))) (pristate-fix pstate))
         (pstate (print-typequal/attribspec (car tyqualattribs) pstate))
         ((when (endp (cdr tyqualattribs))) pstate)
         (pstate (print-astring " " pstate)))
      (print-typequal/attribspec-list (cdr tyqualattribs) pstate))
    :measure (typequal/attribspec-list-count tyqualattribs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-typequal/attribspec-list-list
    ((tyqualattribss typequal/attribspec-list-listp)
     (pstate pristatep))
    :guard (and (consp tyqualattribss)
                (typequal/attribspec-list-list-aidentp
                 tyqualattribss (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list or one or more lists of
            type qualifiers and attribute specifiers
            corresponding to a `pointer' in the grammar."
    :long
    (xdoc::topstring
     (xdoc::p
      "Our abstract syntax uses lists of lists of
       type qualifiers and attribute specifiers
       to model what the grammar calls `pointer',
       which is a sequence of one or more stars,
       each star followed by zero or more
       type qualifiers and attribute specifiers;
       see @(tsee declor) and @(tsee absdeclor).
       Here we print such a `pointer',
       from its representation as a list of lists of
       type qualifiers and attribute specifiers.")
     (xdoc::p
      "The outer list must not be empty, as required in the guard.
       We go through each inner list, printing a star for each;
       if the inner list under consideration is empty,
       the star is all we print;
       if the inner list is not empty,
       we also print a space,
       the type qualifiers and attribute specifiers (separated by spaces),
       and a space.
       That is, we provide separation when there are
       type qualifiers or attribute specifiers.
       But there are no extra separations for stars,
       e.g. we print @('**') for the list of lists @('(list nil nil)').
       Note that the last inner list is printed as just star."))
    (b* (((unless (mbt (consp tyqualattribss))) (pristate-fix pstate))
         (pstate (print-astring "*" pstate))
         (tyqualattribs (car tyqualattribss))
         (pstate (if (consp tyqualattribs)
                     (b* ((pstate (print-astring " " pstate))
                          (pstate (print-typequal/attribspec-list tyqualattribs
                                                                  pstate))
                          (pstate (print-astring " " pstate)))
                       pstate)
                   pstate))
         ((when (endp (cdr tyqualattribss))) pstate))
      (print-typequal/attribspec-list-list (cdr tyqualattribss) pstate))
    :measure (typequal/attribspec-list-list-count tyqualattribss))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-initer ((initer initerp) (pstate pristatep))
    :guard (and (initer-unambp initer)
                (initer-aidentp initer (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an initializer."
    :long
    (xdoc::topstring
     (xdoc::p
      "In the single initializer case,
       the expression is regarded as an assignment expression,
       according to the grammar.")
     (xdoc::p
      "For the list case, we ensure that the list is not empty."))
    (initer-case
     initer
     :single (print-expr initer.expr (expr-priority-asg) pstate)
     :list (b* ((pstate (print-astring "{" pstate))
                ((unless initer.elems)
                 (raise "Misusage error: ~
                         empty list of initializers.")
                 pstate)
                (pstate (print-desiniter-list initer.elems pstate))
                (pstate (if initer.final-comma
                            (print-astring ", }" pstate)
                          (print-astring "}" pstate))))
             pstate))
    :measure (initer-count initer))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-desiniter ((desiniter desiniterp) (pstate pristatep))
    :guard (and (desiniter-unambp desiniter)
                (desiniter-aidentp desiniter (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an initializer with optional designations."
    (b* (((desiniter desiniter) desiniter)
         (pstate (if desiniter.designors
                     (b* ((pstate (print-designor-list desiniter.designors
                                                       pstate))
                          (pstate (print-astring " = " pstate)))
                       pstate)
                   pstate))
         (pstate (print-initer desiniter.initer pstate)))
      pstate)
    :measure (desiniter-count desiniter))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-desiniter-list ((desiniters desiniter-listp)
                                (pstate pristatep))
    :guard (and (consp desiniters)
                (desiniter-list-unambp desiniters)
                (desiniter-list-aidentp desiniters
                                        (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more initializers with optional designations,
            separated by commas."
    (b* (((unless (mbt (consp desiniters))) (pristate-fix pstate))
         (pstate (print-desiniter (car desiniters) pstate))
         ((when (endp (cdr desiniters))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-desiniter-list (cdr desiniters) pstate))
    :measure (desiniter-list-count desiniters))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-designor ((designor designorp) (pstate pristatep))
    :guard (and (designor-unambp designor)
                (designor-aidentp designor (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a designator."
    (designor-case
     designor
     :sub (b* ((pstate (print-astring "[" pstate))
               (pstate (print-const-expr designor.index pstate))
               (pstate
                (const-expr-option-case
                 designor.range?
                 :some (b* ((pstate (print-astring "..." pstate))
                            (pstate (print-const-expr designor.range?.val
                                                      pstate)))
                         pstate)
                 :none pstate))
               (pstate (print-astring "]" pstate)))
            pstate)
     :dot (b* ((pstate (print-astring "." pstate))
               (pstate (print-ident designor.name pstate)))
            pstate))
    :measure (designor-count designor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-designor-list ((designors designor-listp)
                               (pstate pristatep))
    :guard (and (consp designors)
                (designor-list-unambp designors)
                (designor-list-aidentp designors (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more designators."
    :long
    (xdoc::topstring
     (xdoc::p
      "We print no separation between the designators."))
    (b* (((unless (mbt (consp designors))) (pristate-fix pstate))
         (pstate (print-designor (car designors) pstate))
         ((when (endp (cdr designors))) pstate))
      (print-designor-list (cdr designors) pstate))
    :measure (designor-list-count designors))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-declor ((declor declorp) (pstate pristatep))
    :guard (and (declor-unambp declor)
                (declor-aidentp declor (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a declarator."
    (b* (((declor declor) declor)
         (pstate (if (consp declor.pointers)
                     (print-typequal/attribspec-list-list declor.pointers
                                                          pstate)
                   pstate))
         (pstate (print-dirdeclor declor.direct pstate)))
      pstate)
    :measure (declor-count declor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-dirdeclor ((dirdeclor dirdeclorp) (pstate pristatep))
    :guard (and (dirdeclor-unambp dirdeclor)
                (dirdeclor-aidentp dirdeclor (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a direct declarator."
    :long
    (xdoc::topstring
     (xdoc::p
      "For the @(':array-static2') case,
       we ensure that the list of type qualifiers is not empty,
       as required in the grammar.")
     (xdoc::p
      "For the @(':function-params') case,
       we ensure that the list of parameter declarations is not empty,
       as required in the grammar."))
    (dirdeclor-case
     dirdeclor
     :ident (print-ident dirdeclor.ident pstate)
     :paren (b* ((pstate (print-astring "(" pstate))
                 (pstate (print-declor dirdeclor.inner pstate))
                 (pstate (print-astring ")" pstate)))
              pstate)
     :array
     (b* ((pstate (print-dirdeclor dirdeclor.declor pstate))
          (pstate (print-astring "[" pstate))
          (pstate (if dirdeclor.qualspecs
                      (print-typequal/attribspec-list dirdeclor.qualspecs
                                                      pstate)
                    pstate))
          (pstate (if (and dirdeclor.qualspecs
                           dirdeclor.size?)
                      (print-astring " " pstate)
                    pstate))
          (pstate (if (expr-option-case dirdeclor.size? :some)
                      (print-expr (expr-option-some->val dirdeclor.size?)
                                  (expr-priority-asg)
                                  pstate)
                    pstate))
          (pstate (print-astring "]" pstate)))
       pstate)
     :array-static1
     (b* ((pstate (print-dirdeclor dirdeclor.declor pstate))
          (pstate (print-astring "[static " pstate))
          (pstate (if dirdeclor.qualspecs
                      (b* ((pstate (print-typequal/attribspec-list
                                    dirdeclor.qualspecs
                                    pstate))
                           (pstate (print-astring " " pstate)))
                        pstate)
                    pstate))
          (pstate (print-expr dirdeclor.size (expr-priority-asg) pstate))
          (pstate (print-astring "]" pstate)))
       pstate)
     :array-static2
     (b* ((pstate (print-dirdeclor dirdeclor.declor pstate))
          ((unless dirdeclor.qualspecs)
           (raise "Misusage error: ~
                   empty list of type qualifiers.")
           pstate)
          (pstate (print-astring "[" pstate))
          (pstate (print-typequal/attribspec-list dirdeclor.qualspecs pstate))
          (pstate (print-astring " static " pstate))
          (pstate (print-expr dirdeclor.size (expr-priority-asg) pstate))
          (pstate (print-astring "]" pstate)))
       pstate)
     :array-star
     (b* ((pstate (print-dirdeclor dirdeclor.declor pstate))
          (pstate (print-astring "[" pstate))
          (pstate (if dirdeclor.qualspecs
                      (b* ((pstate (print-typequal/attribspec-list
                                    dirdeclor.qualspecs
                                    pstate))
                           (pstate (print-astring " " pstate)))
                        pstate)
                    pstate))
          (pstate (print-astring "*]" pstate)))
       pstate)
     :function-params
     (b* ((pstate (print-dirdeclor dirdeclor.declor pstate))
          (pstate (print-astring "(" pstate))
          ;; We relax this check for now, but we will re-introduce it
          ;; after we add an elaboration of the abstract syntax
          ;; that turns empty :function-params into empty :function-names,
          ;; consistently with the grammar:
          ;; ((unless dirdeclor.params)
          ;;  (raise "Misusage error: ~
          ;;          empty parameters.")
          ;;  pstate)
          (pstate (if dirdeclor.params
                      (print-param-declon-list dirdeclor.params pstate)
                    pstate))
          (pstate (if dirdeclor.ellipsis
                      (print-astring (if dirdeclor.params ", ...)" "...)")
                                     pstate)
                    (print-astring ")" pstate))))
       pstate)
     :function-names
     (b* ((pstate (print-dirdeclor dirdeclor.declor pstate))
          (pstate (print-astring "(" pstate))
          (pstate (if dirdeclor.names
                      (print-ident-list dirdeclor.names pstate)
                    pstate))
          (pstate (print-astring ")" pstate)))
       pstate))
    :measure (dirdeclor-count dirdeclor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-absdeclor ((absdeclor absdeclorp) (pstate pristatep))
    :guard (and (absdeclor-unambp absdeclor)
                (absdeclor-aidentp absdeclor (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an abstract declarator."
    :long
    (xdoc::topstring
     (xdoc::p
      "We ensure that the abstract declarator is not empty,
       i.e. it has at least the pointer part
       or the direct abstract declarator part."))
    (b* (((absdeclor absdeclor) absdeclor)
         ((unless (or absdeclor.pointers
                      absdeclor.direct?))
          (raise "Misusage error: ~
                  empty abstract declarator.")
          (pristate-fix pstate))
         (pstate (if absdeclor.pointers
                     (print-typequal/attribspec-list-list absdeclor.pointers
                                                          pstate)
                   pstate))
         (pstate (if (dirabsdeclor-option-case absdeclor.direct? :some)
                     (print-dirabsdeclor (dirabsdeclor-option-some->val
                                          absdeclor.direct?)
                                         pstate)
                   pstate)))
      pstate)
    :measure (absdeclor-count absdeclor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-dirabsdeclor ((dirabsdeclor dirabsdeclorp) (pstate pristatep))
    :guard (and (dirabsdeclor-unambp dirabsdeclor)
                (dirabsdeclor-aidentp dirabsdeclor
                                      (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a direct abstract declarator."
    (dirabsdeclor-case
     dirabsdeclor
     :dummy-base
     (prog2$ (raise "Misusage error: ~
                     dummy base case of direct abstract declarator.")
             (pristate-fix pstate))
     :paren
     (b* ((pstate (print-astring "(" pstate))
          (pstate (print-absdeclor dirabsdeclor.inner pstate))
          (pstate (print-astring ")" pstate)))
       pstate)
     :array
     (b* ((pstate (if (dirabsdeclor-option-case dirabsdeclor.declor? :some)
                      (print-dirabsdeclor
                       (dirabsdeclor-option-some->val dirabsdeclor.declor?)
                       pstate)
                    pstate))
          (pstate (print-astring "[" pstate))
          (pstate (if dirabsdeclor.qualspecs
                      (print-typequal/attribspec-list dirabsdeclor.qualspecs
                                                      pstate)
                    pstate))
          (pstate (if (and dirabsdeclor.qualspecs
                           dirabsdeclor.size?)
                      (print-astring " " pstate)
                    pstate))
          (pstate (if (expr-option-case dirabsdeclor.size? :some)
                      (print-expr (expr-option-some->val dirabsdeclor.size?)
                                  (expr-priority-asg)
                                  pstate)
                    pstate))
          (pstate (print-astring "]" pstate)))
       pstate)
     :array-static1
     (b* ((pstate (if (dirabsdeclor-option-case dirabsdeclor.declor? :some)
                      (print-dirabsdeclor
                       (dirabsdeclor-option-some->val dirabsdeclor.declor?)
                       pstate)
                    pstate))
          (pstate (print-astring "[static " pstate))
          (pstate (if dirabsdeclor.qualspecs
                      (b* ((pstate (print-typequal/attribspec-list
                                    dirabsdeclor.qualspecs
                                    pstate))
                           (pstate (print-astring " " pstate)))
                        pstate)
                    pstate))
          (pstate (print-expr dirabsdeclor.size (expr-priority-asg) pstate))
          (pstate (print-astring "]" pstate)))
       pstate)
     :array-static2
     (b* ((pstate (if (dirabsdeclor-option-case dirabsdeclor.declor? :some)
                      (print-dirabsdeclor
                       (dirabsdeclor-option-some->val dirabsdeclor.declor?)
                       pstate)
                    pstate))
          ((unless dirabsdeclor.qualspecs)
           (raise "Misusage error: ~
                   empty list of type qualifiers.")
           (pristate-fix pstate))
          (pstate (print-astring "[" pstate))
          (pstate (print-typequal/attribspec-list dirabsdeclor.qualspecs pstate))
          (pstate (print-astring " static " pstate))
          (pstate (print-expr dirabsdeclor.size (expr-priority-asg) pstate))
          (pstate (print-astring "]" pstate)))
       pstate)
     :array-star
     (b* ((pstate (if (dirabsdeclor-option-case dirabsdeclor.declor? :some)
                      (print-dirabsdeclor
                       (dirabsdeclor-option-some->val dirabsdeclor.declor?)
                       pstate)
                    pstate))
          (pstate (print-astring "[*]" pstate)))
       pstate)
     :function
     (b* ((pstate (if (dirabsdeclor-option-case dirabsdeclor.declor? :some)
                      (print-dirabsdeclor
                       (dirabsdeclor-option-some->val dirabsdeclor.declor?)
                       pstate)
                    pstate))
          (pstate (print-astring "(" pstate))
          (pstate (if dirabsdeclor.params
                      (print-param-declon-list dirabsdeclor.params pstate)
                    pstate))
          (pstate (if dirabsdeclor.ellipsis
                      (print-astring (if dirabsdeclor.params ", ...)" "...)")
                                     pstate)
                    (print-astring ")" pstate))))
       pstate))
    :measure (dirabsdeclor-count dirabsdeclor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-param-declon ((param param-declonp) (pstate pristatep))
    :guard (and (param-declon-unambp param)
                (param-declon-aidentp param (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a parameter declaration."
    :long
    (xdoc::topstring
     (xdoc::p
      "We ensure that there are declaration specifiers."))
    (b* (((param-declon param) param)
         ((unless param.specs)
          (raise "Misusage error: no declaration specifiers.")
          (pristate-fix pstate))
         (pstate (print-decl-spec-list param.specs t pstate))
         (pstate (print-param-declor param.declor pstate))
         (pstate (if (consp param.attribs)
                     (b* ((pstate (print-astring " " pstate))
                          (pstate (print-attrib-spec-list param.attribs
                                                          pstate)))
                       pstate)
                   pstate)))
      pstate)
    :measure (param-declon-count param))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-param-declon-list ((params param-declon-listp)
                                   (pstate pristatep))
    :guard (and (consp params)
                (param-declon-list-unambp params)
                (param-declon-list-aidentp params
                                           (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more parameter declarations,
            separated by commas."
    (b* (((unless (mbt (consp params))) (pristate-fix pstate))
         (pstate (print-param-declon (car params) pstate))
         ((when (endp (cdr params))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-param-declon-list (cdr params) pstate))
    :measure (param-declon-list-count params))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-param-declor ((paramdeclor param-declorp) (pstate pristatep))
    :guard (and (param-declor-unambp paramdeclor)
                (param-declor-aidentp paramdeclor (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a parameter declarator."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is always called after printing
       the declaration specifiers that start a parameter declaration.
       Thus, if the parameter declarator is present,
       we print a space to separate the declaration specifiers
       from the declarator or abstract declarator."))
    (param-declor-case
     paramdeclor
     :nonabstract (b* ((pstate (print-astring " " pstate))
                       (pstate (print-declor paramdeclor.declor pstate)))
                    pstate)
     :abstract (b* ((pstate (print-astring " " pstate))
                    (pstate (print-absdeclor paramdeclor.declor pstate)))
                 pstate)
     :none (pristate-fix pstate)
     :ambig (prog2$ (impossible) (pristate-fix pstate)))
    :measure (param-declor-count paramdeclor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-tyname ((tyname tynamep) (pstate pristatep))
    :guard (and (tyname-unambp tyname)
                (tyname-aidentp tyname (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a type name."
    :long
    (xdoc::topstring
     (xdoc::p
      "We ensure that the list of specifiers and qualifiers is not empty."))
    (b* (((tyname tyname) tyname)
         ((unless tyname.specquals)
          (raise "Misusage error: empty list of specifiers and qualifiers.")
          (pristate-fix pstate))
         (pstate (print-spec/qual-list tyname.specquals pstate))
         ((unless (absdeclor-option-case tyname.declor? :some)) pstate)
         (pstate (print-astring " " pstate))
         (pstate (print-absdeclor (absdeclor-option-some->val tyname.declor?)
                                  pstate)))
      pstate)
    :measure (tyname-count tyname))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-struni-spec ((struni-spec struni-specp)
                             (inlinep booleanp)
                             (pstate pristatep))
    :guard (and (struni-spec-unambp struni-spec)
                (struni-spec-aidentp struni-spec (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a structure or union specifier."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is called after printing
       the @('struct') or @('union') keyword followed by a space.
       Here we print what comes after that keyword.")
     (xdoc::p
      "The @('inlinep') flag says whether
       the members (if any) of structure or union specifier
       should be printed as part of the current line,
       or in multiple lines with identantation.
       This is always @('t') except under some conditions (see callers).")
     (xdoc::p
      "We ensure that this is not empty, i.e. that there is at least
       the identifier or a non-empty member list."))
    (b* (((struni-spec struni-spec) struni-spec)
         (pstate (if (consp struni-spec.attribs)
                     (b* ((pstate (print-attrib-spec-list struni-spec.attribs
                                                          pstate))
                          (pstate (print-astring " " pstate)))
                       pstate)
                   pstate))
         ((unless (or (ident-option-case struni-spec.name? :some)
                      struni-spec.members))
          (raise "Misusage error: empty structure or union specifier.")
          (pristate-fix pstate))
         (pstate (ident-option-case
                  struni-spec.name?
                  :some (print-ident struni-spec.name?.val pstate)
                  :none pstate))
         ((when (not struni-spec.members)) pstate)
         (pstate (if struni-spec.name?
                     (print-astring " " pstate)
                   pstate))
         (pstate (print-astring "{" pstate))
         (pstate (if inlinep
                     (print-astring " " pstate)
                   (b* ((pstate (print-new-line pstate))
                        (pstate (inc-pristate-indent pstate)))
                     pstate)))
         (pstate (print-struct-declon-list struni-spec.members inlinep pstate))
         (pstate (if inlinep
                     (print-astring " " pstate)
                   (print-indent (dec-pristate-indent pstate))))
         (pstate (print-astring "}" pstate)))
      pstate)
    :measure (struni-spec-count struni-spec))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-struct-declon ((structdeclon struct-declonp)
                               (inlinep booleanp)
                               (pstate pristatep))
    :guard (and (struct-declon-unambp structdeclon)
                (struct-declon-aidentp structdeclon
                                       (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a structure declaration."
    :long
    (xdoc::topstring
     (xdoc::p
      "The @('inlinep') flag says whether the structure declaration
       should be printed as part of the current line
       or as its own indented line.")
     (xdoc::p
      "For the case of a member, we ensure that
       the list of specifiers and qualifiers is not empty,
       as required in the grammar."))
    (b* ((pstate (if inlinep
                     pstate
                   (print-indent pstate)))
         (pstate
          (struct-declon-case
           structdeclon
           :member
           (b* ((pstate (if structdeclon.extension
                            (print-astring "__extension__ " pstate)
                          (pristate-fix pstate)))
                ((unless structdeclon.specquals)
                 (raise "Misusage error: empty specifier/qualifier list.")
                 pstate)
                (pstate (print-spec/qual-list structdeclon.specquals pstate))
                (pstate (if structdeclon.declors
                            (b* ((pstate (print-astring " " pstate))
                                 (pstate
                                  (print-struct-declor-list structdeclon.declors
                                                            pstate)))
                              pstate)
                          pstate))
                (pstate (if structdeclon.attribs
                            (b* ((pstate (print-astring " " pstate))
                                 (pstate (print-attrib-spec-list
                                          structdeclon.attribs pstate)))
                              pstate)
                          pstate))
                (pstate (print-astring ";" pstate)))
             pstate)
           :statassert (print-statassert structdeclon.statassert pstate)
           :empty (print-astring ";" pstate)))
         (pstate (if inlinep
                     pstate
                   (print-new-line pstate))))
      pstate)
    :measure (struct-declon-count structdeclon))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-struct-declon-list ((structdeclons struct-declon-listp)
                                    (inlinep booleanp)
                                    (pstate pristatep))
    :guard (and (consp structdeclons)
                (struct-declon-list-unambp structdeclons)
                (struct-declon-list-aidentp structdeclons
                                            (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more structure declarations,
            separated by spaces."
    :long
    (xdoc::topstring
     (xdoc::p
      "The @('inlinep') flag says whether the structure declarations
       should be printed as part of the current line
       or in a new indented line for each."))
    (b* (((unless (mbt (consp structdeclons))) (pristate-fix pstate))
         (pstate (print-struct-declon (car structdeclons) inlinep pstate))
         ((when (endp (cdr structdeclons))) pstate)
         (pstate (if inlinep
                     (print-astring " " pstate)
                   pstate)))
      (print-struct-declon-list (cdr structdeclons) inlinep pstate))
    :measure (struct-declon-list-count structdeclons))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-struct-declor ((structdeclor struct-declorp) (pstate pristatep))
    :guard (and (struct-declor-unambp structdeclor)
                (struct-declor-aidentp structdeclor
                                       (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a structure declarator."
    :long
    (xdoc::topstring
     (xdoc::p
      "We ensure that the structure declarator is not empty,
       i.e. that there is a declarator or an expression,
       as required by the grammar."))
    (b* (((struct-declor structdeclor) structdeclor)
         ((unless (or (declor-option-case structdeclor.declor? :some)
                      (const-expr-option-case structdeclor.expr? :some)))
          (raise "Misusage error: empty structure declarator.")
          (pristate-fix pstate))
         (pstate (declor-option-case
                  structdeclor.declor?
                  :some (print-declor structdeclor.declor?.val pstate)
                  :none pstate))
         (pstate (if (and (declor-option-case structdeclor.declor? :some)
                          (const-expr-option-case structdeclor.expr? :some))
                     (print-astring " " pstate)
                   pstate))
         (pstate (const-expr-option-case
                  structdeclor.expr?
                  :some (b* ((pstate (print-astring ": " pstate))
                             (pstate (print-const-expr structdeclor.expr?.val
                                                       pstate)))
                          pstate)
                  :none pstate)))
      pstate)
    :measure (struct-declor-count structdeclor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-struct-declor-list ((structdeclors struct-declor-listp)
                                    (pstate pristatep))
    :guard (and (consp structdeclors)
                (struct-declor-list-unambp structdeclors)
                (struct-declor-list-aidentp structdeclors
                                            (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more structure declarators,
            separated by commas."
    (b* (((unless (mbt (consp structdeclors))) (pristate-fix pstate))
         (pstate (print-struct-declor (car structdeclors) pstate))
         ((when (endp (cdr structdeclors))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-struct-declor-list (cdr structdeclors) pstate))
    :measure (struct-declor-list-count structdeclors))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-enum-spec ((enumspec enum-specp) (pstate pristatep))
    :guard (and (enum-spec-unambp enumspec)
                (enum-spec-aidentp enumspec (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an enueration specifier."
    :long
    (xdoc::topstring
     (xdoc::p
      "We ensure that the enumeration specifier is not empty,
       i.e. that there is a name or a non-empty list of enumerators."))
    (b* (((enum-spec enumspec) enumspec)
         (pstate (if (consp enumspec.attribs)
                     (b* ((pstate (print-attrib-spec-list enumspec.attribs
                                                          pstate))
                          (pstate (print-astring " " pstate)))
                       pstate)
                   pstate))
         ((unless (or (ident-option-case enumspec.name? :some)
                      enumspec.enumers))
          (raise "Misusage error: empty enumeration specifiers.")
          (pristate-fix pstate))
         (pstate (ident-option-case
                  enumspec.name?
                  :some (print-ident enumspec.name?.val pstate)
                  :none pstate))
         (pstate (if (and (ident-option-case enumspec.name? :some)
                          enumspec.enumers)
                     (print-astring " " pstate)
                   pstate))
         ((unless enumspec.enumers) pstate)
         (pstate (print-astring "{" pstate))
         (pstate (print-enumer-list enumspec.enumers pstate))
         (pstate (if enumspec.final-comma
                     (print-astring ", }" pstate)
                   (print-astring "}" pstate))))
      pstate)
    :measure (enum-spec-count enumspec))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-enumer ((enumer enumerp) (pstate pristatep))
    :guard (and (enumer-unambp enumer)
                (enumer-aidentp enumer (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an enumerator."
    (b* (((enumer enumer) enumer)
         (pstate (print-ident enumer.name pstate))
         ((unless (const-expr-option-case enumer.value? :some)) pstate)
         (pstate (print-astring " = " pstate))
         (pstate (print-const-expr (const-expr-option-some->val enumer.value?)
                                   pstate)))
      pstate)
    :measure (enumer-count enumer))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-enumer-list ((enumers enumer-listp) (pstate pristatep))
    :guard (and (consp enumers)
                (enumer-list-unambp enumers)
                (enumer-list-aidentp enumers (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more enumerators, separated by commas."
    (b* (((unless (mbt (consp enumers))) (pristate-fix pstate))
         (pstate (print-enumer (car enumers) pstate))
         ((when (endp (cdr enumers))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-enumer-list (cdr enumers) pstate))
    :measure (enumer-list-count enumers))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-statassert ((statassert statassertp) (pstate pristatep))
    :guard (and (statassert-unambp statassert)
                (statassert-aidentp statassert (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a static assertion declaration."
    (b* (((statassert statassert) statassert)
         (pstate (if statassert.uscore
                     (print-astring "_Static_assert(" pstate)
                   (print-astring "static_assert(" pstate)))
         (pstate (print-const-expr statassert.test pstate))
         (pstate (print-astring ", " pstate))
         ((unless statassert.message)
          (raise "Misusage error: ~
                  empty message in static assertion declaration.")
          pstate)
         (pstate (print-stringlit-list statassert.message pstate))
         (pstate (print-astring ");" pstate)))
      pstate)
    :measure (statassert-count statassert))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-attrib ((attr attribp) (pstate pristatep))
    :guard (attrib-aidentp attr (pristate->dialect pstate))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a GCC attribute."
    :long
    (xdoc::topstring
     (xdoc::p
      "Since our unambiguity predicates currently do not include attributes,
       here we perform a run-time check on the expressions."))
    (attrib-case
     attr
     :name-only (print-attrib-name attr.name pstate)
     :name-params
     (b* ((pstate (print-attrib-name attr.name pstate))
          (pstate (print-astring "(" pstate))
          ((unless (expr-list-unambp attr.params))
           (raise "Internal error: ambiguous expressions in attribute ~x0."
                  (attrib-fix attr))
           pstate)
          (pstate (if attr.params
                      (print-expr-list attr.params pstate)
                    pstate))
          (pstate (print-astring ")" pstate)))
       pstate))
    :measure (attrib-count attr))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-attrib-list ((attrs attrib-listp) (pstate pristatep))
    :guard (and (consp attrs)
                (attrib-list-aidentp attrs (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more GCC attributes, comma-separated."
    (b* (((unless (mbt (consp attrs))) (pristate-fix pstate))
         (pstate (print-attrib (car attrs) pstate))
         ((when (endp (cdr attrs))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-attrib-list (cdr attrs) pstate))
    :measure (attrib-list-count attrs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-attrib-spec ((attrspec attrib-specp) (pstate pristatep))
    :guard (attrib-spec-aidentp attrspec (pristate->dialect pstate))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an attribute specifier."
    (b* (((attrib-spec attrspec) attrspec)
         (pstate (if attrspec.uscores
                     (print-astring "__attribute__ ((" pstate)
                   (print-astring "__attribute ((" pstate)))
         (pstate (if (consp attrspec.attribs)
                     (print-attrib-list attrspec.attribs pstate)
                   pstate))
         (pstate (print-astring "))" pstate)))
      pstate)
    :measure (attrib-spec-count attrspec))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-attrib-spec-list ((attrspecs attrib-spec-listp)
                                  (pstate pristatep))
    :guard (and (consp attrspecs)
                (attrib-spec-list-aidentp attrspecs
                                          (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more attribute specifiers,
          separated by single spaces."
    (b* (((unless (mbt (consp attrspecs))) (pristate-fix pstate))
         (pstate (print-attrib-spec (car attrspecs) pstate))
         ((when (endp (cdr attrspecs))) pstate)
         (pstate (print-astring " " pstate)))
      (print-attrib-spec-list (cdr attrspecs) pstate))
    :measure (attrib-spec-list-count attrspecs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-init-declor ((initdeclor init-declorp) (pstate pristatep))
    :guard (and (init-declor-unambp initdeclor)
                (init-declor-aidentp initdeclor (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an initializer declarator."
    (b* (((init-declor initdeclor) initdeclor)
         (pstate (print-declor initdeclor.declor pstate))
         (pstate (if initdeclor.asm?
                     (b* ((pstate (print-astring " " pstate))
                          (pstate (print-asm-name-spec initdeclor.asm? pstate)))
                       pstate)
                   pstate))
         (pstate (if (consp initdeclor.attribs)
                     (b* ((pstate (print-astring " " pstate))
                          (pstate (print-attrib-spec-list initdeclor.attribs
                                                          pstate)))
                       pstate)
                   pstate))
         ((when (initer-option-case initdeclor.initer? :none)) pstate)
         (pstate (print-astring " = " pstate))
         (pstate (print-initer (initer-option-some->val initdeclor.initer?)
                               pstate)))
      pstate)
    :measure (init-declor-count initdeclor))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-init-declor-list ((initdeclors init-declor-listp)
                                  (pstate pristatep))
    :guard (and (consp initdeclors)
                (init-declor-list-unambp initdeclors)
                (init-declor-list-aidentp initdeclors
                                          (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more initializer declarators,
            separated by commas."
    (b* (((unless (mbt (consp initdeclors))) (pristate-fix pstate))
         (pstate (print-init-declor (car initdeclors) pstate))
         ((when (endp (cdr initdeclors))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-init-declor-list (cdr initdeclors) pstate))
    :measure (init-declor-list-count initdeclors))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-declon ((declon declonp) (inlinep booleanp) (pstate pristatep))
    :guard (and (declon-unambp declon)
                (declon-aidentp declon (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a declaration."
    :long
    (xdoc::topstring
     (xdoc::p
      "The @('inlinep') flag says whether the declaration should be printed
       as part of the current line or as its own indented line.
       This flag is passed to @(tsee print-decl-spec-list),
       so that structure or union specifiers with members
       are printed on multiple lines
       (and thus, the declaration is printed on multiple lines),
       as idiomatic.")
     (xdoc::p
      "We ensure that there is at least one declaration specifier,
       as required by the grammar."))
    (b* ((pstate (if inlinep
                     pstate
                   (print-indent pstate)))
         (pstate
          (declon-case
           declon
           :declon
           (b* ((pstate (if declon.extension
                            (print-astring "__extension__ " pstate)
                          (pristate-fix pstate)))
                ((unless declon.specs)
                 (raise "Misusage error: ~
                         no declaration specifiers in declaration ~x0."
                        declon)
                 pstate)
                (pstate (print-decl-spec-list declon.specs inlinep pstate))
                (pstate
                 (if declon.declors
                     (b* ((pstate (print-astring " " pstate))
                          (pstate (print-init-declor-list declon.declors
                                                          pstate)))
                       pstate)
                   pstate))
                (pstate (print-astring ";" pstate)))
             pstate)
           :statassert
           (print-statassert declon.statassert pstate)))
         (pstate (if inlinep
                     pstate
                   (print-new-line pstate))))
      pstate)
    :measure (declon-count declon))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-declon-list ((declons declon-listp) (pstate pristatep))
    :guard (and (consp declons)
                (declon-list-unambp declons)
                (declon-list-aidentp declons (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more declarations,
            one per line, all with the same indentation."
    (b* (((unless (mbt (consp declons))) (pristate-fix pstate))
         (pstate (print-declon (car declons) nil pstate))
         ((when (endp (cdr declons))) pstate))
      (print-declon-list (cdr declons) pstate))
    :measure (declon-list-count declons))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-label ((label labelp) (pstate pristatep))
    :guard (and (label-unambp label)
                (label-aidentp label (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a label."
    (label-case
     label
     :name (b* ((pstate (print-ident label.name pstate))
                (pstate (if (consp label.attribs)
                            (b* ((pstate (print-astring " " pstate))
                                 (pstate (print-attrib-spec-list label.attribs
                                                                 pstate)))
                              pstate)
                          pstate)))
             pstate)
     :casexpr (b* ((pstate (print-astring "case " pstate))
                   (pstate (print-const-expr label.expr pstate)))
                (const-expr-option-case
                 label.range?
                 :some (b* ((pstate (print-astring " ... " pstate))
                            (pstate (print-const-expr label.range?.val pstate)))
                         pstate)
                 :none pstate))
     :default (print-astring "default" pstate))
    :measure (label-count label))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-asm-output ((output asm-outputp) (pstate pristatep))
    :guard (asm-output-aidentp output (pristate->dialect pstate))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an assembler output operand."
    (b* (((asm-output output) output)
         (pstate (if output.name?
                     (b* ((pstate (print-astring "[" pstate))
                          (pstate (print-ident output.name? pstate))
                          (pstate (print-astring "] " pstate)))
                       pstate)
                   pstate))
         (pstate (if (consp output.constraint)
                     (print-stringlit-list output.constraint pstate)
                   (prog2$
                    (raise "Misusage error: ~
                          no constraint in assembler output operand ~x0."
                           (asm-output-fix output))
                    pstate)))
         (pstate (print-astring " (" pstate))
         ((unless (expr-unambp output.lvalue))
          (raise "Internal error: ~
                ambiguous expression ~x0 in assembler output operand."
                 output.lvalue)
          pstate)
         (pstate (print-expr output.lvalue (expr-priority-expr) pstate))
         (pstate (print-astring ")" pstate)))
      pstate)
    :measure (asm-output-count output))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-asm-output-list ((outputs asm-output-listp) (pstate pristatep))
    :guard (and (consp outputs)
                (asm-output-list-aidentp outputs (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more assembler output operands,
          separated by commas."
    (b* (((unless (mbt (consp outputs))) (pristate-fix pstate))
         (pstate (print-asm-output (car outputs) pstate))
         ((when (endp (cdr outputs))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-asm-output-list (cdr outputs) pstate))
    :measure (asm-output-list-count outputs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-asm-input ((input asm-inputp) (pstate pristatep))
    :guard (asm-input-aidentp input (pristate->dialect pstate))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an assembler input operand."
    (b* (((asm-input input) input)
         (pstate (if input.name?
                     (b* ((pstate (print-astring "[" pstate))
                          (pstate (print-ident input.name? pstate))
                          (pstate (print-astring "] " pstate)))
                       pstate)
                   pstate))
         (pstate (if (consp input.constraint)
                     (print-stringlit-list input.constraint pstate)
                   (prog2$
                    (raise "Misusage error: ~
                          no constraint in assembler input operand ~x0."
                           (asm-input-fix input))
                    pstate)))
         (pstate (print-astring " (" pstate))
         ((unless (expr-unambp input.rvalue))
          (raise "Internal error: ~
                ambiguous expression ~x0 in assembler input operand."
                 input.rvalue)
          pstate)
         (pstate (print-expr input.rvalue (expr-priority-expr) pstate))
         (pstate (print-astring ")" pstate)))
      pstate)
    :measure (asm-input-count input))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-asm-input-list ((inputs asm-input-listp) (pstate pristatep))
    :guard (and (consp inputs)
                (asm-input-list-aidentp inputs (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of one or more assembler input operands,
            separated by commas."
    (b* (((unless (mbt (consp inputs))) (pristate-fix pstate))
         (pstate (print-asm-input (car inputs) pstate))
         ((when (endp (cdr inputs))) pstate)
         (pstate (print-astring ", " pstate)))
      (print-asm-input-list (cdr inputs) pstate))
    :measure (asm-input-list-count inputs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-asm-stmt ((asm asm-stmtp) (pstate pristatep))
    :guard (asm-stmt-aidentp asm (pristate->dialect pstate))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print an assembler statement."
    (b* (((asm-stmt stmt) asm)
         (pstate (print-indent pstate))
         (pstate (keyword-uscores-case
                  stmt.uscores
                  :none (print-astring "asm" pstate)
                  :start (print-astring "__asm" pstate)
                  :both (print-astring "__asm__" pstate)))
         (pstate (if (consp stmt.quals)
                     (b* ((pstate (print-astring " " pstate))
                          (pstate (print-asm-qual-list stmt.quals pstate)))
                       pstate)
                   pstate))
         (pstate (print-astring " (" pstate))
         ((unless (consp stmt.template))
          (raise "Misusage error: no string literals in assembler template.")
          pstate)
         (pstate (print-stringlit-list stmt.template pstate))
         ((unless (case stmt.num-colons
                    (0 (and (endp stmt.outputs)
                            (endp stmt.inputs)
                            (endp stmt.clobbers)
                            (endp stmt.labels)))
                    (1 (and (endp stmt.inputs)
                            (endp stmt.clobbers)
                            (endp stmt.labels)))
                    (2 (and (endp stmt.clobbers)
                            (endp stmt.labels)))
                    (3 (endp stmt.labels))
                    (4 t)
                    (otherwise nil)))
          (raise "Misusage error: ~
                  non-empty outputs, inputs, clobbers, or labels ~
                  with insufficient number of colons ~
                  in assembler statement ~x0."
                 (asm-stmt-fix stmt))
          pstate)
         (pstate
          (if (>= stmt.num-colons 1)
              (b* ((pstate (print-astring " :" pstate))
                   (pstate
                    (if (consp stmt.outputs)
                        (b* ((pstate (print-astring " " pstate))
                             (pstate (print-asm-output-list stmt.outputs
                                                            pstate)))
                          pstate)
                      pstate)))
                pstate)
            pstate))
         (pstate
          (if (>= stmt.num-colons 2)
              (b* ((pstate (print-astring " :" pstate))
                   (pstate
                    (if (consp stmt.inputs)
                        (b* ((pstate (print-astring " " pstate))
                             (pstate (print-asm-input-list stmt.inputs
                                                           pstate)))
                          pstate)
                      pstate)))
                pstate)
            pstate))
         (pstate
          (if (>= stmt.num-colons 3)
              (b* ((pstate (print-astring " :" pstate))
                   (pstate
                    (if (consp stmt.clobbers)
                        (b* ((pstate (print-astring " " pstate))
                             (pstate (print-asm-clobber-list stmt.clobbers
                                                             pstate)))
                          pstate)
                      pstate)))
                pstate)
            pstate))
         (pstate
          (if (>= stmt.num-colons 4)
              (b* ((pstate (print-astring " :" pstate))
                   (pstate
                    (if (consp stmt.labels)
                        (b* ((pstate (print-astring " " pstate))
                             (pstate (print-ident-list stmt.labels pstate)))
                          pstate)
                      pstate)))
                pstate)
            pstate))
         (pstate (print-astring " );" pstate))
         (pstate (print-new-line pstate)))
      pstate)
    :measure (asm-stmt-count asm))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-stmt ((stmt stmtp) (pstate pristatep))
    :guard (and (stmt-unambp stmt)
                (stmt-aidentp stmt (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a statement, in one or more lines, with proper indentation."
    :long
    (xdoc::topstring
     (xdoc::p
      "When printing sub-statements of statements,
       we treat compound sub-statements slighly differently
       from non-compound sub-statements,
       because for compound sub-statements we print
       the open curly brace at the end of the line,
       and additionally the closed curly brace may be followed
       by more code on the same line (e.g. for an @('else')).")
     (xdoc::p
      "If the `then' branch of an @('if')-@('else')
       ends with an @('if') without @('else')
       (see @(tsee stmt-ends-with-if-without-else-p)),
       we print it between curly braces,
       because otherwise the @('else') would be parsed as
       belonging to that inner @('if') [C17:6.8.4.1/3]."))
    (stmt-case
     stmt
     :labeled
     (b* ((pstate (print-indent pstate))
          (pstate (print-label stmt.label pstate))
          (pstate (print-astring ":" pstate)))
       (if (stmt-case stmt.stmt :compound)
           (b* ((pstate (print-astring " " pstate))
                (pstate (print-comp-stmt (stmt-compound->stmt stmt.stmt)
                                         pstate))
                (pstate (print-new-line pstate)))
             pstate)
         (b* ((pstate (print-new-line pstate))
              (pstate (inc-pristate-indent pstate))
              (pstate (print-stmt stmt.stmt pstate))
              (pstate (dec-pristate-indent pstate)))
           pstate)))
     :compound
     (b* ((pstate (print-indent pstate))
          (pstate (print-comp-stmt stmt.stmt pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :expr
     (b* ((pstate (print-indent pstate))
          (pstate (expr-option-case
                   stmt.expr?
                   :some (print-expr (expr-option-some->val stmt.expr?)
                                     (expr-priority-expr)
                                     pstate)
                   :none pstate))
          (pstate (print-astring ";" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :null-attrib
     (b* ((pstate (print-indent pstate))
          (pstate (print-attrib-spec stmt.attrib pstate))
          (pstate (print-astring ";" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :if
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "if (" pstate))
          (pstate (print-expr stmt.test (expr-priority-expr) pstate))
          (pstate (print-astring ")" pstate)))
       (if (stmt-case stmt.then :compound)
           (b* ((pstate (print-astring " " pstate))
                (pstate (print-comp-stmt (stmt-compound->stmt stmt.then)
                                         pstate))
                (pstate (print-new-line pstate)))
             pstate)
         (b* ((pstate (print-new-line pstate))
              (pstate (inc-pristate-indent pstate))
              (pstate (print-stmt stmt.then pstate))
              (pstate (dec-pristate-indent pstate)))
           pstate)))
     :ifelse
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "if (" pstate))
          (pstate (print-expr stmt.test (expr-priority-expr) pstate))
          (pstate (print-astring ")" pstate))
          (pstate
           (cond ((stmt-case stmt.then :compound)
                  (b* ((pstate (print-astring " " pstate))
                       (pstate
                        (print-comp-stmt (stmt-compound->stmt stmt.then)
                                         pstate))
                       (pstate (print-astring " " pstate)))
                    pstate))
                 ((stmt-ends-with-if-without-else-p stmt.then)
                  (b* ((pstate (print-astring " {" pstate))
                       (pstate (print-new-line pstate))
                       (pstate (inc-pristate-indent pstate))
                       (pstate (print-stmt stmt.then pstate))
                       (pstate (dec-pristate-indent pstate))
                       (pstate (print-indent pstate))
                       (pstate (print-astring "} " pstate)))
                    pstate))
                 (t (b* ((pstate (print-new-line pstate))
                         (pstate (inc-pristate-indent pstate))
                         (pstate (print-stmt stmt.then pstate))
                         (pstate (dec-pristate-indent pstate))
                         (pstate (print-indent pstate)))
                      pstate))))
          (pstate (print-astring "else" pstate))
          (pstate (if (stmt-case stmt.else :compound)
                      (b* ((pstate (print-astring " " pstate))
                           (pstate
                            (print-comp-stmt (stmt-compound->stmt stmt.else)
                                             pstate))
                           (pstate (print-new-line pstate)))
                        pstate)
                    (b* ((pstate (print-new-line pstate))
                         (pstate (inc-pristate-indent pstate))
                         (pstate (print-stmt stmt.else pstate))
                         (pstate (dec-pristate-indent pstate)))
                      pstate))))
       pstate)
     :switch
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "switch (" pstate))
          (pstate (print-expr stmt.target (expr-priority-expr) pstate))
          (pstate (print-astring ")" pstate)))
       (if (stmt-case stmt.body :compound)
           (b* ((pstate (print-astring " " pstate))
                (pstate
                 (print-comp-stmt (stmt-compound->stmt stmt.body) pstate))
                (pstate (print-new-line pstate)))
             pstate)
         (b* ((pstate (print-new-line pstate))
              (pstate (inc-pristate-indent pstate))
              (pstate (print-stmt stmt.body pstate))
              (pstate (dec-pristate-indent pstate)))
           pstate)))
     :while
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "while (" pstate))
          (pstate (print-expr stmt.test (expr-priority-expr) pstate))
          (pstate (print-astring ")" pstate)))
       (if (stmt-case stmt.body :compound)
           (b* ((pstate (print-astring " " pstate))
                (pstate
                 (print-comp-stmt (stmt-compound->stmt stmt.body) pstate))
                (pstate (print-new-line pstate)))
             pstate)
         (b* ((pstate (print-new-line pstate))
              (pstate (inc-pristate-indent pstate))
              (pstate (print-stmt stmt.body pstate))
              (pstate (dec-pristate-indent pstate)))
           pstate)))
     :dowhile
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "do" pstate))
          (pstate (if (stmt-case stmt.body :compound)
                      (b* ((pstate (print-astring " " pstate))
                           (pstate (print-comp-stmt
                                    (stmt-compound->stmt stmt.body)
                                    pstate))
                           (pstate (print-astring " " pstate)))
                        pstate)
                    (b* ((pstate (print-new-line pstate))
                         (pstate (inc-pristate-indent pstate))
                         (pstate (print-stmt stmt.body pstate))
                         (pstate (dec-pristate-indent pstate))
                         (pstate (print-indent pstate)))
                      pstate)))
          (pstate (print-astring "while (" pstate))
          (pstate (print-expr stmt.test (expr-priority-expr) pstate))
          (pstate (print-astring ");" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :for-expr
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "for (" pstate))
          (pstate (expr-option-case
                   stmt.init
                   :some (print-expr stmt.init.val (expr-priority-expr) pstate)
                   :none (print-astring " " pstate)))
          (pstate (print-astring "; " pstate))
          (pstate (expr-option-case
                   stmt.test
                   :some (print-expr stmt.test.val (expr-priority-expr) pstate)
                   :none pstate))
          (pstate (print-astring "; " pstate))
          (pstate (expr-option-case
                   stmt.next
                   :some (print-expr stmt.next.val (expr-priority-expr) pstate)
                   :none pstate))
          (pstate (print-astring ")" pstate)))
       (if (stmt-case stmt.body :compound)
           (b* ((pstate (print-astring " " pstate))
                (pstate (print-comp-stmt (stmt-compound->stmt stmt.body)
                                         pstate))
                (pstate (print-new-line pstate)))
             pstate)
         (b* ((pstate (print-new-line pstate))
              (pstate (inc-pristate-indent pstate))
              (pstate (print-stmt stmt.body pstate))
              (pstate (dec-pristate-indent pstate)))
           pstate)))
     :for-declon
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "for (" pstate))
          (pstate (print-declon stmt.init t pstate))
          (pstate (print-astring " " pstate))
          (pstate (expr-option-case
                   stmt.test
                   :some (print-expr stmt.test.val (expr-priority-expr) pstate)
                   :none pstate))
          (pstate (print-astring "; " pstate))
          (pstate (expr-option-case
                   stmt.next
                   :some (print-expr stmt.next.val (expr-priority-expr) pstate)
                   :none pstate))
          (pstate (print-astring ")" pstate)))
       (if (stmt-case stmt.body :compound)
           (b* ((pstate (print-astring " " pstate))
                (pstate (print-comp-stmt (stmt-compound->stmt stmt.body)
                                         pstate))
                (pstate (print-new-line pstate)))
             pstate)
         (b* ((pstate (print-new-line pstate))
              (pstate (inc-pristate-indent pstate))
              (pstate (print-stmt stmt.body pstate))
              (pstate (dec-pristate-indent pstate)))
           pstate)))
     :for-ambig (prog2$ (impossible) (pristate-fix pstate))
     :goto
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "goto " pstate))
          (pstate (print-ident stmt.label pstate))
          (pstate (print-astring ";" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :gotoe
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "goto " pstate))
          (pstate (print-expr stmt.label (expr-priority-expr) pstate))
          (pstate (print-astring ";" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :continue
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "continue;" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :break
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "break;" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :return
     (b* ((pstate (print-indent pstate))
          (pstate (print-astring "return" pstate))
          (pstate
           (expr-option-case
            stmt.expr?
            :some (b* ((pstate (print-astring " " pstate))
                       (pstate (print-expr (expr-option-some->val stmt.expr?)
                                           (expr-priority-expr)
                                           pstate)))
                    pstate)
            :none pstate))
          (pstate (print-astring ";" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :return-attrib
     (b* ((pstate (print-indent pstate))
          (pstate (print-attrib-spec stmt.attrib pstate))
          (pstate (print-astring " return " pstate))
          (pstate (print-expr stmt.expr (expr-priority-expr) pstate))
          (pstate (print-astring ";" pstate))
          (pstate (print-new-line pstate)))
       pstate)
     :asm
     (print-asm-stmt stmt.stmt pstate))
    :measure (stmt-count stmt))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-comp-stmt ((cstmt comp-stmtp) (pstate pristatep))
    :guard (and (comp-stmt-unambp cstmt)
                (comp-stmt-aidentp cstmt (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a compound statement."
    :long
    (xdoc::topstring
     (xdoc::p
      "This prints the open curly brace in the current position on the line,
       i.e. without printing any new line or indentation.
       Then it prints the label declarations and block items after a new line
       and after incrementing the indentation level,
       and finally it restores the indentation level
       and prints the closed curly brace,
       without any new line after that.")
     (xdoc::p
      "In other words, this prints the compound statement ``inline'',
       but the label declarations and block items between the curly braces
       are printed on multiple lines, with appropriate indentation.
       This facilitates the compositional printing
       of compound sub-statements of statements;
       see how it is used in @(tsee print-stmt)."))
    (b* (((comp-stmt cstmt) cstmt)
         (pstate (print-astring "{" pstate))
         (pstate (print-new-line pstate))
         (pstate (inc-pristate-indent pstate))
         (pstate (print-label-declaration-list cstmt.labels pstate))
         (pstate (print-block-item-list cstmt.items pstate))
         (pstate (dec-pristate-indent pstate))
         (pstate (print-indent pstate))
         (pstate (print-astring "}" pstate)))
      pstate)
    :measure (comp-stmt-count cstmt))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-block-item ((item block-itemp) (pstate pristatep))
    :guard (and (block-item-unambp item)
                (block-item-aidentp item (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a block item."
    (block-item-case
     item
     :declon (print-declon item.declon nil pstate)
     :stmt (print-stmt item.stmt pstate)
     :ambig (prog2$ (impossible) (pristate-fix pstate)))
    :measure (block-item-count item))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-block-item-list ((items block-item-listp) (pstate pristatep))
    :guard (and (block-item-list-unambp items)
                (block-item-list-aidentp items (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-exprs/decls/stmts)
    :short "Print a list of zero or more block items."
    (b* (((when (endp items)) (pristate-fix pstate))
         (pstate (print-block-item (car items) pstate)))
      (print-block-item-list (cdr items) pstate))
    :measure (block-item-list-count items))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  :ruler-extenders :all

  :hints (("Goal" :in-theory (enable o< o-finp)))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  :verify-guards nil ; done below

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  ///

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (fty::deffixequiv-mutual print-exprs/decls/stmts)

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (defret-mut-same-dialect pristate->dialect-of-print-exprs/decls/stmts
    (print-expr
     print-expr-list
     print-const-expr
     print-genassoc
     print-genassoc-list
     print-member-designor
     print-type-spec
     print-spec/qual
     print-spec/qual-list
     print-align-spec
     print-decl-spec
     print-decl-spec-list
     print-typequal/attribspec
     print-typequal/attribspec-list
     print-typequal/attribspec-list-list
     print-initer
     print-desiniter
     print-desiniter-list
     print-designor
     print-designor-list
     print-declor
     print-dirdeclor
     print-absdeclor
     print-dirabsdeclor
     print-param-declon
     print-param-declon-list
     print-param-declor
     print-tyname
     print-struni-spec
     print-struct-declon
     print-struct-declon-list
     print-struct-declor
     print-struct-declor-list
     print-enum-spec
     print-enumer
     print-enumer-list
     print-statassert
     print-attrib
     print-attrib-list
     print-attrib-spec
     print-attrib-spec-list
     print-init-declor
     print-init-declor-list
     print-declon
     print-declon-list
     print-label
     print-asm-output
     print-asm-output-list
     print-asm-input
     print-asm-input-list
     print-asm-stmt
     print-stmt
     print-comp-stmt
     print-block-item
     print-block-item-list)
    :hints (("Goal" :expand ((print-declon declon t pstate)
                             (print-struct-declon structdeclon t pstate)))))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (verify-guards print-expr
    :hints (("Goal" :in-theory (disable (:e tau-system)))))) ; for speed

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-fundef ((fundef fundefp) (pstate pristatep))
  :guard (and (fundef-unambp fundef)
              (fundef-aidentp fundef (pristate->dialect pstate)))
  :returns (new-pstate pristatep)
  :short "Print a function definition."
  :long
  (xdoc::topstring
   (xdoc::p
    "We ensure that there is at least one declaration specifier.")
   (xdoc::p
    "We ensure that the body is a compound statement.")
   (xdoc::p
    "Function definitions are always at the top level,
     so there is never any indentation to print.")
   (xdoc::p
    "If there is no declaration list,
     we print the open curly brace
     just after the declarator, separated by a space.
     Otherwise, we print a new line after the declarator,
     then the declarations at the left margin one per line,
     and finally the body with the curly brace starting at the left margin."))
  (b* (((fundef fundef) fundef)
       (pstate (if fundef.extension
                   (print-astring "__extension__ " pstate)
                 (pristate-fix pstate)))
       ((unless fundef.specs)
        (raise "Misusage error: no declaration specifiers.")
        pstate)
       (pstate (print-decl-spec-list fundef.specs t pstate))
       (pstate (print-astring " " pstate))
       (pstate (print-declor fundef.declor pstate))
       (pstate (if fundef.asm?
                   (b* ((pstate (print-astring " " pstate))
                        (pstate (print-asm-name-spec fundef.asm? pstate)))
                     pstate)
                 pstate))
       (pstate (if (consp fundef.attribs)
                   (b* ((pstate (print-astring " " pstate))
                        (pstate (print-attrib-spec-list fundef.attribs pstate)))
                     pstate)
                 pstate))
       (pstate (if fundef.declons
                   (b* ((pstate (print-new-line pstate))
                        (pstate (print-declon-list fundef.declons pstate)))
                     pstate)
                 (print-astring " " pstate)))
       (pstate (print-comp-stmt fundef.body pstate))
       (pstate (print-new-line pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-fundef))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-ext-declon ((extdecl ext-declonp) (pstate pristatep))
  :guard (and (ext-declon-unambp extdecl)
              (ext-declon-aidentp extdecl (pristate->dialect pstate)))
  :returns (new-pstate pristatep)
  :short "Print an external declaration."
  (ext-declon-case
   extdecl
   :fundef (print-fundef extdecl.fundef pstate)
   :declon (print-declon extdecl.declon nil pstate)
   :empty (b* ((pstate (print-astring ";" pstate))
               (pstate (print-new-line pstate)))
            pstate)
   :asm (print-asm-stmt extdecl.stmt pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-ext-declon))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-include-directive ((hname header-namep) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a @('#include') directive."
  :long
  (xdoc::topstring
   (xdoc::p
    "Currently we do not have ASTs for @('#include') directives,
     but we use header names to represent such directives:
     see @(tsee trans-item).
     So this function takes as input a header name.
     We print it as a @('include') directive, in its own line.
     Since this is only used at the top level,
     no indentation is needed."))
  (b* ((pstate (print-astring "#include " pstate))
       (pstate (print-header-name hname pstate))
       (pstate (print-new-line pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-include-directive))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-define-directive ((name identp) (pstate pristatep))
  :guard (ident-aidentp name (pristate->dialect pstate))
  :returns (new-pstate pristatep)
  :short "Print a @('#define') directive."
  :long
  (xdoc::topstring
   (xdoc::p
    "Currently we do not have ASTs for @('#define') directives,
     but we use identifiers to represent such directives:
     see @(tsee trans-item).
     So this function takes as input an identifier.
     We print it as a @('#define') directive, in its own line;
     as explained in @(tsee trans-item), the body is the same as the name.
     Since this is only used at the top level,
     no indentation is needed."))
  (b* ((pstate (print-astring "#define " pstate))
       (pstate (print-ident name pstate))
       (pstate (print-astring " " pstate))
       (pstate (print-ident name pstate))
       (pstate (print-new-line pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-define-directive))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-undef-directive ((name identp) (pstate pristatep))
  :guard (ident-aidentp name (pristate->dialect pstate))
  :returns (new-pstate pristatep)
  :short "Print a @('#undef') directive."
  :long
  (xdoc::topstring
   (xdoc::p
    "Currently we do not have ASTs for @('#undef') directives,
     but we use identifiers to represent such directives:
     see @(tsee trans-item).
     So this function takes as input an identifier.
     We print it as a @('#undef') directive, in its own line.
     Since this is only used at the top level,
     no indentation is needed."))
  (b* ((pstate (print-astring "#undef " pstate))
       (pstate (print-ident name pstate))
       (pstate (print-new-line pstate)))
    pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-undef-directive))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-line-comment ((content unichar-listp) (pstate pristatep))
  :returns (new-pstate pristatep)
  :short "Print a line comment."
  (b* ((content (unichar-list-fix content)))
    (if (grammar-character-listp content)
        (b* ((pstate (print-astring "// " pstate))
             (pstate (print-chars content pstate))
             (pstate (print-new-line pstate)))
          pstate)
      (prog2$
       (raise "Internal error: non-grammatical line comment ~x0." content)
       (pristate-fix pstate))))
  :guard-hints (("Goal" :in-theory (enable nat-listp-when-unichar-listp)))
  :hooks (:fix)

  ///

  (defret-same-dialect print-line-comment))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hash-if/elif-expr ((expr hash-if/elif-exprp) (pstate pristatep))
  :guard (and (hash-if/elif-expr-unambp expr)
              (hash-if/elif-expr-aidentp expr (pristate->dialect pstate)))
  :returns (new-pstate pristatep)
  :short "Print an expression in @('#if') and @('#elif') conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "For now, we do not need to handle priorities as in @(tsee print-expr),
     because these expressions come from preprocessing, include parentheses,
     and are never manipulated/transformed.
     But we should handle priorities here for robustness,
     because we may well transform these expressions in the future.")
   (xdoc::p
    "As in @(tsee print-expr),
     we add a space between two consecutive unary @('+') operators,
     and between two consecutive unary @('-') operators,
     which would be otherwise lexed as @('++') and @('--').
     No other combination of unary operators needs a space,
     because there is a limited set of unary operators here,
     all formed by a single character."))
  (hash-if/elif-expr-case
   expr
   :number (print-iconst expr.number pstate)
   :char (print-cconst expr.char pstate)
   :paren (b* ((pstate (print-astring "(" pstate))
               (pstate (print-hash-if/elif-expr expr.inner pstate))
               (pstate (print-astring ")" pstate)))
            pstate)
   :plus (b* ((pstate (print-astring "+" pstate))
              (pstate (if (hash-if/elif-expr-case expr.arg :plus)
                          (print-astring " " pstate)
                        pstate))
              (pstate (print-hash-if/elif-expr expr.arg pstate)))
           pstate)
   :minus (b* ((pstate (print-astring "-" pstate))
               (pstate (if (hash-if/elif-expr-case expr.arg :minus)
                           (print-astring " " pstate)
                         pstate))
               (pstate (print-hash-if/elif-expr expr.arg pstate)))
            pstate)
   :bitnot (b* ((pstate (print-astring "~" pstate))
                (pstate (print-hash-if/elif-expr expr.arg pstate)))
             pstate)
   :lognot (b* ((pstate (print-astring "!" pstate))
                (pstate (print-hash-if/elif-expr expr.arg pstate)))
             pstate)
   :mul (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
             (pstate (print-astring " * " pstate))
             (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
          pstate)
   :div (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
             (pstate (print-astring " / " pstate))
             (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
          pstate)
   :rem (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
             (pstate (print-astring " % " pstate))
             (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
          pstate)
   :add (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
             (pstate (print-astring " + " pstate))
             (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
          pstate)
   :sub (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
             (pstate (print-astring " - " pstate))
             (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
          pstate)
   :shl (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
             (pstate (print-astring " << " pstate))
             (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
          pstate)
   :shr (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
             (pstate (print-astring " >> " pstate))
             (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
          pstate)
   :lt (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
            (pstate (print-astring " < " pstate))
            (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
         pstate)
   :gt (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
            (pstate (print-astring " > " pstate))
            (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
         pstate)
   :le (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
            (pstate (print-astring " <= " pstate))
            (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
         pstate)
   :ge (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
            (pstate (print-astring " >= " pstate))
            (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
         pstate)
   :eq (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
            (pstate (print-astring " == " pstate))
            (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
         pstate)
   :ne (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
            (pstate (print-astring " != " pstate))
            (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
         pstate)
   :bitand (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
                (pstate (print-astring " & " pstate))
                (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
             pstate)
   :bitxor (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
                (pstate (print-astring " ^ " pstate))
                (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
             pstate)
   :bitior (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
                (pstate (print-astring " | " pstate))
                (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
             pstate)
   :logand (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
                (pstate (print-astring " && " pstate))
                (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
             pstate)
   :logor (b* ((pstate (print-hash-if/elif-expr expr.arg1 pstate))
               (pstate (print-astring " || " pstate))
               (pstate (print-hash-if/elif-expr expr.arg2 pstate)))
            pstate)
   :cond (b* ((pstate (print-hash-if/elif-expr expr.test pstate))
              (pstate (print-astring " ? " pstate))
              (pstate (print-hash-if/elif-expr expr.then pstate))
              (pstate (print-astring " : " pstate))
              (pstate (print-hash-if/elif-expr expr.else pstate)))
           pstate)
   :defined (b* ((pstate (print-astring "defined(" pstate))
                 (pstate (print-ident expr.name pstate))
                 (pstate (print-astring ")" pstate)))
              pstate))
  :measure (hash-if/elif-expr-count expr)
  :verify-guards nil ; done below
  :hooks (:fix)

  ///

  (defret-rec-same-dialect print-hash-if/elif-expr)

  (verify-guards print-hash-if/elif-expr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-hash-if/ifdef/ifndef ((if/ifdef/ifndef hash-if/ifdef/ifndef-p)
                                    (pstate pristatep))
  :guard (and (hash-if/ifdef/ifndef-unambp if/ifdef/ifndef)
              (hash-if/ifdef/ifndef-aidentp if/ifdef/ifndef
                                            (pristate->dialect pstate)))
  :returns (new-pstate pristatep)
  :short "Print a @('#if') or @('#ifdef') or @('#ifndef')."
  :long
  (xdoc::topstring
   (xdoc::p
    "We always print a blank line after the directive line,
     because a conditional preprocessing construct
     always has other parts to be printed after this,
     and the blank line provides separation."))
  (hash-if/ifdef/ifndef-case
   if/ifdef/ifndef
   :if (b* ((pstate (print-astring "#if " pstate))
            (pstate (print-hash-if/elif-expr if/ifdef/ifndef.expr pstate))
            (pstate (print-new-line pstate))
            (pstate (print-new-line pstate))) ; blank line
         pstate)
   :ifdef (b* ((pstate (print-astring "#ifdef " pstate))
               (pstate (print-ident if/ifdef/ifndef.name pstate))
               (pstate (print-new-line pstate))
               (pstate (print-new-line pstate))) ; blank line
            pstate)
   :ifndef (b* ((pstate (print-astring "#ifndef " pstate))
                (pstate (print-ident if/ifdef/ifndef.name pstate))
                (pstate (print-new-line pstate))
                (pstate (print-new-line pstate))) ; blank line
             pstate))
  :hooks (:fix)

  ///

  (defret-same-dialect print-hash-if/ifdef/ifndef))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines print-trans-items
  :short "Print translation items and related entities."

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-trans-item ((item trans-itemp) (pstate pristatep))
    :guard (and (trans-item-unambp item)
                (trans-item-aidentp item (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-trans-items)
    :short "Print a translation item."
    :long
    (xdoc::topstring
     (xdoc::p
      "For a conditional preprocessing construct,
       first we print the opening directive, followed by a blank line,
       via a separate function.
       Then, if there are translation items under this first condition,
       we print them, followed by another blank line.
       Then we use separate functions
       to print any @('#elif')s and any @('#else').
       We conclude with a @('#endif') line."))
    (trans-item-case
     item
     :declon (print-ext-declon item.declon pstate)
     :include (print-include-directive item.header pstate)
     :define (print-define-directive item.macro pstate)
     :undef (print-undef-directive item.macro pstate)
     :cond (b* ((pstate (print-hash-if/ifdef/ifndef item.if/ifdef/ifndef
                                                    pstate))
                (pstate (if item.items
                            (b* ((pstate (print-trans-item-list item.items
                                                                pstate))
                                 (pstate (print-new-line pstate))) ; blank line
                              pstate)
                          pstate))
                (pstate (print-hash-elif-list item.elifs pstate))
                (pstate (print-hash-else-option item.else pstate))
                (pstate (print-astring "#endif" pstate))
                (pstate (print-new-line pstate)))
             pstate)
     :line-comment (print-line-comment item.content pstate))
    :measure (trans-item-count item))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-trans-item-list ((items trans-item-listp) (pstate pristatep))
    :guard (and (trans-item-list-unambp items)
                (trans-item-list-aidentp items (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-trans-items)
    :short "Print a list of translation items."
    :long
    (xdoc::topstring
     (xdoc::p
      "We separate them with blank lines."))
    (b* (((when (endp items)) (pristate-fix pstate))
         (pstate (print-trans-item (car items) pstate))
         ((when (endp (cdr items))) pstate)
         (pstate (print-new-line pstate)))
      (print-trans-item-list (cdr items) pstate))
    :measure (trans-item-list-count items))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-hash-elif ((elif hash-elifp) (pstate pristatep))
    :guard (and (hash-elif-unambp elif)
                (hash-elif-aidentp elif (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-trans-items)
    :short "Print a @('#elif')."
    :long
    (xdoc::topstring
     (xdoc::p
      "When we get here, we have always printed a blank line just before.
       We print the @('#elif') line, followed by a blank line.
       If there are items under this condition,
       we print them, followed by another blank line.
       Note that we always end with a blank line,
       because this is never the end of the conditional,
       as there is at least a @('#endif'),
       if not another @('#elif') or a @('#else')."))
    (b* (((hash-elif elif) elif)
         (pstate (print-astring "#elif " pstate))
         (pstate (print-hash-if/elif-expr elif.expr pstate))
         (pstate (print-new-line pstate))
         (pstate (print-new-line pstate)) ; blank line
         (pstate (if elif.items
                     (b* ((pstate (print-trans-item-list elif.items pstate))
                          (pstate (print-new-line pstate))) ; blank line
                       pstate)
                   pstate)))
      pstate)
    :measure (hash-elif-count elif))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-hash-elif-list ((elifs hash-elif-listp) (pstate pristatep))
    :guard (and (hash-elif-list-unambp elifs)
                (hash-elif-list-aidentp elifs (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-trans-items)
    :short "Print a list of @('#elif')s."
    :long
    (xdoc::topstring
     (xdoc::p
      "Since each always ends with a blank line (see @(tsee print-hash-elif)),
       we do not need to print separating blank lines between them."))
    (b* (((when (endp elifs)) (pristate-fix pstate))
         (pstate (print-hash-elif (car elifs) pstate)))
      (print-hash-elif-list (cdr elifs) pstate))
    :measure (hash-elif-list-count elifs))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-hash-else ((else hash-elsep) (pstate pristatep))
    :guard (and (hash-else-unambp else)
                (hash-else-aidentp else (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-trans-items)
    :short "Print a @('#else')."
    :long
    (xdoc::topstring
     (xdoc::p
      "When we get here, we have always printed a blank line just before.
       We print the @('#else') line, followed by a blank line.
       If there are items under this condition,
       we print them, followed by another blank line.
       Note that we always end with a blank line,
       because this is never the end of the conditional,
       as there is a @('#endif')."))
    (b* (((hash-else else) else)
         (pstate (print-astring "#else" pstate))
         (pstate (print-new-line pstate))
         (pstate (print-new-line pstate)) ; blank line
         (pstate (if else.items
                     (b* ((pstate (print-trans-item-list else.items pstate))
                          (pstate (print-new-line pstate))) ; blank line
                       pstate)
                   pstate)))
      pstate)
    :measure (hash-else-count else))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (define print-hash-else-option ((else? hash-else-optionp) (pstate pristatep))
    :guard (and (hash-else-option-unambp else?)
                (hash-else-option-aidentp else? (pristate->dialect pstate)))
    :returns (new-pstate pristatep)
    :parents (printer print-trans-items)
    :short "Print an optional @('#else')."
    (hash-else-option-case
     else?
     :some (print-hash-else else?.val pstate)
     :none (pristate-fix pstate))
    :measure (hash-else-option-count else?))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  :verify-guards nil ; done below

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  ///

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (fty::deffixequiv-mutual print-trans-items)

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (defret-mut-same-dialect pristate->dialect-of-print-trans-items
    (print-trans-item
     print-trans-item-list
     print-hash-elif
     print-hash-elif-list
     print-hash-else
     print-hash-else-option))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (verify-guards print-trans-item))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-trans-unit ((tunit trans-unitp) (pstate pristatep))
  :guard (and (trans-unit-unambp tunit)
              (trans-unit-aidentp tunit (pristate->dialect pstate)))
  :returns (new-pstate pristatep)
  :short "Print a translation unit."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there is a line comment, we print it in one line,
     followed by a blank line if there are
     @('#include') directives or external declarations.
     If there are @('#include') directives,
     they are printed in contiguous lines,
     followed by a blank line if there are external declarations."))
  (print-trans-item-list (trans-unit->items tunit) pstate)
  :hooks (:fix)

  ///

  (defret-same-dialect print-trans-unit))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-file ((tunit trans-unitp) (options prioptp) (dialect c::dialectp))
  :guard (and (trans-unit-unambp tunit)
              (trans-unit-aidentp tunit dialect))
  :returns (data byte-listp)
  :short "Print (the data bytes of) a file."
  :long
  (xdoc::topstring
   (xdoc::p
    "The input is a translation unit in the abstract syntax.
     We initialize the printing state,
     with the printing options passed as input.
     We print the translation unit,
     we extract the data bytes from the final printing state,
     and we reverse them (see @(tsee pristate))."))
  (b* ((pstate (init-pristate options dialect))
       (pstate (print-trans-unit tunit pstate))
       (bytes-rev (pristate->bytes-rev pstate)))
    (rev bytes-rev))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-filepath-trans-unit-map ((tunitmap filepath-trans-unit-mapp)
                                       (options prioptp)
                                       (dialect c::dialectp))
  :guard (and (filepath-trans-unit-map-unambp tunitmap)
              (filepath-trans-unit-map-aidentp tunitmap dialect))
  :returns (filemap filepath-filedata-mapp)
  :short "Print the files in a file set."
  :long
  (xdoc::topstring
   (xdoc::p
    "The input is a map from file paths to translation units,
     i.e. the core content of a translation ensemble.
     We also pass the printer options as additional input.
     We go through each translation unit in the map and print it,
     obtaining a file for each.
     We return a map from file paths to files
     that corresponds to the map from file paths to translation units.
     The two maps have the same keys."))
  (b* (((when (omap::emptyp tunitmap)) nil)
       ((mv filepath tunit) (omap::head tunitmap))
       (data (print-file tunit options dialect))
       (filemap (print-filepath-trans-unit-map (omap::tail tunitmap)
                                               options
                                               dialect)))
    (omap::update (filepath-fix filepath) (filedata data) filemap))
  :verify-guards :after-returns

  ///

  (defret keys-of-print-filepath-trans-unit-map
    (equal (omap::keys filemap)
           (omap::keys tunitmap))
    :hyp (filepath-trans-unit-mapp tunitmap)
    :hints (("Goal" :induct t)))

  (fty::deffixequiv print-filepath-trans-unit-map
    :args ((options prioptp) (dialect c::dialectp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define print-fileset ((tunits trans-ensemblep)
                       (options prioptp)
                       (dialect c::dialectp))
  :guard (and (trans-ensemble-unambp tunits)
              (trans-ensemble-aidentp tunits dialect))
  :returns (fileset filesetp)
  :short "Print a file set."
  :long
  (xdoc::topstring
   (xdoc::p
    "The input is a translation ensemble in the abstract syntax.
     We also pass the printer options as additional input.
     We unwrap the translation ensemble obtainining a map,
     we print the translation units of the map to files into a file map,
     and we wrap the file map into a file set."))
  (fileset
   (print-filepath-trans-unit-map (trans-ensemble->units tunits)
                                  options
                                  dialect))
  :hooks (:fix)

  ///

  (defret keys-of-print-fileset
    (equal (omap::keys (fileset->files fileset))
           (omap::keys (trans-ensemble->units tunits)))))
