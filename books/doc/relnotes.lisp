; ACL2 Community Books Release Notes
; Copyright (C) 2013-2023 Centaur Technology
;
; Contact:
;   Centaur Technology Formal Verification Group
;   7600-C N. Capital of Texas Highway, Suite 300, Austin, TX 78731, USA.
;   http://www.centtech.com/
;
; License: (An MIT/X11-style license)
;
;   Permission is hereby granted, free of charge, to any person obtaining a
;   copy of this software and associated documentation files (the "Software"),
;   to deal in the Software without restriction, including without limitation
;   the rights to use, copy, modify, merge, publish, distribute, sublicense,
;   and/or sell copies of the Software, and to permit persons to whom the
;   Software is furnished to do so, subject to the following conditions:
;
;   The above copyright notice and this permission notice shall be included in
;   all copies or substantial portions of the Software.
;
;   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
;   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
;   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
;   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
;   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
;   FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
;   DEALINGS IN THE SOFTWARE.
;
; Original author: Jared Davis <jared@centtech.com>
; Contributing author: Alessandro Coglio (www.alessandrocoglio.info)

(in-package "ACL2")

; Matt K. mod: Moved to cert.acl2 to support running defxdoc forms below
; without LDing this file.
; (include-book "xdoc/constructors" :dir :system)

;; These books aren't really necessary, but are harmless enough and are useful
;; when debugging the release note markup.
(include-book "centaur/nrev/portcullis" :dir :system)
(include-book "centaur/vl/portcullis" :dir :system)
(include-book "centaur/ipasir/portcullis" :dir :system)
(include-book "centaur/sv/portcullis" :dir :system)
(include-book "centaur/gl/portcullis" :dir :system)
(include-book "centaur/bed/portcullis" :dir :system)
(include-book "centaur/bitops/portcullis" :dir :system)
(include-book "build/portcullis" :dir :system)
(include-book "rtl/rel11/portcullis" :dir :system)
(include-book "kestrel/apt/portcullis" :dir :system)
(include-book "kestrel/soft/portcullis" :dir :system)
(include-book "projects/abnf/portcullis" :dir :system)
(include-book "kestrel/java/portcullis" :dir :system)
(include-book "kestrel/ethereum/portcullis" :dir :system)
(include-book "kestrel/bitcoin/portcullis" :dir :system)
(include-book "std/omaps/portcullis" :dir :system)
(include-book "kestrel/jsonrpc/portcullis" :dir :system)
(include-book "kestrel/yul/portcullis" :dir :system)

; Book release notes are sometimes disorganized.
; They are often cleaned up before a release.

; Starting with Version 7.3, we no longer maintain release notes
; note-x-x-books.  Instead, we hope that the ACL2 Community will track
; changes to the books by maintaining note-x-x-books as they go.

(defxdoc release-notes-books

; This is a parent for the note-x-x-books topics, so they're all visible in one
; place.

  :parents (release-notes)
  :short "Pointers to what has changed in the community books"
  :long "<p>This section of the online @(see documentation) contains notes on
 the changes in the community books between successive released versions of
 ACL2.</p>

 <p>Each topic @('note-x-y-books') is a note describing what in the community
 books distributed with ACL2 version X.Y was new in comparison to the community
 books distributed with the preceding version of ACL2.</p>

 <p>The current version of ACL2 is the value of the constant @('(@
 acl2-version)').</p>")

(defxdoc note-8-8-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in (xdoc::h3 ...)
; (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  (xdoc::h4 "Your Library Title")
;  (xdoc::p "Details go here.")

; Please put the h4's in alphabetical order, each preceded by 40 semicolons.
; You can also use (xdoc::h5 ...) under each h4, e.g. for sub-libraries:
; There is no need to order the h5's alphabetically,
; but please precede each h5 by 20 semicolons.
; If you are stuck, see the entries about other libraries.

  :parents (note-8-8 release-notes-books)

  :short "Release notes for the ACL2 Community Books for ACL2 8.8"

  :long

  (xdoc::topstring

   (xdoc::p
    "The following is a brief summary of
     changes made to the @(see community-books)
     between the releases of ACL2 8.7 and 8.8.")

   (xdoc::p
    "See also @(see note-8-8) for the changes made to ACL2 itself.
     For additional details,
     you may also see the raw "
    (xdoc::ahref "https://github.com/acl2/acl2/commits/master" "commit log")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "New Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "futhark::futhark" "Futhark Library"))

   (xdoc::p
    "A new library for Futhark, currently providing a front end
     (see @(see futhark::futhark-ir))
     &mdash; ABNF grammar, executable parser, syntax abstraction,
     and pretty-printer &mdash;
     for the subset of the textual Futhark SOACS intermediate representation
     that is emitted by the Remora compiler.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "jsonrpc::jsonrpc" "JSON-RPC Library"))

   (xdoc::p
    "A library that implements a JSON-RPC 2.0 interface for ACL2.
     Requests are dispatched to ACL2 functions of the same name,
     via files or a TCP socket.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "omp::omp"
                             "OMP (Orthogonal Matching Pursuit) Library"))

   (xdoc::p
    "An ACL2(r) library formalizing the setting of
     Orthogonal Matching Pursuit (OMP),
     a greedy algorithm for sparse approximation,
     following Tropp's ``Greed is Good'' paper:
     dictionaries of unit-norm atoms in a real Hilbert space,
     completeness, redundancy, and frames,
     and the tolerance-constrained and budget-constrained
     sparse approximation problems with their optimality predicates.
     Although the books require ACL2(r),
     their documentation is included in the manual
     via a generated book of documentation topics.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Remora")

   (xdoc::p
    "A formalization of, and tools for, Remora,
     a rank-polymorphic higher-order programming language.")

   (xdoc::p
    "The library includes a concrete syntax front end and back end
     (see @(see remora::parsing-and-printing)):
     an ABNF grammar, kept in sync with the Haskell implementation of Remora;
     an executable parser that produces concrete syntax trees;
     post-parsing checks of extra-grammatical constraints;
     syntax abstraction from concrete syntax trees to abstract syntax trees;
     and a pretty-printer built on a small Wadler/Lindig-style
     combinator engine.
     Well-formedness predicates on abstract syntax trees
     characterize the trees that syntax abstraction can produce.
     Tools are provided for bulk parsing of directories of Remora source files
     and for parse/print/reparse round-trip testing.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "rust::rust" "Rust Library"))

   (xdoc::p
    "A new library for the Rust programming language,
     aiming at a deep embedding of Rust in ACL2.
     Following the organization of the C library, it has two tracks.
     The tool-oriented syntax track (see @(see rust$::syntax-for-tools))
     currently provides an ABNF lexical grammar,
     an executable lexer with grammar soundness theorems,
     a tokenizer, and token trees.
     The language formalization track provides
     a formalization of MIR, the Rust compiler's
     mid-level intermediate representation (see @(see rust::mir)),
     a defensive small-step interpreter for it
     (see @(see rust::mir-interpreter)),
     and an importer (see @(see rust::mir-import))
     that reads MIR extracted from the Rust compiler by Charon
     and serialized as JSON.
     As an end-to-end test, an AES-128 implementation from the RustCrypto
     project is imported and run on the interpreter,
     and checked against the FIPS-197 known-answer vectors
     and against the ACL2 AES specification in the cryptography library.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Changes to Existing Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "abnf::abnf" "ABNF Library"))

   (xdoc::p
    "The @(see abnf::defdefparse) macros that generate parsing functions
     for repetitions now support all ABNF repetition ranges
     (@('*'), @('n*'), @('n'), and @('n*m'))
     via @(':min') and @(':max') keyword arguments,
     and new @('1*') shorthand macros were added;
     previously only @('*') (zero or more) was supported.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "ACL2 Arrays")

   (xdoc::p "Rules were improved and functions renamed (e.g.,
   @('make-empty-array') became @('new-array1')).  See
   @('[books]/kestrel/acl2-arrays/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "acl2pl::acl2-programming-language"
                             "ACL2 Programming Language Library"))

   (xdoc::p
    "An ABNF grammar for ACL2's reader syntax was added
     in @('[books]/kestrel/acl2pl/grammar.abnf'),
     consisting of lexical and syntactic sub-grammars
     and specifying SBCL-specific behavior, with notes on CCL differences.
     A companion book of reader tests, organized to mirror the grammar,
     exercises the reader directly
     (@('[books]/kestrel/acl2pl/reader-tests.lisp'), certified only on SBCL).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "ACL2-IN-HOL Link Support")

   (xdoc::p "Tweaked makefile support in @('[books]/projects/acl2-in-hol/') to
   do a better job of cleaning, and tweaked @('README-acl2') to explain
   updating of @('tests/inputs/PKGS.lsp') and @('tests/inputs/PKGS.sml').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Alists Light")

   (xdoc::p "A new book on remove1-assoc-equal was added.  See
   @('[books]/kestrel/alists-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "apt::apt" "APT"))

   (xdoc::p "Several transformations were added (@('remove-nesting'),
   @('add-return-values'), @('arrange-ifs-and-mbts'), and
   @('annotate-c-locals')).  Various improvements were made to transformations,
   utilities, and tests.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "arithmetic-5" "Arithmetic-5 library"))

   (xdoc::p
    "The @(see arithmetic-5) library has been improved.  See the new section of
     @('arithmetic-5/README') entitled, &ldquo;1.D. The Moore Modifications to
     Prevent Some Rewrite Loops&rdquo;.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "arithmetic-light" "Arithmetic-light"))

   (xdoc::p "Rules were added/improved, and ACL2(r) support was improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "arm::arm32" "ARM32 Model"))

   (xdoc::p "Instruction models were added/fixed, and rules were improved.
   Some support for library calls was added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "axe" "Axe Toolkit"))

   (xdoc::p "Many improvements and fixes were made to the Axe toolkit,
   including the core tools and the JVM, x86, and ARM variants. Tests and
   examples were added and documentation was improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Bit-vector Arrays")

   (xdoc::p "Material on arrays of bit-vectors was split out from
   @('[books]/kestrel/bv-lists') into this new directory.  See
   @('[books]/kestrel/bv-arrays/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Bit-vector Lists")

   (xdoc::p "Rules were added and improved.  See @('[books]/kestrel/bv-lists/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "bv" "Bit-vectors"))

   (xdoc::p "Rules were improved/fixed.  New rules were added and some subsumed
   ones were removed.  A new book on @('logbitp') was created.  Some
   definitions were split out into separate books.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Booleans")

   (xdoc::p "Rules were added, improved, and organized.  See
   @('[books]/kestrel/booleans/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "c::c" "C Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c::language" "C Formalization"))

   (xdoc::p
    "We have added a formal notion of implementation environment,
     which describes things like the format of the various integer types.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c$::syntax-for-tools" "Tool-Oriented C Syntax"))

   (xdoc::p
    "We have made several extensions and improvements,
     including more support for C23,
     more precise validation.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5
    (xdoc::seetopic "c2c::transformation-tools" "C Transformation Tools"))

   (xdoc::p
    "We have improved and added transformations,
     in particular one to split struct types,
     which is more general than the previous one that splits struct objects.
     We have also started working out proof generation for struct splitting.")

   (xdoc::p
    "We have introduced a JSON-RPC interface to C-to-C transformations.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5
    "APT Support for ATC")

   (xdoc::p "Rewrite rules and theories were added that support using
    @(see apt::apt) to prepare to generate code with @(see
    c::atc). See @('[books]/kestrel/c/atc/support').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "data::data-lib" "Data-lib"))

   (xdoc::p
    "The "
    (xdoc::seetopic "hash::hashes" "hashes")
    " sub-library was refactored to provide an explicit serialization step,
     which was modified to be injective for objects not including bad atoms.
     Injectivity is proven.
     Performance was also improved on large integers.
     Although the serialization step was made explicit, the actual "
    (xdoc::seetopic "hash::jenkins-one-at-a-time" "Jenkins one-at-a-time")
    " hash algorithm fuses the serialization with the hash algorithm.")

   (xdoc::p
    "The @(see tset) library performance was improved.
     The @(tsee tset::from-oset) function is now linear complexity.
     @(tsee tset::from-list) now builds by first sorting into an @('oset')
     rather than naively inserting one element at a time.
     The @(tsee tset::subset) is now implemented
     similarly to @(tsee tset::diff).")

   (xdoc::p
    "The @(see tset::cursor) was rewritten.
     The new implementation is based on zippers,
     and allows bidirectional traversal.")

   (xdoc::p
    "A new data structure, @(see tmap)s, was introduced,
     representing finite maps with ordered keys.
     This closely mirrors @(see tset)s.")

   (xdoc::p
    "Benchmark suites were added for various operations in the library.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 "Executable Parsers")

  (xdoc::p "A proof was added that Mach-o parsing produces a proper parsed
  Mach-o file.  See @('[books]/kestrel/executable-parsers/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "fgl::fgl" "FGL library"))

   (xdoc::p
    "Added a feature to allow FGL to replay a proof with special attention to paths involved in some
     <em>reference counterexample</em>.")

   (xdoc::p
    "Allow FGL metafunctions and binder metafunctions to return hypotheses.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 (xdoc::seetopic "file-io-light" "File-io-light"))

  (xdoc::p "Rules were improved and quite a few were added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "acl2::fty" "FTY Library"))

   (xdoc::p
    "The @(see fty::deftset) and @(see fty::deftmap) type generators
     were introduced.")

   (xdoc::p
    "The @(tsee fty::defmake-self) macro was extended with
     a @(':ctor-style') option, to emit either positional constructor calls
     or keyword constructor macro calls,
     and a @(':universal') option, to generate a single dispatcher function
     that accepts a value of any of the covered types.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "HOL4 to ACL2 Translator")

   (xdoc::p
    "Two subdirectories @('v1/') and @('v2/') were created, where @('v1/')
     holds the existing work with some minor clean-up, and @('v2/') holds a new
     version that, in particular, includes support for user-defined datatypes.
     A new file, @('soundness/hol-in-acl2-supplement.pdf'), presents a
     soundness argument; see file @('README.txt') in that @('soundness')
     subdirectory for context.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 "JVM model")

  (xdoc::p "Various clarifications and improvements were made, including to the
  classfile parser, the invariants over the JVM state, and the checking of
  individual instructions and sequences.  See @('[books]/kestrel/jvm/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 (xdoc::seetopic "kestrel-books" "(Other) Kestrel Libraries"))

  (xdoc::p "Many other fixes and improvements were made to the Kestrel books,
  including many in response to AI code reviews.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 (xdoc::seetopic "lists-light" "Lists-light"))

  (xdoc::p "Rules were added (e.g., about @('all-same') and @('all-equal$')).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "quicklisp" "Quicklisp"))

   (xdoc::p
    "The cause of the intermittent osicat build failure
     (see @(see osicat) and GitHub issue #1938)
     was removed from the bundled CFFI,
     the manual fix instructions were corrected,
     and the update script now reminds users to check
     which patches need to be reapplied.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "zfc" "Set Theory Library"))

   (xdoc::p
    "Set theory development has continued in @('projects/set-theory/'), including
     new subdirectories for finiteness and basic topology.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "omap::omaps"
                             "Standard Ordered Maps (Omaps) Library"))

   (xdoc::p
    "The omap equivalence, @(tsee omap::mequiv),
     is now defined in the @('core') book.
     As a result, the @('with-fixing-theorems') book was removed
     and congruence rules are proved within @('core').")

   (xdoc::p
    "Added @(tsee omap::compose), @(tsee omap::inverse),
     @(tsee omap::restrict-values), @(tsee omap::identityp),
     @(tsee omap::injectivep), and @(tsee omap::closedp),
     along with theorems about them and some other new theorems.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std::std/util" "Standard Utilities Library"))

   (xdoc::p
    "The new @(tsee definductive) macro event was introduced
     to define inductive predicates via inference rules.")

   (xdoc::p
    "The @(tsee defirrelevant) macro is now documented,
     and the functions it generates no longer have
     a built-in type-prescription rule
     (using the new @(':type-prescription :none') option of @(tsee xargs)),
     so that a constant body no longer defeats
     the intended opacity of the function.")

   (xdoc::p
    "The @(tsee define) macro no longer generates an XDOC topic
     just because there are "
    (xdoc::seetopic "xdoc::set-default-parents" "default parents")
    ": a topic is now generated exactly when
     at least one of @(':parents'), @(':short'), and @(':long')
     is supplied and is not @('nil'), as in @(tsee defsection).
     The default parents are only used as the parents
     of a generated topic that has no @(':parents').
     Thus, @(':parents nil') is no longer needed to avoid the topic,
     while @(':short'), @(':long'), or @(':parents')
     must be supplied to obtain it.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 "Strings-light")
  (xdoc::p "New rules and tests were added.  See @('[books]/kestrel/strings-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "terms-light" "Terms-light Library"))

   (xdoc::p
    "Documentation was added for this library of
     lightweight utilities on pseudo-terms.
     Two utilities were added:
     @(tsee simple-untranslate-in-term), a readability pass that
     unquotes self-quoting constants and replaces translated arithmetic
     aliases such as @('binary-+') with their surface forms,
     and @(tsee reconstruct-and-untranslate-term),
     which composes it with @(tsee reconstruct-lets-in-term).  Also, various
     rules were added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Tools Library")

   (xdoc::p
    "Fixed @(see with-supporters) to @(see disable) appropriate names of
     theorems (not merely functions), to disable some rules for functions that
     it was mistakenly failing to disable, to avoid dropping suitable
     macro-aliases (see @(see macro-aliases-table)), to use bodies of @(tsee
     defconst) forms (which can avoid slow array accesses), to pull in
     well-founded relations (and their corresponding @(see
     well-founded-relation) rules) for definitions, and to do a more thorough
     job of pulling in @(tsee table) events.  Eliminated support for unused
     utility ('with-supporters-after').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 (xdoc::seetopic "typed-lists-light" "Typed-lists-light"))
  (xdoc::p "Rules were added, improved, and organized.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "unicode" "Unicode Library"))

   (xdoc::p
    "Documentation was added for the @('[books]/unicode/') library
     of Unicode characters and strings and UTF-8 encoding and decoding.
     Theorems were added about @(tsee utf8=>ustring) and @(tsee ustring=>utf8)
     on appended inputs, to support round-trip (parse-then-print) theorems
     for parsers that consume UTF-8.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 "(Kestrel) Utilities")

  (xdoc::p "Various rules were added (e.g., about margins, the @('print-base')
  global, and @('flatten-ands-in-lit')).  Utilities were added to translate
  terms in @(':logic) mode.  See @('[books]/kestrel/utilities/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  (xdoc::h4 "(Kestrel) x86 Library")

  (xdoc::p "Various rules were added, as were the functions @('esi') and
  @('edi') and some 8-bit and 16-bit register readers.  See
  @('[books]/kestrel/x86/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "x86isa::x86isa" "X86ISA Library"))

   (xdoc::p
    "We have added support for several instructions.")

   (xdoc::p
    "We have made various fixes and updates to code and documentation.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Documentation")

   (xdoc::p
    "A SQL injection vulnerability was fixed in the "
    (xdoc::ahref "https://acl2.org/doc" "web manual")
    " SEO PHP script.")

   (xdoc::p
    "The manual was improved to include some documentation that had been
    inadvertently left out (e.g., the @(see taspi) library and @(see defstobj+)).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Licensing Changes")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Build System Updates")

   (xdoc::p
    "The @('uses-gcc-c17') @(see build::cert_param) now
     properly generates the @('CERT_PL_USES_GCC_C17') @('make') variable.")

   (xdoc::p
    "A new @('sbcl-only') @(see build::cert_param)
     restricts certification of a book to when the host Lisp is SBCL.")

   (xdoc::p
    "It is now an error for a book to be tagged as needing ACL2(r) but also as
    incompatible with ACL2(r).  This can happen accidentally due to constraints
    propagated from different included books.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Testing")

   (xdoc::p
     "More tests have been added to the book
      @('system/check-system-guards.lisp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Miscellaneous")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "REPL History Variables")

   (xdoc::p
    "The file @('[books]/kestrel/hacking/acl2-repl-star-history.lsp')
     makes the Common Lisp REPL history variables
     @('*'), @('**'), and @('***') (values of previous commands) and
     @('+'), @('++'), and @('+++') (previous input forms)
     usable at the ACL2 top-level loop, without entering raw mode.
     It is loaded with @(tsee ld) from an @(see acl2-customization) file,
     as explained in the file.")

   ))

(defxdoc note-8-7-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in (xdoc::h3 ...)
; (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  (xdoc::h4 "Your Library Title")
;  (xdoc::p "Details go here.")

; Please put the h4's in alphabetical order, each preceded by 40 semicolons.
; You can also use (xdoc::h5 ...) under each h4, e.g. for sub-libraries:
; There is no need to order the h5's alphabetically,
; but please precede each h5 by 20 semicolons.
; If you are stuck, see the entries about other libraries.

  :parents (note-8-7 release-notes-books)

  :short "Release notes for the ACL2 Community Books for ACL2 8.7"

  :long

  (xdoc::topstring

   (xdoc::p
    "The following is a brief summary of
     changes made to the @(see community-books)
     between the releases of ACL2 8.6 and 8.7.")

   (xdoc::p
    "See also @(see note-8-7) for the changes made to ACL2 itself.
     For additional details,
     you may also see the raw "
    (xdoc::ahref "https://github.com/acl2/acl2/commits/master" "commit log")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "New Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "abstract-domains" "Abstract Domains"))

   (xdoc::p
    "A collection of abstract domains. This includes a theory of rational
     @(see interval::intervals), and a "
    (xdoc::seetopic "3vl" "three-valued logic")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "ACL2-IN-HOL Link Support")

   (xdoc::p
    "See @('[books]/projects/acl2-in-hol/README-acl2').  That directory provides
     modifications
     of the HOL-ACL2 link from a HOL4 distribution, updating ACL2 aspects of
     that link to work with the latest versions of ACL2.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "air::air" "AIR"))

   (xdoc::p
    "A preliminary library about AIR (Algebraic Intermediate Representation),
     which is used to express computations in zero-knowledge proofs.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "aleo::aleo" "Aleo Library"))

   (xdoc::p
    "Formalizations and proofs about the "
    (xdoc::ahref "https://aleo.org" "Aleo blockchain and ecosystem")
    ".")

   (xdoc::p
    "The existing "
    (xdoc::seetopic "aleobft::aleobft" "AleoBFT library")
    " is now a sub-library of this broader Aleo library.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "apt::apt" "APT Library"))

   (xdoc::p "A new @(see simplify-conjunctions) transformation was added (in
   progress), and @('def-equality-transformation') was improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "arm::arm32" "ARM32"))

   (xdoc::p
    "A formal model of the ARM32 CPU has been added.  This is still in progress,
     but it supports a variety of instructions seen in real-world ARM32 code.
     It is suitable for use with @(see axe).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "data::data-lib" "Data-lib"))

   (xdoc::p
    "Data-lib is a library for efficient data structures. Currently, it only
     includes "
    (xdoc::seetopic "tset::tset" "tsets")
    ", a tree-based implementation of finite sets, and the supporting "
    (xdoc::seetopic "hash::hashes" "hash")
    " function.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Executable Parsers")

   (xdoc::p "A new library, @('[books]/kestrel/executable-parsers/') was added to collect
   parsers for ELF, PE, and MACH-O executables.  The parsers, which previously
   lived elsewhere, were also improved in various ways.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "HOL4 to ACL2 Translator")

   (xdoc::p
    "The directory @('[books]/projects/hol-in-acl2/') contains a translator
     from HOL4 to ACL2 &mdash; more specifically, a translator to the
     integration of set theory with ACL2 supported by directory
     @('[books]/projects/set-theory/').  Examples are included.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Memory library")

   (xdoc::p "A new library, @('[books]/kestrel/memory/') was added to help in
   reasoning about memory spaces whose sizes are powers of 2.  Supported
   concepts include memory regions, subregions, and rules about disjointness of
   regions and non-equality of addresses.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "riscv::riscv" "RISC-V ISA Model"))

   (xdoc::p
    "A model of RISC-V ISA has been added, which covers
     unprivileged RV32IM, RV64IM, RV32EM, and RV64EM,
     (except for
     the @('FENCE'), @('HINT'), @('ECALL') and @('EBREAK') instructions),
     fully readable and writable address space,
     and no alignment checks for data in memory
     (but there are alignment checks for instructions).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "zfc" "Set Theory Library"))

   (xdoc::p
    "This work in progress supports the use of ACL2 to reason both about
     first-order set theory and about &ldquo;higher-order&rdquo;
     notions (without involving @(tsee apply$)).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Changes to Existing Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Alists-light Library")

   (xdoc::p "Various rules were added, as was the function @('acons-unique-eq'). See
   @('[books]/kestrel/alists-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "arithmetic-5" "Arithmetic-5 Library"))

   (xdoc::p
    "Certain rewrite loops involving function @('find-constant-addend') are now
     avoided.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "arithmetic-light" "Arithmetic-light Library"))

   (xdoc::p
    "A variety of improvements have been made, including adding new functions and
    proving various new rules (e.g., about functions such as @('ceiling'),
    @('floor'), @('mod'), @('ceiling-of-log'), @('min'), @('max'), etc.).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "axe" "Axe Toolkit"))

   (xdoc::p "Extensive improvements have been made to the general-purpose tools
   in the Axe Toolkit, including adding capabilities/features, adding new
   rules, improving rule-lists, simplifying and optimizing the implementation,
   and adding documentation.  To give just one example of a new feature, Axe
   Rewriters can now use an SMT solver to relieve hypotheses of conditional
   rules.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "axe-arm" "ARM variant"))

   (xdoc::p
    "A variant of Axe for reasoning about ARM32 binaries has been added.  This is
     still in progress but is capable of lifting simple ARM32 binary programs
     into logic.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "axe-jvm" "JVM variant"))

   (xdoc::p "Improvements were made to the unroller, which lifts JVM bytecode
   into logic while unrolling loops, and to the Formal Unit Tester.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "axe-risc-v" "RISC-V variant"))

   (xdoc::p
    "A variant of Axe for reasoning about RISC-V binaries has been added.  This is
     still in progress but is capable of lifting simple RISC-V binary programs
     into logic.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "axe-x86" "x86 variant"))

   (xdoc::p
     "Extensive improvements were made to the x86 variant of Axe, including the
     lifters-into-logic and the Formal Unit Tester.  These included
     improvements to robustness, generality, performance, documentation, etc.")

   (xdoc::p
    "Several new x86 binary lifting examples were added,
     including switch statement and jump table examples
     and string (@('char*')) examples.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "bigmems::bigmems" "Bigmems Library"))

   (xdoc::p
    "The @('bigmem::mem') and @('bigmem::mem$c') stobjs are now non-executable,
     saving memory in cases where they are not directly used.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "crypto::bls12-377-curves" "BLS12-377 Curves"))

   (xdoc::p
    "The BLS12-377 elliptic curve files were moved from
     @('[books]/kestrel/crypto/') to a new project directory
     @('[books]/projects/bls12-377-curves/').
     A Pratt certificate for the BLS12-377 base field prime was added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "bridge::bridge" "Bridge"))

   (xdoc::p
    "Python bindings for the ACL2 Bridge are available in
     @('[books]/centaur/bridge/python/').")

   (xdoc::p
    "Support for using the ACL2 Bridge with SBCL has been added in
     @('[books]/centaur/bridge/bridge-sbcl-raw.lsp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "bv" "BV Library"))

   (xdoc::p "A large number of improvements have been made to this library
   about bit-vectors, including adding and improving rules and improving
   definitions. See @('[books]/kestrel/bv/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "BV-lists Library")

   (xdoc::p "Various rules have been added/improved about functions that deal
   with lists and arrays of bit-vectors.  Definitions have been improved.  The
   functions bv-list-read-chunk-little, map-packbv-little, map-unpackbv-little,
   map-bvsx, and map-bvplus-val have been added.  See
   @('[books]/kestrel/bv-lists/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "c::c" "C Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c$::syntax-for-tools" "Tool-Oriented C Syntax"))

   (xdoc::p
    "We have made several extensions and improvements.
     Most notably, we have added
     a disambiguator,
     a validator,
     and a preprocessor that preserves inclusions under suitable conditions.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5
    (xdoc::seetopic "c2c::transformation-tools" "C Transformation Tools"))

   (xdoc::p
    "We have added several transformations,
     along with proof generation capabilities for some of the transformations.")

   (xdoc::p
    "A command-line interface to the C Transformations was also added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Clause-processors Library")

   (xdoc::p "Additional verified clause-processors were added (e.g., for
   pushing unary functions into @('if') branches).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "crypto::cryptography" "Cryptography Library"))

   (xdoc::p "Specifications for the BLAKE2b hash function and the CHACHA20
   stream cipher have been added, and the specifications/proofs for AES,
   BLAKE2s, SHA-3, and TEA have been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "fgl::fgl" "FGL Library"))

   (xdoc::p
    "Add @(see fgl::annotate) mechanism, a way of preventing of trivial rewrite
     loops by setting and detecting annotations on subterms.")

   (xdoc::p
    "Add various rewriter features: @(see fgl::fgl-hide), @(see fgl::trigger-constraints),
     @(see fgl::unconditional), @(see fgl::left-to-right), @(see fgl::conditionalize).")

   (xdoc::p
    "Add so-called identity congruences (see @(see fgl::add-fgl-id-congruence)), which indicate
     that a certain argument of a function can be rewritten under any equivalence that
     is applied to the function call.")

   (xdoc::p
    "Improved user interface for tracing applications of rewrite rules:
     see @(see fgl::fgl-rewrite-tracing), @(see fgl::fgl-trace), and
     @(see fgl::fgl-advanced-tracing).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "file-io-light" "File-IO-Light Library"))

   (xdoc::p "Various rules were added, and new function
   @('read-file-into-character-list-safe') was added to support reading the
   same file more than once.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "acl2::fty" "FTY Library"))

   (xdoc::p
    "A manual page explaining "
    (xdoc::seetopic "fty::fold" "general folds for fixtypes")
    " has been added.")

   (xdoc::p
    "A new event macro @(tsee fty::deffold-reduce) has been added,
     to generate reducing folds,
     according to the nomenclature explained in "
    (xdoc::seetopic "fty::fold" "the page on general folds")
    ". Similarly, an event macro @(tsee fty::deffold-map) has been added
     to generate mapping folds.")

   (xdoc::p
    "A new event macro @(tsee fty::defmake-self) has been added
     to generate functions for fixtype families mapping values to their
     canonical constructor forms.")

   (xdoc::p
    "Some utilities have been added to operate on the FTY database:
     see @(see fty::database).
     The data structures for the FTY database have been put into
     guard-verified logic mode.")

   (xdoc::p
    "The @(tsee fty::defset) and @(tsee fty::defomap) fixtype generators
     were improved to produce more robust proofs
     (with respect to the current theory, configuration, etc.).")

   (xdoc::p
    "A documentation topic has been added for @(tsee fty::defoption).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Helpers library")

   (xdoc::p "Improvements have been made to the tools to improve, speed-up, and lint check
   ACL2 books as well as to the Proof Advice tool that uses ML models to help
   with ACL2 proofs.  A tool was added to find duplicate rules in the world.  See
   @('[books]/kestrel/helpers/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "JVM model")

   (xdoc::p "Various rules were added and small improvements made.  See
   @('[books]/kestrel/jvm/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "kestrel-utilities" "Kestrel Utilities Library"))

   (xdoc::p
    "A new book was added for lightweight reasoning about ordinals.")

   (xdoc::p
    "A variant of @(tsee msg) called @(tsee msg$) was added to
     @(see message-utilities). @(tsee msg$) may be more convenient than
     to reason about, because it expands to a function which is disabled by
     default (in contrast to @(tsee msg), which macro-expands directly into a
     cons nest).")

   (xdoc::p
    "A new book, @('arith-fix-and-equiv.lisp'), has been added.
     This book defines predicates, fixers, and equivalence relations
     for the basic arithmetic types, as well as the ``maybe'' variants,
     It reuses existing definitions in the standard library when available.
     It introduces basic theorems, and refinements
     between all of the equivalence relations.
     The book @('arith-fix-and-equiv-defs.lisp')
     contains all of the definitions with no theorems and no dependencies.")

   (xdoc::p
     "Various other improvements/additions were made to the utilities in
     @('[books]/kestrel/utilities/'), such as @('defstobj+'),
     @('defmergesort'), @('defopeners') and @('xdoc::topparas').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "lists-light" "Lists Light Library"))

   (xdoc::p "Various improvements have been made, including adding new
   functions and new rules.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "oslib" "Oslib"))

   (xdoc::p
    "A new function, @(tsee oslib::get-decoded-time$), was introduced.")

   (xdoc::p
    "@(tsee oslib::date) now optionally includes a timezone.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "pfcs::pfcs"
                             "PFCS (Prime Field Constraint System) Library"))

   (xdoc::p
    "Unary negation and binary subtraction
     were added to the PFCS abstract syntax,
     concrete syntax (ABNF grammar),
     parser, semantics, and lifter.
     The R1CS-translatable subset recognizer
     and the PFCS string representations of AleoVM circuits
     were updated accordingly.")

   (xdoc::p
    "Parenthesized expressions were added
     as a primary expression alternative in the PFCS parser.
     A convenience function @('parse-def') was added
     for parsing a single PFCS definition from a string.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "primes::primes" "Primes Library"))

   (xdoc::p
    "Pratt certificate primality proofs were added for
     the KoalaBear prime (@('2^31 - 2^24 + 1'),
     used in the Plonky3 proving system),
     the Ed25519 base field and group order primes,
     and the NIST P-256 base field and group order primes.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "r1cs::r1cs" "R1CS Library"))

   (xdoc::p
    "A human-readable R1CS constraint printer @('p1cs') was added,
     supporting both the BN-254 and BLS12-377 scalar field primes.")

   (xdoc::p
    "The element recognizer for sparse vectors was factored out
     and renamed from @('r1cs-termp') to @('sparse-vector-elementp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "rstobj2::defrstobj" "Rstobj2 Library"))

   (xdoc::p
    "The concrete stobj generated by @(tsee rstobj2::defrstobj) is now
     non-executable, saving memory since this stobj is an implementation detail
     abstracted away from the user.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Schroeder-Bernstein Library")

   (xdoc::p
    "This library has moved from @('[books]/projects/schroder-bernstein/') to
     @('[books]/projects/schroeder-bernstein/') in order to reflect the
     prevailing German convention of printing an @('\"o\"') with umlaut as
     @('\"oe\"') when umlaut letters are unavailable.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Sequences Library")

   (xdoc::p "@('Defforall') can now be local and can now be used inside
   @('encapsulate') (when the @(':suppress-includes') option is used).  See
   @('[books]/kestrel/sequences/defforall.lisp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/basic" "Standard Basic Library"))

   (xdoc::p
    "A macro @('controlled-configuration') has been added,
     in @('[books]/std/basic/controlled-configuration'),
     to go into a ``controlled configuration'',
     i.e. one where many built-ins are disabled (including tau),
     there is no implicit induction,
     and certain options of @(tsee define) (if present)
     are set to certain values.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/typed-alists"
                             "Standard Typed Alists Library"))

   (xdoc::p
    "A theorem has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "omap::omaps"
                             "Standard Ordered Maps (Omaps) Library"))

   (xdoc::p
    "The theories around @(tsee omap::submap) and @(tsee omap::compatiblep)
     have been greatly extended.
     The @(see omap::pick-a-point) and @(see omap::double-containment)
     proof strategies have been added, mirroring those from @(see std/osets).
     Similarly, an @(see omap::extensionality) rule has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "set::std/osets" "Standard Osets Library"))

   (xdoc::p
    "Many non-recursive @(see set::primitives) have been declared inline.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std::std/util" "Standard Utilities Library"))

   (xdoc::p
    "A "
    (xdoc::seetopic "patbind-macro" "@('macro') binder")
    " for @(tsee b*) has been added. This binder closely resembles the "
    (xdoc::seetopic "patbind-fun" "@('fun') binder")
    ", but expands to a @(tsee macrolet) instead of an @(tsee flet).")

   (xdoc::p
    "The untranslation procedure for function macros introduced by
     @(see define) was fixed to properly handle nullary function macros.")

   (xdoc::p
    "The @(tsee defirrelevant) event macro was extended to optionally take a
     @(':long') form, overriding the default if present.")

   (xdoc::p
    "The @(tsee std::defredundant) event macro was extended to accommodate
     function definitions with all kinds of supported "
    (xdoc::seetopic "declare" "declarations")
    ".")

   (xdoc::p
    "The @(tsee std::defaggregate) utility was fixed to support the tagless
    :tree case.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Terms-light Library")

   (xdoc::p "Various rules were added, and small improvements/additions were made to the
   functions that process terms.  See @('[books]/kestrel/terms-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Tools Library")

   (xdoc::p
     "The \"defthm-macro\" generated by @(tsee make-flag) has been fixed to
      handle theorems over trivial @(tsee mutual-recursion) cliques consisting
      of just one function.")

   (xdoc::p
     "The utility, @(tsee with-supporters), has been improved in several ways,
      including (but not limited to) the case that support comes from a @(see
      local) event preceding the @('with-supporters') call; by extending the
      tracking of supporters to functions introduced by @(tsee defabsstobj)
      events; and improving efficiency by avoiding some duplicated compilation.
      Thanks to Eric Smith for providing examples, and for suggesting elision
      of generated supporting events (see discussion of @(tsee elide-event)
      just below).")

   (xdoc::p
     "A new utility, @(tsee elide-event), maps an event to one that avoids
      declarations that are unnecessary when either including a book or making
      the second pass of an @(tsee encapsulate) event.  Thanks to Eric Smith
      for a chat leading to development of this utility.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Typed-lists-light Library")

   (xdoc::p "Various rules were added/improved, and various functions over typed lists,
   such as @('all->='), were moved here.  See @('[books]/kestrel/typed-lists-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "x86isa::x86isa" "X86ISA Library"))

   (xdoc::p
    "A new summary of implemented and unimplemented instructions has been added.
     at @(see x86isa::implemented-instructions).
     It is organized according to the sections of
     Chapter 5 of Volume 1 of Intel's Software Development Manual (SFM).
     The summary is generated from the opcode maps,
     and thus it is always automatically up to date.")

   (xdoc::p
    "Support for several instructions has been added.
     Currently supported instructions can be seen at
     @(see x86isa::implemented-instructions).")

   (xdoc::p "Several instruction bugs were fixed:")
   (xdoc::ul
    (xdoc::li "Incorrect flag computation in CMPXCHG, SBB (AF flag), and SAR.")
    (xdoc::li "Incorrect results from SHLD, BTS, and BTR.")
    (xdoc::li "Incorrect decoding of PSLLDQ/PSRLDQ and SSE2 shifts with immediate counts.")
    (xdoc::li "Byte arithmetic operations incorrectly promoting to 64-bit results.")
    (xdoc::li "SSE2 packed shifts with large XMM-register counts causing Lisp errors.")
    (xdoc::li "Fix VPAND, VPANDN, VANDP, VANDNP, and VORP implementations.")
    (xdoc::li "PSHUFLW performing PSHUFHW instead.")
    (xdoc::li "Packed subtraction performing addition.")
    (xdoc::li "MOVSLDUP and MOVDDUP being mapped to an incorrect implementation."))

   (xdoc::p
    "Added a new framework @(see x86isa::asmtest) for testing instruction
     implementations against assembly snippets.")

   (xdoc::p
    "Added a test generator @('testgen') for @(see x86isa::asmtest) that uses
     XED to iterate over x86 instructions and automatically generate test
     snippets.")

   (xdoc::p
    "The Linux loader memory layout was updated to provide more space
     for larger initrd images, and it now writes disk images directly into the
     model memory instead of first being read into an intermediate byte list,
     reducing peak memory usage.")

   (xdoc::p
    "The TTY peripheral raw lisp code now supports a @('TTY_DEBUG') environment
     variable that enables the @(':reuse-address') option on the TTY TCP
     socket.")

   (xdoc::p
     "Refactoring was done to reduce the scope of trust tags and to avoid
     unnecessary dependencies, which speeds up certification.")

   (xdoc::p
     "Various other improvements were made, e.g., to @('defbitstruct'), to @('flgi')
     and related macros, and to linear memory operations like @('rml128').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "X86 Library")

   (xdoc::p
     "Many improvements were made to the @('[books]/kestrel/x86/') library,
     which is based on and extends the X86ISA library.  These improvements
     support symbolic execution with the x86 variant of Axe.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "xdoc::xdoc" "XDOC Library"))

   (xdoc::p
    "@(see xdoc::Defsection) now prints the corresponding error message
     when the event fails due to a malformed @(':short') or @(':long') form.")

   (xdoc::p
    "XDOC support for a number of HTML @(see xdoc::entities) was added.
     In particular, many letter variants with diacritics.")

   (xdoc::p
    "Added utility @(tsee eval-events-from-file), to create an event that
     evaluates events from a file.")

   (xdoc::p
    "Display of typewriter font has been improved for dark backgrounds.")

   (xdoc::p
    "A bibtex parser was introduced, as well as tools to generate XDOC from
     bibtex entries. See @('[books]/kestrel/bibtex/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "XML Parser")

   (xdoc::p "The XML parser in @('[books]/kestrel/xml') is now guard-verified
   and handles errors better.  See @('[books]/kestrel/xml/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Documentation")

   (xdoc::p
     "The bleeding-edge version of the ACL2+Books manual is now available at "
     (xdoc::ahref "https://acl2.org/doc" "acl2.org/doc")
     ".  It tracks the latest development snapshot of ACL2 from GitHub and
      is automatically updated every time the master branch builds
      successfully.")

   (xdoc::p
    "The @(see installation-instructions) and related topics have been updated and
    clarified.")

   (xdoc::p
    "A new topic, @(see how-to-contribute), was added.
     The existing @(see best-practices) topic was greatly extended.
     Git-related topics, such as @(see git-quick-start) have been simplified
     and clarified.")

   (xdoc::p
    "A new topic, @(see emacs-workflow), has been added to describe a typical
    Emacs-based workflow that many ACL2 users rely on.")

   (xdoc::p
    "The publications page available from the ACL2 home page has been replaced
     by the :DOC topic, @(see publications).  Also, a new topic, @(see
     pubs::pubs-workshops), lists all the ACL2 Workshop papers since 1999.")

   (xdoc::p
    "A new topic, @(see pubs::pubs-videos), has been added to collect links to videos
    about ACL2.  It includes links to an in-depth multi-part tutorial series
    for learning ACL2.")

   (xdoc::p
    "A new topic, @(see community), has been added about how to get help with ACL2
    and become involved in the ACL2 Community.")

   (xdoc::p
    "A new topic, @(see mailing-lists), has been added with information about the
    various ACL2 mailing lists.")

   (xdoc::p
    "Several changes were made to the "
    (xdoc::ahref "https://acl2.org/doc" "web manual")
    ". The ``jump to'' bar now shows more results in the preview.
     If the current text is not a prefix of an topic, the preview now shows
     substring matches. General improvements were made to the local ``search''
     functionality, including improving tokenization and searching through
     @(':short') forms. Finally, when the manual is deployed with a database
     (in contrast to viewing a local copy, see @(see xdoc::deploying-manuals)),
     we offer server-side searching using sqlite's built-in search
     capabilities. This searches through @(':long')s,
     in addition to @(':short')s and topic names.")

   (xdoc::p
    "@(see character-encoding) has been updated to remove old advice and to
     link to a new topic, @(see using-utf-8).")

   (xdoc::p
    "A new topic, @(see osicat), was added. It describes an occasional
     build issue caused by a race condition in the build logic,
     as well as the fix.")

   (xdoc::p
    "Options have been added for stricter checking of documentation (causing an
    error when a topic has no parents or has parents that are not valid
    topics).  These stricter checks have been enabled for the main manual
    build.  Also, various broken links have been fixed.")

   (xdoc::p
    "The main GitHub README for the ACL2 project has been updated and clarified.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Licensing Changes")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Build System Updates")

   (xdoc::p
     "The Makefile for the Community Books was improved in various ways,
     including speeding up the @('basic') target and refining the list of slow
     books excluded from most builds.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Testing")

   (xdoc::p
     "Additional test plans have been added to the "
     (xdoc::ahref "https://leeroy.defthm.com/" "Jenkins server for
      ACL2 regression testing")
     ".  Related scripts have been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Miscellaneous")

   (xdoc::p
    "Books based on @(tsee run-script) now certify even when gag-mode has been
     set in advance, say, by an @(see acl2-customization) file.")

   (xdoc::p
    "Tests run by certifying @('kestrel/acl2data/gather/tests/run-tests.lisp')
     would fail when environment variable @('ACL2_CUSTOMIZATION') was set.
     That bug has been fixed.")

   (xdoc::p
    "The new directory @('demos/attach-stobj/') illustrates the use of @(tsee
     attach-stobj).  See file @('README.txt') in that directory.  Additional
     tests of @('attach-stobj') may be found in the directory
     @('system/tests/attachable-stobjs/')")

   (xdoc::p
    "The new book @('demos/fp.lisp') (with associated files @('fp.acl2') and
     @('fp-raw.lsp') in the same directory) illustrates the power of @(tsee
     partial-encapsulate), showing how it is used in the implementation of
     floating-point operations in ACL2.  Note that an extensive test suite for
     floating-point operations may be found in
     @('demos/floating-point-input.lsp'), with associated output file
     @('demos/floating-point-log.txt').")

   (xdoc::p
    "Some books that previously did not work with ACL2(r) @(see real) have been
    made compatible with ACL2(r).")

   ))

(defxdoc note-8-6-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in (xdoc::h3 ...)
; (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  (xdoc::h4 "Your Library Title")
;  (xdoc::p "Details go here.")

; Please put the h4's in alphabetical order, each preceded by 40 semicolons.
; You can also use (xdoc::h5 ...) under each h4, e.g. for sub-libraries:
; There is no need to order the h5's alphabetically,
; but please precede each h5 by 20 semicolons.
; If you are stuck, see the entries about other libraries.

  :parents (note-8-6 release-notes-books)

  :short "Release notes for the ACL2 Community Books for ACL2 8.6"

  :long

  (xdoc::topstring

   (xdoc::p
    "The following is a brief summary of
     changes made to the @(see community-books)
     between the releases of ACL2 8.5 and 8.6.")

   (xdoc::p
    "See also @(see note-8-6) for the changes made to ACL2 itself.
     For additional details,
     you may also see the raw "
    (xdoc::ahref "https://github.com/acl2/acl2/commits/master" "commit log")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "New Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "aleobft::aleobft" "AleoBFT"))

   (xdoc::p
    "Formal specification and correctness proofs of AleoBFT,
     a Byzantine-fault-tolerant consensus protocol,
     used in the "
    (xdoc::ahref "https://aleo.org" "Aleo blockchain")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "CSV Library (@('kestrel/csv/'))")

   (xdoc::p
     "This library contains a parser for CSV (comma separated value) files and
      utilities for handling parsed CSV files.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Ethereum Virtual Machine")

   (xdoc::p
    "A (partial) formal specification of the Ethereum Virtual Machine (EVM) has
    been added as @('kestrel/ethereum/evm/').  This is a work in progress.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Floating-Point Arithmetic")

   (xdoc::p
    "A new, cleanroom formalization of IEEE-754 floating point arithmetic has been
     added as @('kestrel/floats/').  This is a work-in-progress.  It was
     previously part of Kestrel's JVM model.  An initial specification for
     floating-point rounding has been added, and various proofs have been added
     to show that some notions from this library agree with the corresponding
     notions in the RTL library.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "FM9801")

   (xdoc::p
    "Jun Sawada's 1998-1999 dissertation work, consisting of verification for
     the FM9801 pipelined microprocessor design, has been added as directory
     @('projects/fm9801/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Gaussian Elimination Library")

   (xdoc::p
    "This is a work in progress for solving Ax = b, for sparse matrices A.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Group Theory Library")

   (xdoc::p
    "Added seven books to @('projects/groups/') on the topics of homomorphisms,
     direct products, the Fundamental Theorem of Finite Abelian Groups,
     symmetric groups, group actions, the Sylow theorems, and simple groups.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Kestrel Hints Library")

   (xdoc::p
     "A new library (@('kestrel/hints/')) has been added for manipulating
      hints (combining, removing, applying renamings, etc.). This gathers
      and improves existing utilities, and adds new ones.")

   (xdoc::p
     "A new hint, @(':casesx'), has been added to make a @(':cases') hint
      with all possible combinations of a given set of cases.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Leo Library")

   (xdoc::p
    "An initial ACL2 library for Leo,
     Provable Inc.'s language for zero-knowledge applications.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "M6")

   (xdoc::p
    "Hanbing Liu's 2006 dissertation work on a \"defensive JVM\" has been added
     as directory @('models/jvm/m6/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Machine Learning Library")

   (xdoc::p
    "Added support and testing for generation of *__acl2data.out files for
     machine learning.  The idea is to break proofs systematically and record
     resulting information, including checkpoints.  See
     @('kestrel/acl2data/README') and @('kestrel/acl2data/gather/README').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Schroder-Bernstein Library")

   (xdoc::p
    "This added a proof of the Schroder-Bernstein theorem. See
     @('projects/schroder-bernstein/README.md').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "World Light Library")

   (xdoc::p
     "A new library (@('kestrel/world-light/')) has been added to collect
     lightweight world utilities (querying the world, gathering event names,
     etc.).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "XML Library (@('kestrel/xml/'))")

   (xdoc::p
     "This library contains a simple XML parser.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Zipfile Library")

   (xdoc::p
     "A new library (@('kestrel/zip/')) has been added for handling .zip files.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Changes to Existing Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "abnf::abnf" "ABNF Library"))

   (xdoc::p
    "This library has been moved
     from @('[books]/kestrel/abnf/')
     to @('[books]/projects/abnf').")

   (xdoc::p
    "The library has been refactored to organize its constituents more clearly.
     Some parts of the documentation have also been improved and extended
     in the process of doing this refactoring.")

   (xdoc::p
    "The parsing generation tools
     have been significantly extended and improved.")

   (xdoc::p
    "New tools have been added to read grammars from files
     into formal ACL2 representations,
     to prove properties of the grammars,
     and to generate functions and theorems about the grammars.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "ACL2 Arrays Library (@('kestrel/acl2-arrays/'))")

   (xdoc::p
     "Various rules and tests have been added/improved, and library organization
     has been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "acl2pl::acl2-programming-language"
                             "ACL2 Programming Language Library"))

   (xdoc::p
    "Some fixtype names have been improved and made more consistent.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Alists Light Library (@('kestrel/alists-light/'))")

   (xdoc::p
     "Various rules have been added/improved, some new functions and books have
      been added, and library organization has been improved.  A few functions
      have been deprecated, including @('lookup-equal-lst') (use
      @('map-lookup-equal') and @('clear-key') (use @('remove-assoc-equal')).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "apt::apt" "APT Library"))

   (xdoc::p
    "The @(tsee apt::simplify) transformation no longer breaks when certain @(see
     default-hints) or @(see override-hints) are present.")

   (xdoc::p
    "The @(tsee apt::simplify) transformation uses the new @('heavy-linear-p')
     capability (see @(see note-8-6) to strengthen the use of @(see
     linear-arithmetic) during rewriting.")

   (xdoc::p
    "The @(tsee apt::simplify) transformation, when called with option
     @(':untranslate t'), removes some unused @(tsee let) bindings and @(tsee
     let*) bindings that formerly remained.")

   (xdoc::p
    "The @(tsee apt::restrict) transformation has been improved
     to generate more robust proofs,
     which get around certain ACL2 heuristics.")

   (xdoc::p
     "Minor improvements were made to rename-params (fixed handling of ignores),
      finite-difference (e.g., :extra-guard option), wrap-output,
      drop-irrelevant-params, and rename-params.")

   (xdoc::p
     "Documentation was improved.")

   (xdoc::p
     "The @('def') utility for wrapping calls to transformations was added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arithmetic Light Library (@('kestrel/arithmetic-light/'))")

   (xdoc::p
     "Various rules have been added/improved, proofs have been sped up, new books
     have been added, and library organization has been improved.  Dependence
     on other libraries, such as @('ihs'), has been reduced.  Some work was
     done to get more books working with ACL2(r).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "axe" "Axe Toolkit"))

   (xdoc::p
     "Many improvements have been made to the Axe toolkit.  These include
     improvements to the legacy Axe tools (Rewriter, Prover, and Equivalence
     checker) as well as to the new tools (rewriters, provers, etc.) that we
     are creating.  These new tools are generated from a template for various
     applications, and we sometimes refer to them as generated rewriters,
     generated provers, etc.  Improvements specific to individual Axe
     variants (for x86, JVM, and R1CS reasoning) are discussed in further
     sections, below.")

   (xdoc::p
     "Various Axe-specific rewrite rules have been added, improved, organized, and
      renamed.  Rule-lists have also been improved in many ways (e.g., to build in
      more simplifications).")

   (xdoc::p
     "Axe rewriters were improved in various ways (most of these improvements apply
to the new, generated rewriters).  Handling of @('if') was improved when the
test can be resolved.  Rewriting of @('bvif') now assumes the test when
rewriting the then-branch (and assumes the negation of the test when rewriting
the else-branch).  When rewriting a DAG node that is an @('if') or @('myif'),
replacements of the test that preserve @('iff') are allowed.  Non-nil branches
of @('boolif')s now rewrite to @('t') (since @('boolif') bool-fixes them).
Equality assumptions are interpreted as directed equalities and used to replace
terms as indicated.  A new variant of hit-counting efficiently counts only the
total number of hits, not the number per rule.  Generate rewriters now
use (approximate) internal context information.")

   (xdoc::p
     "When memoization is enabled, generated rewriters now do two rewrites, first
with memoization and then a second one using node contexts (but no memoization,
for soundness).  We sometimes need to use the node contexts, but we also want
memoization turned on when most of the work is being done (this can make a huge
difference in the speed of large rewrites).  When a rewriter does makes two
passes, it now ensures the reduced rule limits from pass 1 are passed to pass
2.")

   (xdoc::p
     "Axe rules now support binding hypotheses. These must be wrapped in
calls of the identity function @('axe-binding-hyp').")

   (xdoc::p
     "Lambdas are no longer always expanded in normal hypotheses of Axe rules.
Instead, we call @('pre-simplify-term') to apply various theory-independent
simplifications to them (e.g., removing unnecessary lambda bindings, such as
those that bind variables to constants).  The same simplifications are also now
applied to the right hand sides of Axe rules.")

   (xdoc::p
     "Various theorems were proved about the implementation of Axe itself, and
theorems were added to justify some of Axe's operations (e.g., simplifications
it makes).  Many skip-proofs in the legacy Axe tools were removed, and more
code was put into @(':logic') mode.  Many guards were added, improved, or
strengthened, and more code has been guard verified.  Proofs about the
implementation (e.g., termination, guard, and return type proofs) were sped up
and made more robust.  Many clarifications were made to the code, and code style
was modernized.")

   (xdoc::p
     "Generated provers now support the @(':var-ordering') option to prevent
undesirable substitutions.  The new prover tactic :rewrite-top causes rewriting
only of literals whose top nodes match rewrite rules.  A rare completeness
issue was fixed, and each generated prover can now have its own set of
@('default-global-rules').  The @(':extra-global-rules') and @(':count-hits')
options were also added.  Handling of empty clauses was improved.  Some
quadratic prover behaviors (in the number of literals) are now avoided.")

   (xdoc::p
     "The dependencies of Axe were reduced, as were the rules exported when Axe is
included (e.g., rules Axe uses to reason about its own implementation).")

   (xdoc::p
     "The Tactic Prover now applies a set of rewrite rules before calling STP on a
goal. These prepare the proof for STP by rewriting unsupported constructs into
supported ones (e.g., splitting rotations with non-constant rotation amounts
into cases).  Also, a @(':sweep-and-merge') tactic is being added (currently it
just prints the probable facts).  Improvements have also been made to probable
fact finding.")

   (xdoc::p
     "At least one fix was made to the STP translation, and supporting analyses,
such as type inference, were improved and clarified.  The formalization of Axe
types was improved (including some long awaited changes), and better error
checking is now done.  STP calls record the time taken.  The environment variable
@('STP') can now override the default location of STP.  More options have been
added to the @('stp-clause-processor').")

   (xdoc::p
     "The @('ACL2_STP_VARIETY') environment variable now controls how STP is to be
called, specifically the max conflicts option.  The default is 2, and a value
of 3 should work with the latest STP.  See @(tsee stp).")

   (xdoc::p
     "A @(':max-conflicts') option was added to the query tool.")

   (xdoc::p
     "The @('prove-equivalence2') tool was renamed to @('prove-equal-with-tactics').")

   (xdoc::p
     "Evaluation was improved to build more functions into the evaluators.")

   (xdoc::p
     "Tests and examples were added and improved (e.g., when new tool options reduce user input required).
   New examples include some Axe verifications of AES implementations.
   Documentation has also been improved.")

   (xdoc::p
     "Pruning of unreachable if branches has been improved (evaluating additional
ground terms and supporting @('boolif') and @('bvif')).  More assumptions are
now used when pruning as well.")

   (xdoc::p
     "The implementation was optimized in various ways, e.g. by using stobjs and
fast-alists, by using @('tshell-call') instead of @('sys-call') (much faster),
and by having the memoization use a tree hash that is less likely to have
collisions.  Generated rewriters were optimized to gather groups of common
arguments into a stobjs, to reduce the number of arguments that have to be
pushed for each call.  A second rewriting pass (to use internal contextual
information) is now avoided when there are no @('if')s (or similar functions).")

   (xdoc::p
     "The Equivalence Checker now allows the @(':types') argument (usually an alist)
to be just @(':bits') or @(':bytes'), which is taken to describe all variables.
The @(':prove-theorem') option (default nil) was added to control whether an ACL2
theorem is generated after the proof.  Also, @('bv-array-if') can now appear in
pure DAGs.  Finally, after proving a node is constant, the tool doesn't then try
to merge it with a smaller node.")

   (xdoc::p
     "The @('unroll-spec-basic') tool now uses a better set of rules, and the
@(':assumptions') argument can now be @(':bytes') or @(':bits'), meaning to
assume all variables have those types.")

   (xdoc::p
     "Printing was significantly improved (e.g., to print elapsed times, to print
more information for failures, and to elide uninteresting output).
Counterexample printing has also been improved, as has printing when monitoring
rules (only printing relevant DAG nodes and suppressing printing of huge
assumptions) and when printing assumptions (adding the ability to elide given
function calls).")

   (xdoc::h4 "Axe JVM toolkit (@('kestrel/axe/jvm/'))")

   (xdoc::p
  "The Java Formal Unit Tester now analyzes all methods whose names start with
   @('test') or @('fail_test'), with the latter former expected to pass and the
   latter expected to fail.  The Formal Unit Tester was improved in other
   ways (e.g., handling of type assumptions for arrays), and several examples
   of using it have been added.  The @('unroll-java-code') tool has been
   improved in several ways, and the model of exception handling was also
   improved.")

   (xdoc::h4 "Axe R1CS toolkit (@('kestrel/axe/r1cs/'))")

   (xdoc::p
     "The R1CS variant of Axe has benefited from many of the general Axe
   improvements mentioned above, especially scalability improvements to
   generated provers.  Also, more global rules have been built in.")

   (xdoc::h4 "Axe x86 toolkit (@('kestrel/axe/x86/'))")

   (xdoc::p
     "Many improvements were made to the x86 variant of Axe, including incorporation
of improved rules and normal forms from the @('kestrel/x86') library (described
below).  Some of these improvements are in-progress and are currently being
further improved.  Further Caveat: Some improvements described in this section
apply only to lifting of 64-bit code, or only to the Lifter variant that
unrolls loops.")

   (xdoc::p
     "The x86 Axe tools now use an Axe Rewriter variant specialized for x86
reasoning.")

   (xdoc::p
     "A new tool, @('prove-functions-equivalent'), can be used to directly show
equivalence of two (simple) x86 binary functions.")

   (xdoc::p
     "Support for parsing and lifting ELF files was added, as was a
:position-independent option.")

   (xdoc::p
     "Lifting of x86 code into logic was improved in many ways, including new rules, new normal forms,
improved rule-lists, better support for floating-point operations, better
debugging, more ways to indicate which components of the final state should be
extracted, and improved generation of assumptions for lifting.  The
@(':assumptions') option has been renamed to @(':extra-assumptions') (these
augment, not replace, the assumptions added by the tool).  A new
@(':untranslatep') option controls whether to untranslate terms when printing.")

   (xdoc::p
     "Lifting has been optimized (e.g., by avoiding passing in unhelpful assumptions
when pruning).  Also, the Lifter avoids opening @('fetch-decode-execute')
unless it can resolve the next instruction byte.  This can make failures easier
to read.  The Lifter now ensures that the result is simplified, even in the
special case when pruning finished the run by pruning away all non-finished
branches.  The Lifter no longer generates a theorem by default (since the
theorem assumptions mention the program, printing the theorem can crash the
pretty printer if the program is large).  However, when the theorem is
generated, the automatically generated assumptions are now included.")

   (xdoc::p
     "The ability to name and describe the types of inputs was added.  This can help
the tools put in some assumptions automatically.  If this option is used, the
Lifter puts in assumptions about the inputs being separate from the code and
the saved return address.  Also, the assumptions about inputs being disjoint
from subsequent stack slots are now sensitive to the number of stack slots
specified.  For an array input, variables can now be introduced for individual
elements.  The scheme for introducing variable for registers has been improved,
and type assumptions are now generated for these variables.  Initial support
for Lifter @(':output-indicators') that are SIMD registers has been added.")

   (xdoc::p
     "The order of parameters in generated functions has been improved (to match x86
calling conventions), and the @(':non-executable') option can now take the
value @(':auto').")

   (xdoc::p
     "The Axe x86 tools now always use @('if'), not @('myif').  Since ACL2 rewrite
rules can now target calls of @('if'), @('myif') is less important and may be
deprecated.")

   (xdoc::p
     "An executable to be lifted must now be indicated by giving its path.  Passing
in an entire parsed executable, as was previously done, is now deprecated.")

   (xdoc::p
     "Examples were added, including a proof of an x86 implementation of the TEA
 block cipher, and an example of lifting and verifying a recursive x86
 factorial program.")

   (xdoc::p
     "A Formal Unit Tester for x86 binaries was added.  This can be used to augment
unit test suites with small proofs about binary programs.")


   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Bit-vector Library (@('kestrel/bv/'))")

   (xdoc::p
     "A large number of bit-vector rules were added, collected, improved, and
renamed.  One focus was on rules that introduce BV operators by rewriting
arithmetic or @('bitops') or @('rtl') terms.  Add new scheme for splitting
leftrotate into cases was introduced.  Quite a few rules have been disabled by
default.  Some proofs were sped up (especially the adder proofs).  Library
organization was improved. Some definitions were split into separate books, to
support including them without all of the corresponding rules.")

   (xdoc::p
     "Functions @('bvxor2'), @('bvor2'), and @('bvand2') have been renamed to
      @('bvxorn'), @('bvorn'), and @('bvandn').")

   (xdoc::p
     "New functions @('bitxor$'), @('bitand$'), and @('bitor$') have been
      added (faster, via stricter guards).")

   (xdoc::p
     "The book @('logand2.lisp') was renamed to @('logand-b.lisp').")

   (xdoc::p
     "A typed bit-vector equality operation @('bvequal') was added, as was the
      function @('putbyte') to replace a byte in a bit-vector.")

   (xdoc::p
     "The functions @('bvshl') and @('bvshr') have been improved to support nicer
      type theorems.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Bit-vector Lists Library (@('kestrel/bv-lists/'))")

   (xdoc::p
     "Various rules have been added/improved (e.g., rules about bit packing), the
function @('packbvs-little') was added, a book about reading contiguous chunks
of elements from BV arrays has been added, and library organization has been
improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Booleans Library (@('kestrel/booleans/'))")

   (xdoc::p
     "Various rules have been added/improved, and library organization has been
improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "c::c" "C Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c::language" "C Language Formalization"))

   (xdoc::p
    "The language formalization has been simplified
     and moved out of ATC and into the C formalization proper,
     i.e. into the deep embedding of C in ACL2,
     which is now independent from the shallow embedding of C in ACL2.")

   (xdoc::p
    "Support has been added for
     external object definitions (i.e. global variables) of array types.")

   (xdoc::p
    "Support has been added for structures with flexible array members.")

   (xdoc::p
    "An initial simple model of preprocessing has been added,
     along with support for file sets consisting of headers and source files.")

   (xdoc::p
    "An ABNF grammar for a subset of C has been added.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c$::syntax-for-tools" "Tool-Oriented C Syntax"))

   (xdoc::p
    "A new sub-library has been added,
     which contains an abstract syntax,
     and accompanying concrete syntax formulation,
     intended for use by tools like code generators and transformers.
     This sub-library also includes
     a parser from the concrete to the abstract syntax,
     a printer from the abstract syntax to the concrete syntax,
     and other tools to operate on this syntax.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c::atc" "ATC, the C Code Generator for ACL2"))

   (xdoc::p
    "Support has been added for
     external object definitions (i.e. global variables) of array types,
     via a new @(tsee c::defobject) event macro.")

   (xdoc::p
    "The user documentation of @(tsee c::defstruct)
     has been extended and improved.")

   (xdoc::p
    "The event macro @(tsee c::defstruct) has been extended
     to support flexible array members.
     This macro has also been extended to generate
     struct constructors as well as whole-array-member readers and writers.")

   (xdoc::p
    "Support has been added to represent and generate
     code that handles structures by value,
     in addition to code that handles structures by pointer.")

   (xdoc::p
    "An option to generate header files has been added.
     The previous keyed option to specify the output file path
     has been replaced with two keyed options to specify
     the output directory path and the file name without the extension.")

   (xdoc::p
    "A new proof generation approach has been started,
     where smaller, more modular proofs are generated
     for each generated C construct.
     This new approach will co-exist with the current one,
     until the former will replace the latter.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5
    (xdoc::seetopic "c2c::transformation-tools" "C Transformation Tools"))

   (xdoc::p
    "A new sub-library has been added,
     which contains tools to perform C-to-C transformations.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Centaur Library")

   (xdoc::p
    "A soundness issue was fixed in @(tsee tshell-call), which was modified to
     take and return @(tsee state). To accommodate users who do not wish to
     refactor to this new stateful variant, the old version was retained and
     moved to a new book under the name @(tsee tshell-call-unsound).")

   (xdoc::p
    "Improvements to decomposition proof methodology in VL/SVTV framework. New
     support for reasoning about FSMs based on SVTV symbolic simulations. New
     efficient method for equivalence checking two different evaluations of the
     same SVEX.  Improvements to SVTV-CHASE debugging tool including mode for
     comparing two runs.")

   (xdoc::p
    "Improved AIGNET transforms -- new BDD parametrization transform, updates to
     allow AIG pointer arguments to transformation configs")

   (xdoc::p
    "Add exhaustive AIG simulation as a SAT checking option in FGL")

   (xdoc::p
    "Clean up and add various improvements to @(see def-bounds) tool")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Clause Processors Library (@('kestrel/clause-processors/'))")

   (xdoc::p
     "Library organization was improved and a :well-formedness-guarantee was added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Cryptography Library (@('kestrel/crypto/'))")

   (xdoc::p
     "Formal specifications have been added for the AES block cipher, the TEA block
     cipher, and the SHA-3 hash function.  Proofs have been done to connect
     the SHA-3 spec to the Keccak spec.")

   (xdoc::p
     "The formalization of rank-1 constraint systems (R1CSes) has been improved in
various ways (e.g., added/generalized rules, added dense form of R1CSes, imported
@('primep') into the package).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Demos Library")

   (xdoc::p
    "See directory @('demos/include-raw-examples/') for examples demonstrating
     the use of @(tsee include-raw) and @(tsee partial-encapsulate).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "digits-any-base" "Digits Library"))

   (xdoc::p
    "Several theorems have been added.")

   (xdoc::p
    "The @(tsee defdigits) tool has been extended
     to generate additional theorems.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Evaluators Library (@('kestrel/evaluators/'))")

   (xdoc::p
     "The @('defevaluator+') tool has been improved in various ways, and
     a related tool (@('defevaluator-theorems')) has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "File IO Light Library (@('kestrel/file-io-light/'))")

   (xdoc::p
     "Various rules have been added/improved (e.g., rules about @('princ$'),
@('prin1$'), @('open-output-channel'), and @('open-output-channel!')), and
library organization has been improved.  New books have been added (e.g., about
@('close-input-channel'), @('close-output-channel'), @('typed-io-listp'),
@('print-object$-fn'), and @('newline').  Functions
@('read-objects-from-file-with-pkg'), @('read-file-into-line-list'), and
@('read-file-into-line-list-no-error') have been added, and
@('channel-headerp') has been removed (now built-in).  Function
@('read-objects-from-channel-aux') has been simplified.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "fty" "Fixtype Library"))

   (xdoc::p
    "In the library of "
    (xdoc::seetopic "fty::defresult" "result types")
    ", some names have been improved.")

   (xdoc::p
    "A fixtype @(tsee pos-set) for sets of positive integers has been added,
     along with some operations on these sets.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Helpers Library (@('kestrel/helpers/'))")

   (xdoc::p
     "The Helpers Library has been significantly improved.")

   (xdoc::p
     "A new Proof Advice tool has been added to help create and repair ACL2
      proofs.  The tool can get proof help over the web, from machine
      learning models running on servers.  It also applies some proof search
      heuristics.  Tools have also added to experimentally evaluate how well
      the Proof Advice tool performs.")

   (xdoc::p
     "A new tool, repair-book, has been added to repair failed ACL2 proofs based on
    information previously saved during successful proofs.")

   (xdoc::p
     "The improve-book tool has been improved.  It has also been used to
      improve various other books and libraries.")

   (xdoc::p
     "A new utility, speed-up-book, has been added.  It attempts to speed
      up a given book in various ways.  It has been used to speed up the
      certification of various other books and libraries.")

   (xdoc::p
     "An ACL2 Linter tool was improved and moved to this library.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Hypertext Client Library (@('kestrel/htclient/'))")

   (xdoc::p
     "A lightweight variant of HTTP post has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "JSON Parser (@('kestrel/json-parser/'))")

   (xdoc::p
     "The parser now uses more tail recursion.  Function
@('parse-string-as-json') and macro @('defconst-from-json-file') have been
added.  Some rules and tests have been added/improved, proofs have been sped
up, and library organization has been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "JVM Models (@('models/jvm/'))")

   (xdoc::p
    "A few new example proof files were added to
     @('models/jvm/guard-verified-m1/m1.lisp') to illustrate reasoning about
     non-terminating programs.  These files were already included in the
     unguarded version of @('m1') on the directory @('models/jvm/m1/m1.lisp')
     so no new proof techniques are demonstrated.")

   (xdoc::p
    "A new subdirectory, @('models/jvm/m2/'), was added.  @('M2') is like
     @('m1') but also formalizes versions of the JVM's @('invokevirtual'),
     @('invokestatic'), @('return'), and the instructions for allocating and
     manipulating Objects.  No claim is made that @('m2') is exactly compliant
     with the JVM spec, but the model does show a way to model subroutine call
     and object manipulation (with inheritance).  The directory also includes
     example proofs of programs involving these features.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "JVM Model (Kestrel) (@('kestrel/jvm/'))")

   (xdoc::p
     "Various small improvements and fixes were made.  The @('load-class-XXX')
utilities were renamed to @('read-class-XXX'). Error reporting in the class file
parser was improved.  Support for reading code directly from @('.jar') files
was added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "kestrel-utilities" "Kestrel Utilities Library"))

   (xdoc::p
    "Added utility @(tsee show-books), which returns a tree representing the
     @(see books) included in the current ACL2 session.")

   (xdoc::p
    "The utility @(tsee checkpoint-list) and related utilities now show
     top-level checkpoints even in the case of reverting to prove the original
     goal by induction, and label them accordingly.")

   (xdoc::p
     "Various new utilities have been added, including
      @('most-recent-failed-theorem-goal'), @('translatable-term-listp'),
      @('dir-of-path'), @('all-included-books'), @('defthms-in-world'),
      @('extend-pathnames$'), @('sys-call-event'), @('split-path'),
      @('reduce-print-level'), @('pack-in-package'), @('eval-tests'),
      @('setenv$-event'), @('prove$-nice-trying-hints'),
      @('prove$-nice-with-time-and-steps'), @('last-prover-steps$'),
      @('merge-sort-string<'), and utilities for parsing strings.")

   (xdoc::p
     "New data structures have been added, including @('fast-alist-set') (an
      efficient implementation of sets using fast-alists) and
      @('array-stobj') (a stobj containing a single array, of elements of any
      type)")

   (xdoc::p
     "New books on have been created about @('read-acl2-oracle'),
      @('update-acl2-oracle'), @('invariant-risk'), @('getenv$'),
      @('get-serialize-character'), @('plist-worldp'), @('char-code'), widening
      margins, @('strip-cadrs'), @('>=-len'), @('our-digit-char-p'),
      @('read-run-time'), @('get-cpu-time'), @('get-real-time'), @('put-global')
      and @('get-global'), @('ppr2'), @('doublet-listp'), and @('add-prefix') and
      @('add-prefix-to-fn').")

   (xdoc::p
     "Various rules have been added (e.g., about @('world'), @('state'), channels,
      @('assoc-keyword') setting margins, @('coerce'), non-trivial-bindings,
      @('map-symbol-name'), @('merge-sort-symbol<'), and @('acl2-count')).")

   (xdoc::p
  "Library organization has been improved (e.g., splitting out material on
  @('byte-array-stobj') and @('unquote-list') into new books.  Also, more tests
  have been added.")

   (xdoc::p
  "Various improvement have been made, including to @('prove$-nice') and
  @('prove$+'), the declare-handling utilities, @('defxdoc-for-macro'),
  @('ubi'), the utilities dealing with temporary directories, and to material
  about conjuncts/disjuncts, @('acl2-count'), @('my-get-event') (add support
  for @('defmacro') and @('deftheory')), @('print-to-hundredths') (support
  negative values), and @('ld-history').")

   (xdoc::p
  "The utility @('defopeners-mut-rec') has been deprecated (just use
  @('defopeners')).")

   (xdoc::p
  "The utility @('archive-topics-for-books-tree') has a new option,
@(':include-defxdoc-raw-topicsp').")

   (xdoc::p
  "The @('defmergesort') utility has been improved (@(':extra-theorems') option),
   and the first two arguments of @('defmergesort') have been swapped (putting
   the name of the sorting function, not the merging function, first).")

   (xdoc::p
  "New utilities @('shuffle-array-stobj'), @('shuffle-array-stobj2'),
  @('shuffle-list'), and @('shuffle-list2') were added.  These use a
  Fisher-Yates shuffle.")

   (xdoc::p
  "The @('defstobj+') utility has been improved.  It generates more
   theorems (e.g., about hash-table fields, although these are still not fully
   supported) and puts in better hints.  More tests have been added.")

   (xdoc::p
  "The utility @('make-var-name-range') has been renamed to
  @('make-var-names-from').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Lists Light Library (@('kestrel/lists-light/'))")

   (xdoc::p
  "Various rules about list functions have been added or collected (e.g., rules
  about @('union-equal') and @('remove-equal')). Various books have been
  added (e.g., about @('position-equal-ac') and @('position-equal')).  Various
  list utilities have been added (e.g., @('filter-non-members') and
  @('union-equal-alt') (which keeps earlier duplicates)).  Library organization has been
  improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Meta-reasoning Library (@('kestrel/meta/'))")

   (xdoc::p
     "Some experiments have been added verifying rewriter-like tools using :meta-extract.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Number Theory Library")

   (xdoc::p
    "The library @('projects/quadratic-reciprocity/'), which was originally
     dedicated to a proof of the theorem of that name, is being extended with
     a variety of number-theoretic results.  Therefore, the path to the
     directory has been changed to @('projects/numbers/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Number Theory Library (Kestrel) (@('kestrel/number-theory/'))")

   (xdoc::p
     "Some new symbols have been imported into the @('PRIMES') package, notably @('dm::primep').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "obag::obags" "Ordered Bags (Obags) Library"))

   (xdoc::p
    "Renamed @('obag::empty') to @(tsee obag::emptyp).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "omap::omaps" "Ordered Maps (Omaps) Library"))

   (xdoc::p
    "This library have been moved
     from @('[books]/kestrel/utilities/omaps/')
     to @('[books]/std/omaps/').
     So omaps are now part of the Std library,
     as the Std/omaps sub-library.")

   (xdoc::p
    "Added some theorems.")

   (xdoc::p
    "Disabled some rules.")

   (xdoc::p
    "Improved documentation and organization.")

   (xdoc::p
    "Renamed @('omap::empty') to @(tsee omap::emptyp).")

   (xdoc::p
    "Renamed @('omap::in') to @(tsee omap::assoc).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "pfcs::pfcs"
                             "PFCS (Prime Field Constraint System) Library"))

   (xdoc::p
    "The library has been moved
     from @('[books]/kestrel/crypto/pfcs')
     to @('[books]/projects/pfcs').")

   (xdoc::p
    "A concrete syntax for PFCSes, in the form of an ABNF grammar,
     has been defined.")

   (xdoc::p
    "The abstract syntax has been improved
     by using strings instead of symbols
     for names of relations and variables.
     This is more consistent with the concrete syntax.")

   (xdoc::p
    "Convenience constructors for the abstract syntax have been added.")

   (xdoc::p
    "Utilities have been added to build indexed names,
     useful for defining families of PFCS gadgets.
     The utilities are accompanied by theorems,
     useful to prove certain properties about the gadget families.")

   (xdoc::p
    "The formal notion of system (in the PFCS sense) has been improved,
     to be more in line with the general notion of constraint system.")

   (xdoc::p
    "Some arguments of semantic functions
     have been put into a more natural order.")

   (xdoc::p
    "Some theorems have been added and other theorems have been improved.")

   (xdoc::p
    "The documentation has been extended and improved.")

   (xdoc::p
    "A translator from R1CSes to PFCSes has been added,
     along with a checker for PFCSes that are in the R1CS subset,
     and along with a notion of structured R1CSes.")

   (xdoc::p
    "General rules have been added to support reasoning about PFCSes
     in a compositional way,
     and without having to deal explicitly with the proof trees
     used to define the PFCS semantics.
     See @(see pfcs::proof-support) for details.")

   (xdoc::p
    "A proof-generating lifter from deeply to shallowly embedded PFCSes
     has been added,
     so that one can more easily reason about the shallowly embedded form
     and mechanically transfer the reasoning to the deeply embedded form.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Prime Fields Library (@('kestrel/prime-fields/'))")

   (xdoc::p
     "Some new symbols have been imported into the @('PFIELD') package, notably
     @('dm::primep').  Code has been simplified and rules have been
     added/improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "rtl::rtl" "RTL Library"))

   (xdoc::p
     "Some proofs have been significantly sped up.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Sequences Library (@('kestrel/sequences/'))")

   (xdoc::p
     "The tools @('defforall') and @('defforall-simple') have been improved to put
    generated names in the same package as the main function.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/basic" "Standard Basic Library"))

   (xdoc::p
    "The Std/basic books extensions in @('[books]/kestrel/std/basic')
     have been integrated into @('[books]/std/basic').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/io" "Standard IO Library"))

   (xdoc::p
     "A lightweight version of @('read-string'), @('read-string-light'), was added.")

   (xdoc::p
     "Some @('file-measure') proofs were greatly sped up.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;


   (xdoc::h4 (xdoc::seetopic "std/lists" "Standard Lists Library"))

   (xdoc::p
    "The @(see std::deflist) utility now adds @('-compound-recognizer') to some
    rule names, to avoid name clashes.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/io" "Standard IO Library"))

   (xdoc::p
    "@(tsee Read-string) and @('read-string-light-fn') now take a required package
     argument, which can be @('nil') to represent the @(see current-package),
     thus providing the previous behavior.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/strings" "Standard Strings Library"))

   (xdoc::p
    "The Std/strings books extensions in @('[books]/kestrel/std/strings')
     have been integrated into @('[books]/std/strings').")

   (xdoc::p
    "The recognizers of digit characters in various bases
     have been renamed to have the suffix @('-list*p'),
     because they are loose list recognizers.
     New recognizers have been added with suffix @('-listp')
     for true lists of such digit characters.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/system" "Standard System Library"))

   (xdoc::p
    "The Std/system books extensions in @('[books]/kestrel/std/system')
     have been integrated into @('[books]/std/system').")

   (xdoc::p
    "A new utility @(tsee untranslate$) has been added,
     which is a logic-mode guard-verified version of @(tsee untranslate).
     See the documentation for details,
     including functional differences with @(tsee untranslate).")

   (xdoc::p
    "A new utility @(tsee genvar$) has been added,
     which is a logic-mode guard-verified version of @(tsee genvar).
     See the documentation for details,
     including functional differences with @(tsee genvar).")

   (xdoc::p
    "A new utility @(tsee one-way-unify$) has been added,
     which is a logic-mode guard-verified version
     of the built-in @('one-way-unify').
     See the documentation for details,
     including functional differences with @('one-way-unify').")

   (xdoc::p
    "A new utility @(tsee termination-theorem$) has been added,
     which is a logic-mode guard-verified version
     of the built-in @('termination-theorem').
     See the documentation for details,
     including functional differences with @('termination-theorem').")

   (xdoc::p
    "A new utility @(tsee guard-theorem-no-simplify) has been added,
     which is based on the built-in @(tsee guard-theorem)
     but does no simplification and does not take a state argument.
     See the documentation for details, and for why it may be useful.")

   (xdoc::p
    "A new utility @(tsee guard-theorem-no-simplify$) has been added,
     which is a logic-mode guard-verified version
     of the built-in @(tsee guard-theorem-no-simplify).
     See the documentation for details,
     including functional differences with @(tsee guard-theorem-no-simplify).")

   (xdoc::p
    "Theorems about the built-in @(tsee fsubcor-var) have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "set::std/osets" "Standard Osets Library"))

   (xdoc::p
    "The @('set::empty') function has been renamed to @(tsee set::emptyp).")

   (xdoc::p
    "A variant without backchain limit
     of the @(tsee set::double-containment) rule
     has been added, disabled by default.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/typed-alists"
                             "Standard Typed Alists Library"))

   (xdoc::p
    "Some theorems have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std::std/util" "Standard Utilities Library"))

   (xdoc::p
    "The Std/util books extensions in @('[books]/kestrel/std/util')
     have been integrated into @('[books]/std/util').")

   (xdoc::p
    "The "
    (xdoc::seetopic "patbind-er" "@('er') binder")
    " of @(tsee b*) has been extended with
     an option @(':iferr') to return an alternative value
     in the error triple in case of error.
     See the latest documentation for details.")

   (xdoc::p
    "New utilities for "
    (xdoc::seetopic "error-value-tuples" "error-value tuples")
    " have been added, to facilitate the
     generation, propagation, and catching of errors
     in statically strongly typed code that implements tools.")

   (xdoc::p
    "A new event macro @(tsee defirrelevant) has been added,
     which automates some of the boilerplate related to
     defining an irrelevant value of a given type
     (usable as a dummy value, but of appropriate type).
     Typically useful for irrelevant values of structured fixtypes.")

   (xdoc::p
    "The @(tsee defines) macro was extended to allow the @(':verify-guards
     :after-returns') option. As in @(tsee define), this option delays the
     guard proof until just after the @(tsee std::returns-specifiers).")

   (xdoc::p
     "The @(see std::defaggregate) utility has been improved to allow its calls to be local. Also,
     its proofs have been made more robust.")

   (xdoc::p
     "The @(see define) utility has been prevented from turning on error output if
    that output was already inhibited.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Strings Light Library (@('kestrel/strings-light/'))")

   (xdoc::p
     "New functions have been added, including @('strnthcdr'),
@('strip-suffix-from-string'), @('strip-suffix-from-strings'),
@('decimal-digit-to-char'), @('decimal-digit-to-string'),
@('string-starts-withp'), @('add-prefix-to-strings'), @('split-string-last')
@('strip-prefix-from-string'), @('strings-starting-with'), functions to parse
strings as decimal numbers, and functions to remove/collapse whitespace.  The
function @('string-ends-inp') has been renamed @('string-ends-withp').  A new
book about the function @('char') was added. Various rules have been
added/improved, and tests have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;


   (xdoc::h4 "Terms Light Library (@('kestrel/terms-light/'))")

   (xdoc::p
     "A variety of term-processing utilities have been added, improved, or
      collected.  These involve things like free variables, substitution,
      getting rid of various kinds of unnecessary lambdas or lambda
      bindings, etc.  Several of the utilities have had various properties
      proved, including that they preserve the meaning of terms, preserve
      various well-formedness properties of terms, do not introduce free
      variables, etc.  The function pre-simplify-term (previously called
      simplify-lambdas) combines several helpful simplifications. New books
      have been added about functions such as all-fnnames1, get-conjuncts,
      get-hyps-and-conc, etc.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Tools Library")

   (xdoc::p
    "The tool, @(tsee with-supporters), has been substantially enhanced.")

   (xdoc::p
    "The tool, @(tsee prove$), now treats hard errors as ordinary failures by
     default, just as for soft errors.  It also now suppresses @(see
     time-limit) and @(see theory-invariant) error printing as it does for
     @(see step-limit) error printing.")

   (xdoc::p
    "The @(see time-tracker) capability and &lsquo;@('Hons-Note')&rsquo;
     printing are now turned off by the @(tsee run-script) tool, to avoid
     output that differs from what is expected (say, due to running on a slow
     machine, or with many threads when few are available).")

   (xdoc::p
    "Tools @(tsee functions-after) and @(tsee macros-after) return names of
     functions and macros, respectively, that were introduced after a given
     name.")

   (xdoc::p
    "@(tsee Make-flag) now causes a user-friendly error when the formal
     parameters list is changed by an alternative definition specified by the
     @(':BODY') argument.")

   (xdoc::p
     "A new @('tools/top') book was created and included in the manual instead of
     individual tools.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Typed Lists Light Library (@('kestrel/typed-lists-light/'))")

   (xdoc::p
  "New books were added about @('subseq'), @('strcar'), @('strcdr'),
@('symbol-alist-listp'), @('symbol-term-alist-listp'), @('alist-listp'),
@('map-strip-cdrs'), and @('all-digit-charsp').  Various rules have been added,
as has the function (e.g., @('string-list-listp')).  Dependencies were reduced
and organization improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Unicode Light Library (@('kestrel/unicode-light/'))")

   (xdoc::p
     "New functions @('code-point-to-utf-8-bytes') and
@('code-point-to-utf-8-string') have been added.  Also, the relationship
between @('code-point-to-utf-8-bytes') and @('code-point-to-utf-8-chars') was
proved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Untranslated Terms Library (@('kestrel/untranslated-terms/'))")

   (xdoc::p
"Library organization has been improved (legacy utilities have been moved).  More
utilities on untranslated terms have been added, including ones to get conjuncts
and disjuncts and to collect free variables.  Support for @('let'),
@('mv-let'), @('b*'), @('case'), @('case-match'), and @('cond') has been
improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "x86isa::x86isa" "X86ISA Library"))

   (xdoc::p
    "Support has been added for the following VEX instructions:")
   (xdoc::ul
    (xdoc::li
     "SHL, SHRX, SARX")
    (xdoc::li
     "VMOVUPS")
    (xdoc::li
     "VZEROUPPER")
    (xdoc::li
     "VANDPD, VANDPS,
      VANDNPD, VANDNPS,
      VORPD, VORPS,
      VXORPD, VXORPS,
      VPAND,
      VPANDN,
      VPOR,
      VPXOR")
    (xdoc::li
     "VPADDB, VPADDW, VPADDD, VPADDQ (VEX versions)")
    (xdoc::li
     "VPSUBB, VPSUBW, VPSUBD, VPSUBQ (VEX versions)"))

   (xdoc::p
    "Support has been added for the following instructions:")
   (xdoc::ul
    (xdoc::li
     "MOVDQA")
    (xdoc::li
     "PADDB, PADDW, PADDD, PADDQ (SSE versions)")
    (xdoc::li
     "PSUBB, PSUBW, PSUBD, PSUBQ (SSE versions)")
    (xdoc::li
     "PSLLDQ, PSRLDQ (SSE versions)"))

   (xdoc::p
    "Some memory accessing functions for larger sizes have been added.")

   (xdoc::p
    "A number of improvements were made to the model in support of booting a
    slightly modified Linux kernel on it. These include various instruction
    bug fixes, a handful of new instructions, a translation lookaside buffer
    (TLB), and support for exception/interrupt handling, a timer peripheral,
    and a TTY peripheral. Additionally, there is a new validation mechanism
    that uses co-simulation with a virtual machine running in KVM to find bugs
    in the model. All these changes, along with instructions on how to boot
    Linux on the model are documented in the @(tsee x86isa::x86isa)
    documentation.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "X86 Library (Kestrel) (@('kestrel/x86/'))")

   (xdoc::p
     "A large number of changes have been made to this library, including adding,
     improving, and organizing many rules supporting Axe's symbolic execution
     of x86 code, especially in 64-bit mode.  These include rules about flags,
     branch conditions, reading and writing to memory, and floating-point
     computations.  Also added/improved were rules for introducing alternate
     definitions and normal forms, for the purposes of readability,
     compatibility with Axe, or more efficient or more predictable symbolic
     execution.")

   (xdoc::p
     "Utilities for generating assumptions for symbolic execution were also
     improved.")

   (xdoc::p
     "A great many additions to the @('X') package were made.")

   (xdoc::p
     "Improvements were made to the ELF parser and related tools, and a new
      tool, @('elf-info'), was added to print information about ELF files.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "xdoc::xdoc" "XDOC Library"))

   (xdoc::p
    "There is now XDOC support for Greek letters and more mathematical
     symbols.  See @(see xdoc::entities).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "ZCash Library (@('kestrel/zcash/'))")

   (xdoc::p
     "A @(':var-ordering') option has been added to @('verify-zcash-r1cs'), and
@('primep') has been imported into the package.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Documentation")

   (xdoc::p
     "Doc topics @(see builtin-defthms) and @(see builtin-defaxioms) have been
added.")

   (xdoc::p
     "A new doc topic, @(see 100-theorems), was added to collect ACL2 proofs of
theorems from the Formalizing 100 Theorems project.  Several proofs of
additional theorems from the list have also been added by the ACL2 community.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Licensing Changes")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Build System Updates")

   (xdoc::p
    "Support for &lsquo;@('make')&rsquo; variable @('ACL2_COMP') has been
     removed.  This variable was used for automating the creation of compiled
     files for @(see books), for host Lisps other than the one that was used
     when certifying the books.  The @(tsee include-book) keyword value
     @(':load-compiled-file :comp') may still be used with an individual book
     for this purpose.")

   (xdoc::p
     "A new @(see build::cert_param), @('non-acl2p'), has been added.  It can be used
     to exclude books from ACL2(p) builds.")

   (xdoc::p
     "The @(see build::cert.pl) tool now checks the @('FAILURE_LINES') environment
     variable. This can be used to override the number of lines printed for a
     failed (or interrupted) certification (which is 300, by default).  These
     lines come from the @('cert.out') file.")

   (xdoc::p
     "The Makefile and scripts used by the Jenkins continuous integration system
were improved (especially comments and printing).  The CPU load is now limited
to the value of the @('BOOK_PARALLELISM_LEVEL') variable.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Testing")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Miscellaneous")

   (xdoc::p
    "The utilities @(tsee install-not-normalized) and @(tsee
     install-not-normalized-event) have been tweaked to use the so-called
     <i>unnormalized</i> body, which can avoid errors for functions that call
     @(tsee wormhole-eval).")

   (xdoc::p
    "The utilities @(tsee er-soft-logic) and @(tsee er-soft+) are unchanged.
     But one might consider avoiding those two utilities now that @('(er soft
     ...)') may be used in @(':')@(tsee logic) mode (however, at the cost of
     generating @(see guard) proof obligations).")

   (xdoc::p
    "The book @('system/top.lisp') has changed, the main effect being that
     although it still includes the book @('fmx-cw') in that directory, that
     book has changed significantly.  The lemmas formerly in @('fmx-cw') are
     now in a new book, @('fmx-cw-support'), which is not included in
     @('system/top.lisp').")

   (xdoc::p
    "The behavior of function @('computed-hint-rewrite') in @(see
     community-book) @('books/misc/computed-hint-rewrite.lisp') has been
     tweaked to be properly in sync with that of source function
     @('simplify-clause').")

   (xdoc::p
    "For textual rendering of documentation, added blank lines between list
     items within @('<ul>..</ul>') or @('<ol>..</ol>').  This affects both
     @(see documentation) displays at the terminal with the @(':')@(tsee doc)
     command as well as displays in the @(see acl2-doc) browser.")

   (xdoc::p
    "The SEO optimized copy of the web based XDOC manual has been updated to
     take the `xkey` corresponding to the current page as a query parameter
     instead of part of the path. This allows all the pages to be ratelimited
     as a single page by `mod_evasive`.")

   (xdoc::p "Several developments have been put into more appropriate packages,
including @('projects/numbers'), @('projects/curve25519'), @('projects/shnf'),
and @('workshops/2022/russinoff-groups') (now all in the DM package),
@('workshops/2022/russinoff-calendar') (now in the ACL2 package), and some
utilities from @('rtl') (now in the ACL2 package).")

   ))

(defxdoc note-8-5-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in (xdoc::h3 ...)
; (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  (xdoc::h4 "Your Library Title")
;  (xdoc::p "Details go here.")

; Please put the h4's in alphabetical order, each preceded by 40 semicolons.
; You can also use (xdoc::h5 ...) under each h4, e.g. for sub-libraries:
; There is no need to order the h5's alphabetically,
; but please precede each h5 by 20 semicolons.
; If you are stuck, see the entries about other libraries.

  :parents (note-8-5 release-notes-books)

  :short "Release notes for the ACL2 Community Books for ACL2 8.5"

  :long

  (xdoc::topstring

   (xdoc::p
    "The following is a brief summary of
     changes made to the @(see community-books)
     between the releases of ACL2 8.4 and 8.5.")

   (xdoc::p
    "See also @(see note-8-5) for the changes made to ACL2 itself.
     For additional details,
     you may also see the raw "
    (xdoc::ahref "https://github.com/acl2/acl2/commits/master" "commit log")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "New Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Algebra")

   (xdoc::p "A new library for abstract algebra has been started
    (@('kestrel/algebra/')).  It contains a formalization of
    groups, including proofs of a few very simple properties in a
    calculational style.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Big Data Library")

   (xdoc::p "A preliminary new library (@('kestrel/big-data/')) has
been started for analyzing the ACL2 Community Books as an object of scientific
study.  Currently the focus is just on identifying name clashes, so that
packages, functions, and theorems can be given unambiguous identifiers.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Clause Processors Library")

   (xdoc::p "A new library (@('kestrel/clause-processors/')) includes
several @(tsee clause-processor)s (substitute, flatten literals, perform a
simple subsumption), many of which are verified.  These are intended as
building blocks for building more complex @('clause-processors').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Evaluators Library")

   (xdoc::p "A new library (@('kestrel/evaluators/')) collects some
   simple evaluators for verifying @(tsee clause-processor)s and @(tsee
   meta-functions).")

   (xdoc::p "A new tool, @('defevaluator+'), improves open @(tsee
   defevaluator) (better defaults, more and better theorems, support for
   lifting results to richer evaluators).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Proof Helpers Library")

   (xdoc::p "A new library (@('kestrel/helpers/')) had been added for
   help developing books, including very preliminary tools to find hints, prove
   return type theorems, and improve existing books.")

   (xdoc::p "A new utility has been added for processing dependency
             information.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Syntheto")

   (xdoc::p
    "Syntheto is a surface language for ACL2 and APT,
     aimed at a wider range of users than typical ACL2 and APT experts.
     Our implementation of Syntheto consists of
     a front-end (in a separate repository)
     and a back-end (in @('kestrel/syntheto/')).
     See the Syntheto documentation in @('kestrel/syntheto/')
     for details.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Changes to Existing Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "abnf::abnf" "ABNF Library"))

   (xdoc::p
    "Some preliminary parsing generation tools have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "ACL2 Arrays Library (@('kestrel/acl2-arrays/'))")

   (xdoc::p
    "Def-typed-acl2-array now generates additional rules.")

   (xdoc::p "Other rules have been added/improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Alists Light Library (@('kestrel/alists-light/'))")

   (xdoc::p
    "Rules have been added and improved.")

   (xdoc::p "A book about rassoc-equal has been started.")

   (xdoc::p "Modularity has been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "@(tsee Apply$) and @(tsee loop$) libraries")

   (xdoc::p
    "@('projects/apply/') has changed significantly.  In previous
     versions of ACL2 there was one user-level book on that directory,
     @('top.lisp').")

   (xdoc::p
    "Now there are three: @('apply.lisp'), @('loop.lisp'), and @('top.lisp').
     The first is most appropriate if you are using @('apply$') but not
     @('loop$').  The second is most appropriate if you are using @('loop$').
     Since @('loop$') uses @('apply$'), the second book includes the first.
     The new @('top.lisp') includes both @('apply.lisp') and @('loop.lisp') and
     thus is equivalent to @('loop.lisp').")

   (xdoc::p
    "The old @('top.lisp') included many books that were not explicitly
     concerned with @('apply$') or @('loop$'), including")

   (xdoc::p
    "@('ordinals/lexicographic-ordering-without-arithmetic.lisp'),<br/>
     @('sorting/perm.lisp'),<br/>
     @('sorting/term-ordered-perms.lisp'),<br/>
     @('sorting/convert-perm-to-how-many.lisp'), and<br/>
     @('sorting/merge-sort-term-order.lisp').")

   (xdoc::p
    "Furthermore, these books were included non-locally so that their rules
     were added when @('top.lisp') was included.  Now they are local to
     @('top.lisp') and @('loop.lisp').  This means that user books dependent on
     the old @('top.lisp') might mention or depend on rules that are no longer
     available when the new @('top.lisp') is included.")

   (xdoc::p
    "Finally, the new @('loop.lisp') defines three theory constants that may be
     of use.  See the comment in @('loop.lisp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "apt::apt" "APT Library"))

   (xdoc::p
    "A new transformation, @('copy-function'), has been added to serve as a
    model for creating new transformations (it transforms a function without
    really changing anything except function names).")

   (xdoc::p
    "A new transformation, @('drop-irrelevant-params'), has been added for
    dropping unused parameters from functions.  Parameters can become unused
    due to the application of other transformations.")

   (xdoc::p
    "A new transformation, @('finite-difference'), has been added for
    incrementalization (efficiently maintaining some value that depends on other
    values as those values change).")

   (xdoc::p
    "A new transformation, @('rename-calls'), has been added to rename called
    functions (this is still somewhat in-progress)")

   (xdoc::p
    "A new transformation, @('rename-params'), has been added for
    renaming parameters of functions.")

   (xdoc::p
    "A new transformation, @('wrap-output'), has been added for applying a
    wrapper computation to every if-branch of a function (e.g., to change its
    return type).")

   (xdoc::p
    "The @(tsee apt::simplify) transformation now does a better job of
     preserving @(tsee mbt) calls.")

   (xdoc::p
    "The @(tsee apt::restrict) transformation
     now accepts @(':guard') as a special value for its @('restriction') input,
     to specify the guard of the target function.")

   (xdoc::p
    "The @(tsee apt::isodata) transformation
     now generates new-to-old and old-to-new theorems
     of a more general and useful form.")

   (xdoc::p
    "Small improvements have been made to @('deftransformation'), a tool for
    generating transformations.")

   (xdoc::p
    "A new utility, @('def-equality-transformation'), has been added for easily
    creating simple APT transformations that make equality-preserving changes
    to functions.")

   (xdoc::p
    "A new utility, @('verify-guards-for-defun'), has been added that uses a
    @(tsee clause-processor) to greatly speed up guard proofs (by 50,000x on
    one example).")

   (xdoc::p
    "Other improvements have been made to supporting utilities and to make proofs
    more robust.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arithmetic Library (@('arithmetic/'))")

   (xdoc::p
    "The amount of extra material included along with arithmetic books has been
    reduced.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arithmetic-light Library (@('kestrel/arithmetic-light/'))")

   (xdoc::p
    "Many new rules have been added, and many rules have been improved.")

   (xdoc::p
    "A new book on @(tsee evenp) has been added.")

   (xdoc::p
    "The guard of the function @('lg') has been strengthened to exclude 0.")

   (xdoc::p
    "A new book, @('log2.lisp'), on base-2 logarithms has been added.  This deals
    with taking the (floor of) the base 2 logarithm of any positive rational.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "axe" "Axe"))

   (xdoc::p "Many improvements, optimizations, additions, and fixes have been made to Axe.")

   (xdoc::p "In the Tactic Prover, before @(tsee STP) is called, rewriting is
   done to replace constructs unhandled by either STP or the translation to
   STP (for example, shift operations).  Also, the tactic
   @(':rewrite-with-precise-contexts') has been added.")

   (xdoc::p "Various rule lists used by Axe have been improved.")

   (xdoc::p "Handling of assumptions and @('if')s has been optimized.")

   (xdoc::p "New options (controlling XOR handling, memoization, and hit
   counting) have been added to some tools.")

   (xdoc::p "Boolean reasoning has been improved.")

   (xdoc::p "The generated rewriters have been improved (better handling of
   @('boolif') and @('bvif'), using @(tsee stobj)s more, optional XOR
   normalization, more auto-generated functions).")

   (xdoc::p "Rewriting of calls of @('not') has been improved: Now the argument
   is looked up in the @('node-replacement-array') to see whether it is
   non-@('nil').  Several additional tests now work.")

   (xdoc::p "A new tool, @('def-simplified-dag'), has been added.")

   (xdoc::p "Debugging of failed proofs has been improved.")

   (xdoc::p "Pruning has been improved.")

   (xdoc::p "Counterexample handling has been improved (check that values have
   the expected types, allow an error to be returned when fixing up a
   counterexample, show that the node numbers in a counterexample are
   bounded).")

   (xdoc::p "Dependence on non-lightweight libraries has been reduced.")

   (xdoc::p "Some runtime checks have been dropped, after proving they never fail.")

   (xdoc::p "More tests have been added.")

   (xdoc::p "Test case creation has been improved.")

   (xdoc::p "The events generated by some tools are now @(tsee local) by
   default (prevents storing huge DAGs in @('.cert') files).")

   (xdoc::p "Printing, documentation, memoization, and the Axe Evaluators have
   been improved.")

   (xdoc::p "@('Unroll-spec-basic') can now often automatically determine all
   functions that need to be opened/unrolled.")

   (xdoc::p "Dependence on @(tsee skip-proofs) has been reduced (more code in
   @(':logic') mode and guard-verified).")

   (xdoc::p "Some @(tsee invariant-risk) is now avoided.")

   (xdoc::p "Generated Axe provers now support @(':use') hints.")

   (xdoc::p "A new code query tool can determine whether terms (over
   bit-vectors and arrays) are satisfiable and produce satisfying instances.")

   (xdoc::p "The Axe Equivalence Checker has been added.")

   (xdoc::p "A tool to unroll a function by a constant factor has been added.")

   (xdoc::p "An alternative implementation of the Axe Rewriter has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Axe JVM toolkit (@('kestrel/axe/jvm/'))")

   (xdoc::p "The lifters / unrollers have been improved in various ways.
Method signatures and output types are now inferred.  Results of lifting are
made @(tsee local) by default, to keep certificates small.  XORs are no longer
normalized by default.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Axe x86 toolkit (@('kestrel/axe/x86/'))")

   (xdoc::p "A very preliminary lifter for simple x86 code with loops has been
   added.")

   (xdoc::p "Additional options (e.g., for pruning branches) have been added to
   the x86 unroller.")

   (xdoc::p "An Axe proof of an x86 binary population-count program has been
   added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "bitcoin::bitcoin" "Bitcoin Library"))

   (xdoc::p
    "Executable specifications of Bech32 and Bech32 address encoding
     have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Booleans Library (@('kestrel/booleans/'))")

   (xdoc::p "Rules have been added and library organization has been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "BV Library (@('kestrel/bv/'))")

   (xdoc::p "Definitions have been simplified.")

   (xdoc::p "Many rules have been added, improved, simplified, or renamed.")

   (xdoc::p "Library organization has been improved and dependencies reduced.")

   (xdoc::p "Rules for splitting shifts into cases have been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "BV Lists Library (@('kestrel/bv-lists/'))")

   (xdoc::p "New rules have been added, and the library's organization has been
   improved.")

   (xdoc::p "Material on bit-vector packing has been added.")

   (xdoc::p "New @('bv-array') conversion utilities have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "c::c" "C Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c::atc" "ATC, the C Code Generator for ACL2"))

   (xdoc::p
    "ATC has been extended to cover a larger subset of C.
     See the user documentation of ATC for more details.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "crypto::cryptography" "Cryptography Library"))

   (xdoc::p "A formal specification of the Salsa20 hash function has been
   added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "ecurve::elliptic-curves"
                             "Elliptic Curve Library"))

   (xdoc::p
    "Several theorems have been added.")

   (xdoc::p
    "A refinement of pfield-squarep has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "event-macros" "Event Macros Library"))

   (xdoc::p
    "The @(tsee make-event-terse) utility has been extended
     to handle the recently added new kind of ACL2 comment output.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "file-io-light" "File-Io-Light Library"))

   (xdoc::p "Various simplifications have been made, including removing checks
   for bad channels (after proving that they cannot occur).")

   (xdoc::p "Rules have been added or improved dealing with @('read-object'),
   channels, @('print-object$'), @('read-char$'), etc.")

   (xdoc::p "Utilities have been added to read objects from a file (using
   guard-verified @(':logic') mode code) and to read a file into a @('stobj')
   array of characters.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "fty" "Fixtype Definition Library"))

   (xdoc::p
    "A new macro @(tsee fty::defresult) has been added
     to define flat unions of a fixtype of errors
     with any fixtype that is disjoint from those errors.
     This is accompanied by @(tsee b*) binders to check and propagate errors.")

   (xdoc::p
    "Several fixtypes have been added, under @('kestrel/fty/').")

   (xdoc::p "Consing has been reduced in recognizers for @('defprod'), etc.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "isar::isar" "Isar Library"))

   (xdoc::p
    "This library has undergone some improvements.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "java::java" "Java Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "java::atj"
                             "ATJ, the Java Code Generator for ACL2"))

   (xdoc::p
    "An option has been added to check that
     no AIJ types are referenced by the generated Java code,
     i.e. that the generated Java code exclusively manipulates
     Java primitive values and arrays.
     If that is the case, the environment class is not generated,
     and the main class is much smaller than without this option.")

   (xdoc::p
    "If a Java package name is specified,
     the generated Java code is saved in a subdirectory of the output directory
     that corresponds to the typical Java convention.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "JVM Model (@('kestrel/jvm/'))")

   (xdoc::p "The formalization of class tables has been improved.")

   (xdoc::p "The modify macro has been redone (for clarity and better checking).")

   (xdoc::p "Work has been done to standardize normal forms and enforce abstractions better.")

   (xdoc::p "New rules have been added and duplicate rules removed.")

   (xdoc::p "Organization has been improved.")

   (xdoc::p "More functions are now in the JVM package.")

   (xdoc::p "The computation of default values of floats and doubles has been simplified.")

   (xdoc::p "The handling of LDC and related instructions in .class file has been improved.  Now all of the constants are tagged, so we no longer require floats to be represented differently than ints.")

   (xdoc::p "Work has been started to define an accurate floating point model to support the JVM model (still in progress).  This formalizes notions of representable numbers, floating point data (including encoding and decoding of bit-vectors), normal and subnormal numbers, infinities, NaNs, and floating point comparisons.  Some proofs connect these notions to similar notions in the RTL library.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "kestrel-utilities" "Kestrel Utilities Library"))

   (xdoc::p
    "Special handling of @(tsee mbt) by @(tsee directed-untranslate) has been
     removed, as it is no longer necessary or appropriate because of the change
     to the @(tsee apt::simplify) transformation for @(tsee mbt) noted above.")

   (xdoc::p
    "The new utilities @(tsee checkpoint-list) and @(tsee
     checkpoint-list-pretty) and related (perhaps less useful) new utilities
     @(tsee checkpoint-info-list) and @(tsee show-checkpoint-list) provide
     programmatic interfaces to key checkpoint information.")

   (xdoc::p
    "The new utility @(tsee book-runes-alist) returns an alist associating book
     full pathnames with a list of the @(see rune)s introduced .")

   (xdoc::p "New or improved rules deal with @('explode-nonnegative-integer'),
@('explode-atom'), @('state'), channels, @('world')s,
@('intern-in-package-of-symbol'), fresh names, supporting functions, constant
names, @('nat-to-string') and @('binary-pack').")

   (xdoc::p "Printing done by @('submit-event') has been improved.")

   (xdoc::p "A new utility, @('defstobj+'), is a drop-in replacement for
@('defstobj') that disables the @('stobj')-related functions and proves many
rules about them, such as read-over-write properties.  Currently only scalar
and array fields are supported.")

   (xdoc::p "A new tool, @('with-local-stobjs'), extends @(tsee
with-local-stobj) to support multiple @('stobj')s.")

   (xdoc::p "Utilities for making lists of symbols have been added.")

   (xdoc::p "Organization has been improved and dependencies reduced.")

   (xdoc::p "New books have been added about @('assoc-keyword'),
@('theory-invariant')s, @('chk-length-and-keys'), @('member-symbol-name'),
arities, negation, @('logic-termp'), messages, hints, reconstructing macro
calls, @('defun') and @('mutual-recursion') forms, macro arguments,
@('explode-nonnegative-integer'), @('intern-in-package-of-symbol'), and
@('digit-to-char').")

   (xdoc::p "@('Defopeners') has been improved.")

   (xdoc::p "Utilities have been added or improved about @(':program') mode,
@(tsee prove$), @('declare')s, @('ignore')s, translation (tolerating ignored
variables), @('table')s, symbol creation, @('disjoin'), @('defmacrodoc'), and
verifying guards.")

   (xdoc::p "A new tool, @('defcalculation'), has been added to support proofs
that chain together equalities.")

   (xdoc::p "A draft tool, @('specialize-calls-in-theorems'), to specialize
theorems has been added.")

   (xdoc::p "The new utility @('book-of-event') has been added, to determine
which book introduced a name.")

   (xdoc::p "@('My-make-flag') has been improved (use unnormalized bodies,
speed up some proofs by 100x using a custom @(tsee clause-processor)).")

   (xdoc::p "The utility @('directed-untranslate$') has been added.")

   (xdoc::p "Utilities have been added for manipulating conjuncts and disjuncts.")

   (xdoc::p "The utility @('add-not-normalized-suffixes') has been added.")

   (xdoc::p "The Linter has been improved (to look for contradictory guards, to
look for hypotheses that are unneeded or stronger than necessary, and to
suggest generalizations).  Various issues found by the Linter in Community
Books have been fixed.")

   (xdoc::p "The :@(tsee ubi) tool has been improved.  It now sees through
@('with-output') wrappers on commands.  It also no longer considers @('xdoc')
to be a keeper command.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Kestrel x86 Library (@('kestrel/x86/'))")

   (xdoc::p "Rules have been added, improved, and given better names.")

   (xdoc::p "Error messages in the Mach-O parser have been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Lists Light Library (@('kestrel/lists-light/'))")

   (xdoc::p "New books have been added about @('make-list-ac'), @('resize-list'), functions that treat lists like sets, and @('replace-item').")

   (xdoc::p "Many rules have been added and improved.")

   (xdoc::p "Library organization has been improved.")

   (xdoc::p "@('Perm') now has @('true-listp') guards and calls more standard sub-functions.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "number-theory" "Number Theory Library"))

   (xdoc::p "Dependencies have been reduced to avoid name clashes.")

   (xdoc::p "@('Primep') is now disabled.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "pfield::prime-fields" "Prime Fields Library"))

   (xdoc::p "Rules have been added, improved, and renamed.")

   (xdoc::p "The behavior of the inversion function on 0 has been changed.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "pfcs::pfcs"
                             "PFCS (Prime Field Constraint System) Library"))

   (xdoc::p
    "This library has undergone several improvements,
     including the addition of some initial support
     for verifying properties of PFCS instances.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "quicklisp" "Quicklisp Library"))

   (xdoc::p
    "The @(see quicklisp) library is now ignored for regressions of ACL2 built
     on LispWorks, due to an asdf version incompatibility with the asdf.lisp
     provided by LispWorks Version 8.0.  That problem may become a problem for
     future versions of other host Lisps, as they too update their asdf
     versions.  Perhaps this will be fixed by someone in the ACL2 community;
     see GitHub Issue #1332.")

   (xdoc::p
    "The quicklisp libraries have been updated to recent versions (as of
     7/7/2022; previous versions were as of 2020).  This fixes library version
     errors with Mac OS X on M1 machines and with recent versions of
     Ubuntu (e.g., 22.04).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Random Library (@('kestrel/random/'))")

   (xdoc::p "Improvements have been made to @(':forward-chaining') rules.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "r1cs::r1cs" "R1CS Library"))

   (xdoc::p "@('verify-r1cs') and related tools now support :use hints.")

   (xdoc::p "A verified NAND gadget generator has been added.")

   (xdoc::p "A verified range-check gadget generator has been added.")

   (xdoc::p "Documentation has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Sequences Library (@('kestrel/sequences/'))")

   (xdoc::p "@('Defforall') has been improved, including reducing the number of
   included books from 42 to 27.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/basic" "Standard Basic Library"))

   (xdoc::p
    "A fixer @(tsee maybe-string-fix) for @(tsee maybe-stringp)
     has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/strings" "Standard Strings Library"))

   (xdoc::p
    "The names of several functions, and associated theorems,
     have been made more uniform and descriptive.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/system" "Standard System Library"))

   (xdoc::p
    "Some theorems about @(tsee fsublis-var) and @(tsee fsublis-var-lst)
     have been added.")

   (xdoc::p
    "A fixer for @(tsee pseudo-event-formp) has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/typed-alists"
                             "Standard Typed Alists Library"))

   (xdoc::p
    "A book of theorems about @(tsee symbol-alistp) has been added.")

   (xdoc::p
    "A definition of alists from strings to symbols has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std::std/util" "Standard Utilities Library"))

   (xdoc::p
    "The @(tsee defret) utility could malfunction when including an uncertified
     book.  This has been fixed by tweaking a @(tsee defsection) utility to set
     the ``most recent function'' non-locally.  This fixes GitHub Issue
     #1302.")

   (xdoc::p
    "@(tsee defmapping), along with its wrappers
     @(tsee defiso), @(tsee definj), and @(tsee defsurj),
     has been extended with a @(':thm-enable') option
     to control whether the generated theorems are enabled or not.
     They are disabled by default.
     See the documentation of @(tsee defmapping) for details.")

   (xdoc::p "@(tsee Defines) has been improved to suppress return-value theorems in @(':program') mode.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Strings Light Library (@('kestrel/strings-light/'))")

   (xdoc::p "New books have been added about reversing, string length, and
   checking whether a string ends with some other string.")

   (xdoc::p "New lightweight utilities have been added for parsing characters
   as digits.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Terms Light Library (@('kestrel/terms-light/'))")

   (xdoc::p "Utilities have been added to reconstruct @('let')s, serialize
@('lambda')s, rename variables, find duplicate @('lambda') arguments, add
parameters to calls, find and count occurrences of subterms, @('lambda')-bind
arguments of function calls, replace terms, substitute unnecessary @('lambda')
vars, make @('lambda') applications, reconstruct @('mv-let')s, wrap patterns
around terms, find @('let') vars, recognize unary @('lambda')s, manipulate
conjuncts, and create, combine, and count @('if')s.")

   (xdoc::p "Some theorem names have been improved, and new rules have been
added.")

   (xdoc::p "Some utilities have had their correctness verified.")

   (xdoc::p "A new utility, @('sublis-var-and-magic-eval'), has been added to
apply a substitution to a term while evaluating ground terms.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Tools (@('tools/'))")

   (xdoc::p
    "When the tool @(tsee prove$) is interrupted (with @('Control-C')), control
     now returns to the top level.  Formerly, that `abort' merely caused
     @('prove$') to return @('(mv nil nil state)').  Also if the given term and
     (if supplied) hints have illegal syntax, an error now occurs.")

   (xdoc::p
    "New keyword options @(':ignore-ok') and @(':prover-error-output-off') are
     now available for @(tsee prove$).")

   (xdoc::p
    "Evaluation of @('(prover-steps-counted state)') returns the prover steps
     counted for the most recently completed event.")

   (xdoc::p
    "Fixed with-supporters to work when including an uncertified book.")

   (xdoc::p "@('Defthm-flag') has been improved.  When @('defthm-flag') is
   called with no arguments, it creates a template form for the user to fill
   out.  That form includes placeholder hypotheses for each template theorem.
   Previously these were always literally (AND HYP1 HYP2), with the user
   expected to replace the meaningless HYP1 and HYP2 with meaningful hyps (or
   delete them).  Now, for a function with a non-trivial guard, that guard is
   used for the hyp instead, since it is fairly likely to be needed in theorems
   about the function.  The user is still welcome to edit the hyps, of course.
   Also, computed hints are supported better (a hint can now be simply the name
   of a computed hint function).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "typed-lists-light" "Typed Lists Light Library"))

   (xdoc::p "Rules have been added and library organization improved.")

   (xdoc::p "Books about @('true-list-listp') and @('pseudo-term-list-listp')
   have been started.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Untranslated Terms Library (@('kestrel/untranslated-terms/'))")

   (xdoc::p "@('Rename-functions') has been improved in various ways.")

   (xdoc::p "Utilities for manipulating conjuncts have been improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "vl::vl" "VL Library"))

   (xdoc::p "The dependencies of @('vl/util/namedb') have been reduced.  This
change prevents @('vl/util/namedb') from @('including vl/util/defs').  Various
@('include-book')s had to be added in @('namedb.lisp') and other files to
compensate, but the net effect is to greatly reduce what is included by
@('namedb') and tools that include it, including @(tsee rstobj::defrstobj) and the
@(tsee x86isa::x86isa) model.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "x86isa::x86isa" "X86ISA"))

   (xdoc::p
    "The dependency of CPUID features on the x86 state has been removed.
     Now the CPUID features are arbitrary but fixed in the model.
     See the documentation in the @(tsee x86isa::cpuid) topic for details.")

   (xdoc::p
    "Support has been added for the MOVD and MOVQ instruction variants
     that move data from/to the XMM registers.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "xdoc::xdoc" "Xdoc Library"))

   (xdoc::p "Some functions have been put into @(':logic') mode (with verified
guards).")

   (xdoc::p "@('Defpointer') has been improved to tolerate symbols with unusual
names.")

   (xdoc::p "Dependencies have been reduced.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "yul::yul" "Yul Library"))

   (xdoc::p
    "This library now contains a complete formalization of generic Yul,
     and a partial formalization of the EVM dialect of Yul.
     It also contains formalizations and correctness proofs
     of some of the Yul transformations performed in the Solidity compiler.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "zcash::zcash" "Zcash Library"))

   (xdoc::p
    "This library has been extended with several theorems
     and with a formalization of several gadgets.")

   (xdoc::p "Proofs of various R1CS gadgets / gadget generators have been
   added.")

   (xdoc::p "A new tool, @(tsee zcash::verify-zcash-r1cs), has been added (a
specialization of @(tsee r1cs::verify-r1cs).")

   (xdoc::p "Documentation has been added.")


   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Licensing Changes")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Build System Updates")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Default Build Target, `basic', Avoids Quicklisp Dependency")

   (xdoc::p
    "The default `make' target for certifying the @(see community-books), which
     is still `basic', now certifies slightly fewer books so that it does not
     depend on Quicklisp.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Hons Always Enabled")

   (xdoc::p
    "As discussed in topic @(see note-8-5), essentially all support for
     building ACL2 without the @(see hons-enabled) features has been removed.
     The build system has been similarly updated, in particular by eliminating
     the @('hons-only') value for @('cert_param') and the exported variable
     @('ACL2_HAS_HONS').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Useless Runes Updates")

   (xdoc::p
    "The <see topic='@(url build::cert.pl)'>cert.pl</see> perl script
     by default now makes use of @(see useless-runes) files when they
     are available.  It does that by binding the environment variable
     @('ACL2_USELESS_RUNES=-25') unless the environment variable is
     already defined, in which case it heeds the existing value.")

   (xdoc::p
     "This behavior is now the same as using @('make') to certify
     community books.  Previously there was an unexpected slowdown when using
     <see topic='@(url build::cert.pl)'>cert.pl</see>
     to certify a needed subset of books prerequisite to a particular
     book of interest, when those prerequisite books had precomputed
     @('*@useless-runes.lsp') files.
     Note that the default behavior of
     @(see certify-book) in ACL2 has not changed, just the default
     behavior of <see topic='@(url build::cert.pl)'>cert.pl</see>.")

   (xdoc::p
    "To turn off the use of useless runes, you can set that environment
     variable to the empty string, e.g.:")

   (xdoc::@{}
    "ACL2_USELESS_RUNES=  cert.pl ..")

   (xdoc::p "The above change does not apply to ACL2(r).")

   (xdoc::p
    "In ACL2(r), the useless runes files that were precomputed for ACL2
     could cause certification errors if someone tried to use them,
     using either @(see certify-book) or
     <see topic='@(url build::cert.pl)'>cert.pl</see>.
     Now the useless runes feature has been turned off for ACL2(r).")

   (xdoc::p
    "The precomputed @(see useless-runes) files continue to be ignored by
     ACL2(p), so the previous code that ignored useless runes when using
     @('make') has been removed.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Book Dependencies in S-expression Form")

   (xdoc::p
    "The <see topic='@(url build::cert.pl)'>cert.pl</see> perl script
     generally writes book dependency information in Makefile format
     to the file @('Makefile-tmp'), or if specified, to the file named
     after the flag @('-o').")

   (xdoc::p
    "Now @('cert.pl') has a new flag, @('--smakefile'), that causes cert.pl
     to write book dependency information in S-expression format as well,
     to a file named @('xxx.lsp'), where @('xxx') is where the Makefile
     format dependency information is being written.")

   (xdoc::p
    "When you invoke the @('make') command to build the community books,
     one of the things @('build/GNUmakefile') does is to scan the community
     books for dependency information, using
     <see topic='@(url build::cert.pl)'>cert.pl</see>.
     Now the default is for that call to include the @('--smakefile')
     flag, causing the dependency information to also be written in
     a format that is easy to read by ACL2.  The new file is about
     4 MB, as compared with a freshly cloned ACL2 repo of about 1800 MB.
     If you wish to turn off this feature, you can set the
     environment variable @('ACL2_INHIBIT_DEPS_LSP') to any nonempty string
     prior to invoking @('make').
     For example:")

   (xdoc::@{}
    "ACL2_INHIBIT_DEPS_LSP=1 make -j12 regression")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Build colors")

   (xdoc::p "The roles of green and bold green in build output have been swapped.  Now, for books that take 20 seconds or less, the bold green books are the slower books (10-20s) and the regular green books are the faster books (0-10s).  The rationale is that bold is more prominent and we want to draw attention to slower books.  This also matches how bold works for yellow and red.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Testing")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Miscellaneous")

   (xdoc::p
    "The following warning is now printed when broken @(see xdoc) links are
     encountered: ``Please note the following broken topic link name[s]: ...''.
     This warning is printed to the terminal after the topic is printed by
     @(':')@(tsee doc), unless of course the warning is inhibited (see @(see
     set-inhibit-warnings) and @(see set-inhibit-output-lst)).")

   (xdoc::p
    "For the utility @(tsee make-flag), the previous release (see @(see
     note-8-4-books)) deprecated the use of a list of cons pairs @('(old .
     new)') for the value of the keyword argument, @(':flag-mapping').  That
     list must now be a list of doublets, @('(old new)').")

   (xdoc::p "The book @('doc/top-slow.lisp') is now
   @('top.lisp').  It is now only used to detect conflicts between
   books.")

   ))

(defxdoc note-8-4-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in (xdoc::h3 ...)
; (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  (xdoc::h4 "Your Library Title")
;  (xdoc::p "Details go here.")

; Please put the h4's in alphabetical order, each preceded by 40 semicolons.
; You can also use (xdoc::h5 ...) under each h4, e.g. for sub-libraries:
; There is no need to order the h5's alphabetically,
; but please precede each h5 by 20 semicolons.
; If you are stuck, see the entries about other libraries.

  :parents (note-8-4 release-notes-books)

  :short "Release notes for the ACL2 Community Books for ACL2 8.4"

  :long

  (xdoc::topstring

   (xdoc::p
    "The following is a brief summary of
     changes made to the @(see community-books)
     between the releases of ACL2 8.3 and 8.4.")

   (xdoc::p
    "See also @(see note-8-4) for the changes made to ACL2 itself.
     For additional details,
     you may also see the raw "
    (xdoc::ahref "https://github.com/acl2/acl2/commits/master" "commit log")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "New Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "ACL2 Arrays Library")

   (xdoc::p "A library to support reasoning about programs that use ACL2
   arrays (e.g., those satisfying @(tsee array1p)).  Includes operations that make
   such arrays exapandable.  Includes a tool for defining typed ACL2 arrays.  See
   @('kestrel/acl2-arrays/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "acl2pl::acl2-programming-language"
                             "ACL2 Programming Language Library"))

   (xdoc::p
    "This is a library about the ACL2 programming language.
     It includes a formalization of its evaluation semantics.
     (This is just the work of this library's author,
     not an official semantics of the ACL2 programming language;
     see @(see evaluation) for an official description
     of the ACL2 evaluation semantics.)")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Algorithm Theories Library")

   (xdoc::p "A library has been started to collect algorithm schemes, starting
   with a scheme for a generic tail recursive function. See
   @('kestrel/algorithm-theories/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arrays-2D Library")

   (xdoc::p "A formalization of two-dimensional arrays as lists of lists (both
   with arbitrary elements and with elements that are known to be bit-
   vectors).  See @('kestrel/arrays-2d/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "bigmem::bigmem" "Bigmem"))

   (xdoc::p
    "A library that defines a @('2^64')-byte memory model that is
  logically a record but provides array-like performance during
  execution.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "c::c" "C Library"))

   (xdoc::p
    "This is a library about the C language.
     It contains a formalization of (some aspects of) the C language
     and ATC (`ACL2 To C'), a C code generator for ACL2.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c::atc" "ATC, the C Code Generator for ACL2"))

   (xdoc::p
    "This is a proof-generating C code generator for ACL2.
     Besides the C code, it also generates proofs (i.e. ACL2 theorems)
     asserting the correctness of the C code.")

   (xdoc::p
    "This currently covers a relatively limited subset of ACL2 and C.
     The coverage is being extended.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "c::language" "C Language Formalization"))

   (xdoc::p
    "This currently covers just
     character sets, bytes, and keywords.
     The coverage is being extended.")

   (xdoc::p
    "A preliminary formalization of
     the static and dynamic semantics of a subset of C
     can be found as part of "
    (xdoc::seetopic "c::atc" "ATC")
    ". Some of that material may be moved here in the future.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "isar::isar" "Isar Library"))

   (xdoc::p
    "This is a library to support proofs in the style of Isabelle's
     Isar (Intelligent Semi-Automated Reasoning) language.
     It is just a small step in that direction for now.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "json::json" "JSON Library"))

   (xdoc::p
    "This is a library about " (xdoc::ahref "https://json.org" "JSON") ".
     It currently contains an initial abstract syntax of JSON,
     consisting of " (xdoc::seetopic "fty" "fixtypes") ";
     it also contains some initial operations on this abstract syntax,
     as well as a translator from the output of the parser at
     @('kestrel/json-parser/') to the abstract syntax.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "JSON Parser")

   (xdoc::p "A JSON parser implemented in ACL2, including Unicode support.  See
   @('kestrel/json-parser/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "JVM Library")

   (xdoc::p "Kestrel's model of the Java Virtual Machine, including support for
   code proofs and lifting.  Works with Kestrel's Axe toolkit.  Also includes a
   class file parser.  See @('kestrel/jvm/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Number Theory Library")

   (xdoc::p "A library about number theory, dealing with notions like
   primality, divisibility, quadratic residues, etc.  Includes the defprime and
   defprime-alias tools to introduce standard reasoning machinery about
   primes.  Includes a proof of the Tonelli-Shanks Modular Square Root Algorithm.
   See @('kestrel/number-theory/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "obag::obags" "Ordered Bags Library"))

   (xdoc::p
    "This is a library that represents bags (a.k.a. multisets)
     as non-strictly-ordered lists.
     Thus, they capture (up to isomorphism) the mathematical notion of bag;
     in particular, bag equality is @(tsee equal).")

   (xdoc::p
    "This is analogous to "
    (xdoc::seetopic "set::std/osets" "the library of ordered sets")
    " and to "
    (xdoc::seetopic "omap::omaps" "the library of ordered maps")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "mimc::mimc" "MiMC Library"))

   (xdoc::p
    "This is a library that formally specifies and implements
     the Minimal Multiplicative Complexity (MiMC) hash function
     as used by "
    (xdoc::seetopic "zksemaphore::semaphore" "Ethereum's Semaphore")
     ". "
     "This is currently under the "
    (xdoc::seetopic "crypto::cryptography" "cryptographic library")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "pfcs::pfcs"
                             "PFCS (Prime Field Constraint System) Library"))

   (xdoc::p
    "This is a library that introduces and formalizes
     the notion of PFCS (Prime Field Constraint Systems),
     which generalize R1CS and possibly other constraint systems
     for zero-knowledge proofs.
     This is currently under the "
    (xdoc::seetopic "crypto::cryptography" "cryptographic library")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Random Library")

   (xdoc::p "A lightweight library containing some simple random number
   generators.  See @('kestrel/random/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "exld::execloader"
                             "Read and Parse ELF/Mach-O Binary Files"))

   (xdoc::p
    "This library can be used to read in sections of ELF/Mach-O files into ACL2.
     An older version of these books used to live in the @(tsee x86isa::x86isa)
     library.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Sequences Library")

   (xdoc::p "A library for defining higher-order operations over lists (defforall,
   defexists, defmap, and deffilter).  See @('kestrel/sequences/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "simpl-imp::imp-language"
                             "Simple Programming Language Imp"))

   (xdoc::p
    "This is a library about a simple programming language, called Imp,
     found (with small variations) in a variety of didactic resources.
     This library formalizes syntax and semantics of this language,
     and provides a program-mode interpreter of Imp programs.
     This library may be extended with examples of
     formal verification of Imp programs in ACL2.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "solidity::solidity" "Solidity Library"))

   (xdoc::p
    "This is a library about
     the Solidity language for Ethereum smart contracts.
     It includes a formalization of some aspects of the language.
     There are plans to extend this to cover more aspects.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Strings-Light Library")

   (xdoc::p "A lightweight library about strings, including changing case,
   splitting strings and character lists, etc.  See
   @('kestrel/strings-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Terms-Light Library")

   (xdoc::p "A lightweight library of operations on terms (e.g., finding free
   and bound vars and applying variable substitutions).  See
   @('kestrel/terms-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Typed-Lists-Light Library")

   (xdoc::p "A lightweight library dealing with lists of objects of particular
   types (rather than lists in general).  For example, lists of integers, of
   symbols, of pseudo-terms, etc.  See
   @('kestrel/typed-lists-light/').")

    ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Unicode-Light Library")

   (xdoc::p "A lightweight library about Unicode, dealing with UTF-8 encoding and
   UTF-16 surrogate code points.  See @('kestrel/unicode-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Untranslated Term Library")

   (xdoc::p "A new library for manipulating untranslated terms, which allows
   structure to be maintained that would be lost by translation.  See
   @('kestrel/untranslated-terms/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "X86 Library (Kestrel)")

   (xdoc::p
    "This library contains Kestrel's x86 proof machinery, which complements the
   X86ISA model.  This library focuses on readability of proof terms and
   supporting the lifting of x86 code into logic with the Axe toolkit.  It also
   includes parsers for PE and Mach-O executables.  See
   @('kestrel/x86/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "yul::yul" "Yul Library"))

   (xdoc::p
    "This is a library about the Yul intermediate language,
     currently used in the Ethereum Solidity compiler
     but designed for more general use.
     This library includes a formalization of some aspects of the language.
     There are plans to extend this to cover more aspects.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "zcash::zcash" "Zcash Library"))

   (xdoc::p
    "This is a library about the Zcash blockchain,
     which is based on zero-knowledge proofs.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Changes to Existing Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "abnf::abnf" "ABNF Library"))

   (xdoc::p
    "The proofs of correctness of the grammar parser
     have been moved to a separate file,
     so that including the parser
     does not necessarily also includes the proofs,
     and so that book certification can be faster.")

   (xdoc::p
    "A new file and XDOC topic has been started
     to collect parsing primitives,
     i.e. parsing functions from the ABNF grammar parser
     that are more generally useful than that parser.
     These parsing primitives may be useful to write parsers
     for other languages specified by ABNF grammars
     (besides ABNF itself, which is what the grammar parser does).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Alists-Light Library")

   (xdoc::p "New rules and books have been added, including books on
   @('alistp'), @('clear-key'), and @('keep-pairs'). See
   @('kestrel/alists-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "apt::apt" "APT Library"))

   (xdoc::p
    "An " (xdoc::seetopic "apt::defaults-table" "APT defaults table")
    " has been added, analogous to the "
    (xdoc::seetopic "acl2-defaults-table" "ACL2 defaults table")
    " but specific to APT.
     Utilities to set and retrieve a number of defaults have also been added.")

   (xdoc::p
    "Some XDOC constructors have been added, and others have been improved.
     See @(see xdoc::apt-constructors).")

   (xdoc::p
    "Some input processors have been added, and others have been improved.
     See @(see apt::input-processors).")

   (xdoc::p
    "A new transformation has been added:
     @(tsee apt::schemalg), the `schematic algorithm transformation'.
     This transformation applies algorithm schemas
     to non-executable specifications:
     given a functional specification
     (e.g. consisting of an input/output relation,
     possibly as a precondition and postcondition),
     this transformation partially determines the solution
     and generates sub-specifications that, once recursively solve,
     provide a solution to the initial specification.
     In particular, divide-and-conquer algorithm schemas are supported:
     the schema is a recursive function that
     decompose the input,
     solve the sub-input(s),
     and composes the sub-output(s) to obtain an output.
     This schematic algorithm transformation is currently realized
     using " (xdoc::seetopic "soft::soft" "SOFT") " to represent
     specifications and algorithm schemas,
     with specifications as second-order functions
     and refinement as backward implication,
     as described in the ACL2-2015 Workshop paper on SOFT.
     In the future, this transformation may be extended to represent
     specifications and algorithm schemas via the built-in @(tsee apply$).")

   (xdoc::p
    "A new transformation has been added:
     @(tsee apt::solve), the `solving transformation'.
     This attempts to directly solve a program synthesis problem,
     expressed as a constraint problem,
     via inference methods like rewriting, SMT solving, SAT solving, etc.
     Currently two rewriting methods are supported,
     along with a manual method in which the solution is supplied
     (which still automates some event and proof generation);
     support for more methods will be added.")

   (xdoc::p
    "A new transformation has been added:
     @(tsee apt::expdata), the `expanded data transformation'.
     This can realize data type refinements where
     each instance of the old data may be represented by
     multiple instances of the new data,
     according to a surjective mapping from the new to the old data.
     These are more general data type refinements than @(tsee apt::isodata),
     but the transformation is not inherently reversible
     (e.g. for raising the level of abstraction in program analysis).")

   (xdoc::p
    "The @(tsee apt::propagate-iso) transformation has been added.")

   (xdoc::p
    "A new transformation has been added: @(tsee apt::simplify), the
     `simplification transformation'.  It transforms a given definition or
     @(see term) using ACL2 reasoning, in particular by applying the
     currently (or specified) @(see enable)d @(see rewrite) rules.  The result
     is generally simpler than the input but logically equivalent to it.")

   (xdoc::p
    "The @(tsee apt::isodata) transformation has been improved as follows:")
   (xdoc::ul
    (xdoc::li
     "The @(':thm-name') input has been replaced
      with a new @(':old-to-new-name') input,
      which, when absent, is taken from the APT defaults table.")
    (xdoc::li
     "The @(':thm-enable') input has been replaced
      with a new @(':old-to-new-enable') input,
      which, when absent, is taken from the APT defaults table.")
    (xdoc::li
     "A new @(':new-to-old-name') input has been added
      to specify the name of the theorem @('new-to-old')
      that rewrites calls of the new functions
      to terms involving calls of the old function.
      This theorem is now generated along with the converse one.
      If the @(':new-to-old-name') input is absent,
      it is taken from the APT defaults table.")
    (xdoc::li
     "A new @(':new-to-old-enable') input has been added
      to specify whether the @('new-to-old') theorem is enabled or not.
      If this input is absent, it is taken from the APT defaults table.")
    (xdoc::li
     "The @('newp-of-new') theorem,
      which asserts that the new function maps
      arguments in the new representation to results in the new representation,
      is now generated not only locally to support some generated proofs,
      but also non-locally, so that it remains in the ACL2 history.
      This theorem is only generated if some result is being transformed.")
    (xdoc::li
     "A new @(':newp-of-new-name') input has been added
      to specify the name of the @('newp-of-new') theorem.
      This input is allowed only if some result is being transformed,
      because otherwise no @('newp-of-new') theorems is generated.")
    (xdoc::li
     "A new @(':newp-of-new-enable') input has been added
      to specify whether the @('newp-of-new') theorem is enabled or not.
      This input is allowed only if some result is being transformed,
      because otherwise no @('newp-of-new') theorems is generated."))

   (xdoc::p
    "The @(tsee apt::restrict) transformation has been improved as follows:")
   (xdoc::ul
    (xdoc::li
     "The transformation has been simplified
      by removing the @(':non-executable') option,
      which does not seem necessary or useful.
      The new function is marked non-executable
      if and only if the target function is.")
    (xdoc::li
     "The transformation has been made more widely or readily applicable
      by removing the applicability condition that required
      the restriction predicate to be boolean-valued.
      The new function now uses @(tsee mbt$) instead of @(tsee mbt),
      thus obviating the need for the removed applicability condition.")
    (xdoc::li
     "The @(':thm-name') and @(':thm-enable') inputs have been renamed to
      @(':old-to-new-name') and @(':old-to-new-enable'),
      in line with other transformations.
      Besides the name change, these two inputs now support
      the APT defaults table.")
    (xdoc::li
     "A new @(':new-to-old-name') input has been added
      to specify the name of the theorem @('new-to-old')
      that rewrites calls of the new functions
      to terms calls of the old function.
      This theorem is now generated along with the converse one.
      If the @(':new-to-old-name') input is absent,
      it is taken from the APT defaults table.")
    (xdoc::li
     "A new @(':new-to-old-enable') input has been added
      to specify whether the @('new-to-old') theorem is enabled or not.
      If this input is absent, it is taken from the APT defaults table."))

   (xdoc::p
    "The @(tsee apt::tailrec) transformation has been improved as follows:")
   (xdoc::ul
    (xdoc::li
     "The transformation has been extended with a new variant,
      @(':assoc-alt'), which is an alternative associative variant.")
    (xdoc::li
     "The transformation has been simplified
      by removing the @(':non-executable') option,
      which does not seem necessary or useful.
      The new function is marked non-executable
      if and only if the target function is;
      the wrapper is never marked non-executable.")
    (xdoc::li
     "The generated names for the new and wrapper functions,
      when @(':new-name') is @(':auto')
      and/or @(':wrapper-name') is @(':auto'),
      have been improved.
      If the target function is @('f{i}') (where we view @('f') as @('f{0}')),
      now the new function is @('f{j}') if no wrapper is generated;
      otherwise, the new function is @('f-aux{j}')
      and the wrapper is @('f{j}').
      Here @('j') is the smallest integer above @('i')
      that results in fresh function names.
      Note that, in this way, these automatically generated names
      are always numbered names,
      which facilitates the application of further transformations.")
    (xdoc::li
     "The default of the @(':wrapper') input
      has been changed from @('t') to @('nil').
      The rationale is that not generating the wrapper is expected to be
      more frequent than generating it.")
    (xdoc::li
     "Now the @(':wrapper-enable') input, if absent, is taken from the "
     (xdoc::seetopic "apt::defaults-table" "APT defaults table")
     ".")
    (xdoc::li
     "An @(':accumulator') input has been added to optinally specify
      the name of the accumulator argument of the new function.")
    (xdoc::li
     "The theorem that rewrites the target function
      in terms of the new function
      is now always generated, regardless of the @(':wrapper') input.
      If @(':wrapper') is @('t'),
      the theorem that rewrites the target function
      in terms of the wrapper function
      is also generated.")
    (xdoc::li
     "The @(':thm-name') input has been replaced with
      two new inputs @(':old-to-new-name') and @(':old-to-wrapper-name'),
      which individually control the names of the theorems that rewrite
      the target function in terms of the new or wrapper function.
      These new inputs, if absent, take their values from the "
     (xdoc::seetopic "apt::defaults-table" "APT defaults table")
     ".")
    (xdoc::li
     "The @(':thm-enable') input has been replaced with
      two new inputs @(':old-to-new-enable') and @(':old-to-wrapper-enable'),
      which individually control the enablement of the theorems that rewrites
      the target function in terms of the new or wrapper function.
      These new inputs, if absent, take their values from the "
     (xdoc::seetopic "apt::defaults-table" "APT defaults table")
     ".")
    (xdoc::li
     "Now the transformation also generates a theorem
      that rewrites the new function in terms of the old function.
      The name and enablement of this theorem are controlled
      by two new inputs @(':new-to-old-name') and @(':new-to-old-enable').
      These new inputs, if absent, take their values from the "
     (xdoc::seetopic "apt::defaults-table" "APT defaults table")
     ".")
    (xdoc::li
     "Now the transformation also generates a theorem
      that rewrites the wrapper function in terms of the old function
      (when the @(':wrapper') input is @('t')).
      The name and enablement of this theorem are controlled
      by two new inputs
      @(':wrapper-to-old-name') and @(':wrapper-to-old-enable').
      These new inputs, if absent, take their values from the "
     (xdoc::seetopic "apt::defaults-table" "APT defaults table")
     ".")
    (xdoc::li
     "The heuristics for inferring the domain of the binary operator
      (when the @(':domain') input is, generally by default, @(':auto'))
      have been extended to infer more cases automatically.")
    (xdoc::li
     "The target function's @(tsee if) body,
      after translation and @(tsee let) expansion,
      can now have a recursive `then' branch and a non-recursive `else' branch.
      Before, the `then' branch had to be the non-recursive one
      and the `else' branch had to be the recursive one.
      This makes the transformation more widely applicable."))

   (xdoc::p
    "A file @('kestrel/apt/tailrec-examples.lisp') has been added.
     It contains examples of uses of @(tsee apt::tailrec),
     with explanatory comments.
     This could serve as a preliminary tutorial.")

   (xdoc::p
    "New design notes about specifications and refinements have been added,
     along with a manual page that describes various forms of specifications.")

   (xdoc::p
    "A variety of APT-related utilities have been added, including @('deftransformation'), which
     can be used to generate transformations (taking care of much of the boilerplate code).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arithmetic-Light Library")

   (xdoc::p "Many new rules and books have been added, including books on
   @('integer-length') @('ceiling-of-lg'), evenness and oddness, @('truncate'),
   @('rem'), @('ash'), @('min'), @('max'), @('<='), @('abs'), and @('natp').
   Commonly used rules about arithmetic types have been collected, and a
   utility has been added to prevent calls of @('expt') on huge exponents.  See
   @('kestrel/arithmetic-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Axe Toolkit")

   (xdoc::p "Major additions have been made to the open-source Axe toolkit,
   which now includes most of Axe.  The library now includes Axe's connection
   to the STP solver as well as machinery to make customized Axe rewriters and
   provers.  A basic (general-purpose) prover and rewriter are included, as are
   a legacy prover and rewriter.  Utilities to unroll specifications through
   rewriting are included, as is the Axe Tactic Prover.  Many rules that have
   been useful in Axe proofs are also included.  See @('kestrel/axe/').")

   (xdoc::p "A toolkit for using Axe to reason about JVM code has been added.
   It includes utilities to lift JVM code into logic.  A Formal Unit Tester
   tool is also included, to support small solver-backed proofs about bounded
   executions of programs.  See @('kestrel/axe/jvm/').")

   (xdoc::p "A toolkit for using Axe to reason about x86 code has been added.
   It includes utilities to lift x86 code into logic. See
   @('kestrel/axe/x86/').")

   (xdoc::p "A toolkit for using Axe to reason about R1CSes has been added.  It
   includes utilities to lift R1CSes into logic and verify them.  See
   @('kestrel/crypto/r1cs/tools/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Booleans Library")

   (xdoc::p "New rules and defcongs have been added.  See
   @('kestrel/booleans/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "BV Library")

   (xdoc::p
    "Extensive additions have been made, including over 1000 new rules.  Books
    have been added covering many more BV operations, including subtraction,
    arithmetic negation, multiplicaton, shifts, bitwise @('OR') and @('AND'),
    logical negation, signed and unsigned comparisons, signed and unsigned
    division and remainder, trimming, sign extension, various single-bit
    operations, bit-vector-valued conditionals, converting between bits and
    booleans, recognizing bits and (signed and unsigned) bytes, repeating a
    bit, and counting the number of 1 bits.  Rules have been added to
    characterize signed addition overflow and underflow and to turn BV ops into
    more common or more idiomatic operations.  A formalization of one's
    complement numbers and addition has been added.  Various syntactic
    functions have been added for BV-valued terms.  See
    @('kestrel/bv/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "BV-Lists Library")

   (xdoc::p "Many new rules and books have been added.  New books
   include ones about @('bv-arrayp'), @('bv-array-read'), @('bv-array-write'),
   @('all-all-unsigned-byte-p'), @('width-of-widest-int'), @('bvnot-list'),
   @('getbit-list'), @('map-slice'), @('bvplus-list'), @('logext-list'),
   @('bv-nth'), @('map-packbv'), @('all-signed-byte-p'), conversions between
   lists and bv-arrays, @('packbv-little'), and @('byte-listp').  Utilities
   have been added that deal with about patterns in the elements of BV lists.
   See @('kestrel/bv-lists/')")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "crypto::cryptography" "Cryptographic Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 "BLAKE Library")

   (xdoc::p "Formal specifications of the BLAKE2s, BLAKE2s-extended, and
   BLAKE-256 hash functions have been added. See
   @('kestrel/crypto/blake/').")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "ecurve::elliptic-curves"
                             "Elliptic Curve Library"))

   (xdoc::p
    "The formalization of "
    (xdoc::seetopic "ecurve::short-weierstrass-curves"
                    "short Weierstrass curves")
    " has been extended and improved.")

   (xdoc::p
    "A formalization of "
    (xdoc::seetopic "ecurve::twisted-edwards" "twisted Edwards curves")
    " has been added.")

   (xdoc::p
    "A formalization of "
    (xdoc::seetopic "ecurve::montgomery" "Montgomery curves")
    " has been added.")

   (xdoc::p
    "A formalization of the "
    (xdoc::seetopic "ecurve::birational-montgomery-twisted-edwards"
                    "birational equivalence between
                     Montgomery and twisted Edwards curves")
    " has been added.")

   (xdoc::p
    "The file
     @('kestrel/crypto/ecurve/bls12-377-domain-parameters.lisp')
     has been added.
     It introduced some parameters of the BLS12-377 elliptic curve.")

   (xdoc::p
    "A formalization of the "
    (xdoc::seetopic "ecurve::edwards-bls12" "Edwards BLS12 elliptic curve")
    " has been added.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "r1cs::r1cs" "Rank-1 Constraint Systems (R1CS)"))

   (xdoc::p "A formal semantics for rank-1 constraint systems (R1CSes) has been
   added.  These are often used by zero-knowledge proofs.  Extensive reasoning
   support for reasoning about R1CSes has also been added, including verified R1CS
   gadgets and support for applying the Axe toolkit.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "error-checking" "Error Checking Library"))

   (xdoc::p
    "This library is being moved
     from @('kestrel/utilities/error-checking/')
     to @('kestrel/error-checking/').
     It is also being refactored and improved in the process.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "ethereum::ethereum" "Ethereum Library"))

   (xdoc::p
    "Some theorems about hex-prefix encoding have been added.")

   (xdoc::p
    "A sub-library for the Semaphore gadget has been added.  This includes
    various specifications and proofs of Semaphore-related R1CSes, including a
    mixing function from BLAKE2s and 3 variants of the MiMC hash function.  It
    also includes Semaphore-specialized Axe tools to lift R1CSes into logic and
    verify them.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "event-macros" "Event Macros Library"))

   (xdoc::p
    "The utilities
     @(tsee cw-event),
     @(tsee fail-event),
     @(tsee make-event-terse), and
     @(tsee try-event)
     have been moved here
     from @('kestrel/utilities/user-interface.lisp').")

   (xdoc::p
    "The XDOC constructor @('xdoc::evmac-section-form-auto') has been removed.
     Not being able to use this XDOC constructor avoids
     additional inter-dependencies among books
     that do not seem worth the small savings in writing user documentation,
     whose general form section should be normally a small fraction.")

   (xdoc::p
    "The XDOC constructor @(tsee xdoc::evmac-topic-event-generation)
     has been extended with an additional option.")

   (xdoc::p
    "New XDOC constructors have been added
     and some XDOC constructors have been improve.")

   (xdoc::p
    "A utility @(tsee evmac-prepare-proofs) has been added,
     to improve the robustness of proofs generated by event macros.")

   (xdoc::p
    "Utilities have been added to generate various kinds of event forms
     from attributes of the event forms.")

   (xdoc::p
    "Some general XDOC topics about event macros have been added,
     which can be referenced by the user documentation of event macros.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "exld::execloader"
                             "Read and Parse ELF/Mach-O Binary Files"))

   (xdoc::p
    "ELF reader now gets the contents of all the sections listed in
    the headers of a given ELF binary. Also, the package name has been
    changed from @('EL') to @('EXLD').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "file-io-light" "File-Io-Light Library"))

   (xdoc::p
    "Various lightweight utilities have been added to read and write files (of
    bytes, characters, and objects).  These include a utility to read the bytes
    of a file into a stobj array.  Reasoning support has also been added for
    various built-in I/O functions.  Related utilities have been added, such as
    to check whether a file exists or is newer than a given date.  See
    @('kestrel/file-io-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "fty" "Fixtype Definition Library"))

   (xdoc::p
    "A new macro @(tsee fty::defbyte-ihs-theorems) has been added
     to generate theorems about fixtypes introduced via @(tsee fty::defbyte)
     and functions in the " (xdoc::seetopic "ihs" "IHS") " library.
     This macro has been used to generate, and make available,
     these theorems for some of the "
     (xdoc::seetopic "fty::defbyte-standard-instances"
                     "@('fty::defbyte') standard instances")
     ".")

   (xdoc::p
    "More "
    (xdoc::seetopic "fty::defbyte-standard-instances"
                    "@('fty::defbyte') standard instances")
    " have been added.")

   (xdoc::p
    "The macro @(tsee fty::defset) has been improved
     to generate additional theorems.")

   (xdoc::p
    "The macro @(tsee fty::defomap) has been improved
     to generate additional theorems.")

   (xdoc::p
    "A fixtype @(tsee nat-set) of osets of natural numbers has been added.")

   (xdoc::p
    "@(tsee fty::deflist) has been extended to generate a theorem
     about the list fixer applied to @(tsee repeat).")

   (xdoc::p
    "A macro @(tsee fty::defsubtype) has been added.")

   (xdoc::p
    "A macro @(tsee fty::defunit) has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "java::java" "Java Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "java::aij"
                             "AIJ, the Deep Embedding of ACL2 into Java"))

   (xdoc::p
    "More " (xdoc::ahref "https://junit.org" "JUnit")
    " unit tests have been added,
     integrated with the IntelliJ IDEA project.")

   (xdoc::p
    "The Java implementations of some natively implemented ACL2 functions
     have been optimized.")

   (xdoc::p
    "Variant Java implementations of some natively implemented ACL2 functions
     have been added,
     in support of the automatic mapping, in the shallow embedding with guards,
     of ACL2 booleans and characters to Java booleans and characters.")

   (xdoc::p
    "A native implementation has been added
     of the @(tsee char) ACL2 built-in function.
     As with other native implementations,
     this consists of a few variants for different input and output types.
     This native Java implementation is faster than
     the Java code obtained from the unnormalized body of @(tsee char),
     which converts the string to a list of characters
     and then calls @(tsee nth);
     the native Java implementation accesses the string directly.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "java::atj"
                             "ATJ, the Java Code Generator for ACL2"))

   (xdoc::p
    "The model of Java primitive arrays has been extended
     with functions to convert between arrays and corresponding ACL2 lists.
     The model has been made much more compact
     by defining and using a macro that captures the structure
     common to the eight Java primitive array types.")

   (xdoc::p
    "Support has been added to recognize ACL2 functions
     that convert between Java primitive arrays and ACL2 lists,
     and translate them to Java code that converts between arrays and lists.
     This applies to the shallow embedding with guards.")

   (xdoc::p
    "In the shallow embedding with guards,
     now ACL2 booleans are mapped to Java booleans when possible.
     The generated Java code takes care of converting, as needed,
     between the Java booleans
     and the @('Acl2Symbol') objects for @('t') and @('nil').
     This new mapping happens automatically;
     it is separate from the explicit targeting of Java booleans
     via the ACL2 model of Java boolean values.")

   (xdoc::p
    "In the shallow embedding with guards,
     now ACL2 characters are mapped to Java characters when possible.
     The generated Java code takes care of converting, as needed,
     between the Java characters
     and the @('Acl2Character') objects.
     This new mapping happens automatically;
     it is separate from the explicit targeting of Java characters
     via the ACL2 model of Java character values.")

   (xdoc::p
    "In the shallow embedding with guards,
     now ACL2 strings are mapped to Java strings when possible.
     The generated Java code takes care of converting, as needed,
     between the Java strings (i.e. @('java.lang.String') objects)
     and the @('Acl2String') objects.")

   (xdoc::p
    "Some of the generated Java code in the shallow embedding with guards
     has been made more idiomatic.
     Calls of the Java method corresponding to @(tsee not)
     are now avoided in favor of using Java's @('!') operator
     or Java's @('==') operator with the symbol @('nil').
     Calls of ACL2's @(tsee and) are translated
     to Java's @('&&') operator when possible.
     Calls of ACL2's @(tsee or) are translated
     to Java's @('||') operator when possible.")

   (xdoc::p
    "A new post-translation step has been added
     to ``inline'' (in a suitable sense) the calls of the array write methods
     that are generated by the translation step.
     This makes the generated Java code more idiomatic.
     This applies to the shallow embedding with guards.")

   (xdoc::p
    "A new post-translation step has been added
     to simplify generated Java conditional expressions
     whose test is a boolean literal.")

   (xdoc::p
    "The Java code to build the ACL2 environment is now generated
     in a separate Java class in a separate Java file.
     This class's name is obtained by adding @('Environment')
     after the main class's name.
     This way, the main class is free of the extensive and boilerplate code
     to build the ACL2 environment,
     making it easier to find and see the ``interesting'' generated Java code.")

   (xdoc::p
    "The Java abstract syntax used by the code generator is now more precise,
     in the sense that it captures more syntactic aspects of Java.")

   (xdoc::p
    "ATJ function types have been verified and recorded
     for more built-in functions,
     thus avoiding certain type casts and other conversions
     in the generated Java code.
     ATJ function types have also been verified and recorded
     for certain library functions, for the same reason;
     these files can be included as needed.")

   (xdoc::p
    "The macros @(tsee java::atj-main-function-type)
     and @(tsee java::atj-other-function-type)
     have been extended with an option to provide hints
     for the theorems they prove internally.")

   (xdoc::p
    "An option @(':ignore-whitelist') has been added
     to ignore the whitelist of ACL2 functions with raw Lisp code,
     i.e. to translate them to Java (so long as they have an unnormalized body).
     This must be used by caution: side effects in the raw Lisp code
     will not be replicated in Java,
     e.g. @(tsee hard-error) will just return @('nil').
     This could be useful when the functions in question
     are unreachable under guard verification, for instance.
     The default is @('nil'), i.e. do not ignore the whitelist,
     so the user must explicitly write @(':ignore-whitelist t')
     to ignore the whitelist.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "java::language" "Java Language Formalization"))

   (xdoc::p
    "Some functions and theorems related to integer literals have been added.
     These are part of the formalized abstract syntax of Java.")

   (xdoc::p
    "Some theorems about the Java primitive operations have been added.")

   (xdoc::p
    "More aspects of the Java syntax have been formalized, including:
     the ISO 8851-1 subset of Unicode characters;
     type identifiers;
     unqualified method identifiers;
     package names;
     reference types; and
     all types.")

   (xdoc::p
    "The formalization, including the ABNF grammar,
     have been updated to Java 14.
     In particular, this involved updating of the ABNF grammar with
     @('switch') expressions and @('yield') statements.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Library Wrappers")

   (xdoc::p
    "A library wrapper for @('sublistp') has been added, as has a robust variant of
    @('make-flag').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Lists-Light Library")

   (xdoc::p
    "Many rules, congruences, and new books have been added.  New books cover
   the functions @('subsequencep'), @('subsequencep-equal'), @('last-elem'),
   @('subrange'), @('update-subrange'), @('finalcdr'), @('all-equal$'),
   @('all-eql$'), @('all-same'), @('all-same-eql'), @('add-to-end'),
   @('first-non-member'), @('group')/@('ungroup') (for splitting and
   flattening), @('count-occs'), @('prefixp'), @('len-at-least'),
   @('remove-equal'), @('remove-duplicates-equal'), @('find-index'), and
   @('remove-nth'). See @('kestrel/lists-light/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "omap::omaps" "Ordered Maps (Omaps) Library"))

   (xdoc::p
    "Added an operation to create an omap
     from a list of keys and a corresponding list of values.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Prime-Fields")

   (xdoc::p
    "Many new rules have been added, and existing rules have been improved.
    These include many rules for recogizing R1CS gadgets.  The library is more
    organized, and some proofs have been made faster.  @('bind-free') rules
    have been added for canceling addends and moving negations.  Utilities have
    been added for naming and printing special constants. See
   @('kestrel/prime-fields/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "rstobj2::defrstobj"
                             "Record-like Stobjs"))

   (xdoc::p
    "Add support for defining fields based off child stobjs.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "soft::soft" "SOFT Library"))

   (xdoc::p
    "A new macro @(tsee soft::defsoft) has been added,
     to record a function as second-order
     after the function has been introduced via a non-SOFT event.
     The SOFT macros
     @(tsee soft::defun2),
     @(tsee soft::defchoose2), and
     @(tsee soft::defun-sk2)
     have been simplified to be abbreviations of
     @(tsee defun), @(tsee defchoose), and @(tsee defun-sk)
     followed by @(tsee soft::defsoft).")

   (xdoc::p
    "New macros
     @('defund2'),
     @(tsee soft::define2),
     @(tsee soft::defund-sk2), and
     @(tsee soft::define-sk2)
     have been added.
     These abbreviate
     @(tsee defund),
     @(tsee define),
     @(tsee defund-sk), and
     @(tsee std::define-sk)
     followed by @(tsee soft::defsoft),
     analogously to other macros as described above.")

   (xdoc::p
    "A new macro @(tsee soft::defequal),
     to define second-order equalities between functions
     and provide some reasoning support for them.")

   (xdoc::p
    "An option @(':enable') has been added to @(tsee soft::defun-inst),
     to control the enablement of the generated function
     (and, for quantifier functions, also of the associated rewrite rule).")

   (xdoc::p
    "An option @(':enable') has been added to @(tsee soft::defthm-inst),
     to control the enablement of the generated theorem.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/basic" "Standard Basic Library"))

   (xdoc::p
    "A new utility @(tsee good-valuep) has been added,
     which checks whether a value is either a good atom
     or a @(tsee cons) pair whose components are recursively good values.
     That is, the value must not be a bad arom
     or contains (directly or indirectly) bad atoms.")

   (xdoc::p
    "A new utility @(tsee good-pseudo-termp) has been added,
     which checks whether a pseudo-term only contains good values
     (see @(tsee good-valuep)) in its quoted constants.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/io" "Standard IO Library"))

   (xdoc::p
    "Modified the raw-Lisp implementation of @(tsee read-string) to catch
     errors successfully, as intended.  This could fail in SBCL
     2.0.5 (implementation note: because the error message referenced a string
     stream that was already closed).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/system" "Standard System Library"))

   (xdoc::p
    "A new utility @(tsee check-if-call) has been added,
     to check if a term is a call of @(tsee if)
     and to return its three arguments if that is the case.")

   (xdoc::p
    "A new utility @(tsee check-and-call) has been added,
     to check if a term is a (translated) call of @(tsee and)
     and to return its two conjuncts if that is the case.")

   (xdoc::p
    "A new utility @(tsee check-or-call) has been added,
     to check if a term is a (translated) call of @(tsee or)
     and to return its two disjuncts if that is the case.")

   (xdoc::p
    "A new utility @(tsee check-mbt-call) has been added,
     to check if a term is a (translated) call of @(tsee mbt)
     and to return its argument if that is the case.")

   (xdoc::p
    "A new utility @(tsee check-mbt$-call) has been added,
     to check if a term is a (translated) call of @(tsee mbt$)
     and to return its argument if that is the case.")

   (xdoc::p
    "A theorem about the built-in @('flatten-ands-in-lit') has been added,
     in @('kestrel/std/system/flatten-ands-in-lit').")

   (xdoc::p
    "A new utility @(tsee fresh-name-listp-msg-weak) has been added,
     which lifts @(tsee fresh-namep-msg-weak) to lists.")

   (xdoc::p
    "The utility @(tsee check-mv-let-call) has been generalized
     to check for the presence of @(tsee hide) wrappers
     introduced when @(tsee mv-let) has @(tsee ignore) declarations,
     and to return information about their presence or absence.")

   (xdoc::p
    "The utilities
     @(tsee install-not-normalized-event) and
     @(tsee install-not-normalized-event-lst)
     have been improved to return an additional result,
     namely the updated list of names to avoid.
     This helps making the calling code more concise and less error-prone.")

   (xdoc::p
    "The utility @(tsee install-not-normalized) now uses the untranslated
     version of the original body in the generated definition.")

   (xdoc::p
    "A new utility @(tsee if-tree-leaf-terms) has been added,
     to collect the leaf sub-terms of a term
     according to the @(tsee if) tree structure of the term.")

   (xdoc::p
    "The utility @('acceptable-rewrite-rulep') has been moved
     from @('kestrel/utilities/') to @('std/system/').")

   (xdoc::p
    "New utilities @(tsee irrelevant-formals-info) and @(tsee
     chk-irrelevant-formals-ok) have been added, to perform an @(see
     irrelevant-formals) check on a given definition or list of definitions.")

   (xdoc::p
    "New utilities have been added to find the sources of @(see invariant-risk)
     for given functions.  See @('std/system/invariant-risk.lisp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/testing" "Standard Testing Library"))

   (xdoc::p
    "The contents of the file @('misc/assert-tests.lisp')
     have been moved to new separate files under Std/testing.
     That file has been removed.")

   (xdoc::p
    "The relocation stub @('misc/assert.lisp')
     for books that are now in Std/testing
     has been removed.")

   (xdoc::p
    "The event macros @(tsee assert!) and @(tsee assert!-stobj) no longer
     invoke @(tsee make-event), but rather, create direct calls of @(tsee
     assert-event).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/typed-alists"
                             "Standard Typed Alists Library"))

   (xdoc::p
    "A type @(tsee symbol-symbollist-alistp) has been added for alists
     from symbols to true lists of symbols.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std::std/util" "Standard Utilities Library"))

   (xdoc::p
    "A new event macro @(tsee defund-sk) has been added,
     which is like @(tsee defun-sk) but it disables
     (1) the function definition (if @(':constrain') is @('nil'))
     or the definition rule (if @(':constrain') is non-@('nil'))
     and (2) the rewrite rule
     if the @(':thm-enable') input is @('nil') (which is the default).")

   (xdoc::p
    "A new event macro @(tsee defmacro+) has been added,
     with is like @(tsee defmacro) but with "
    (xdoc::seetopic "xdoc" "XDOC")
    "integration.")

   (xdoc::p
    "Like @(see defun-nx), now @(see define) also disables the executable
     counterpart of a non-executable function.")

   (xdoc::p
    "A new event macro @(tsee defmapping) has been added,
     to verify and record mappings that must be (based on supplied options)
     injective, surjective, or bijective.")

   (xdoc::p
    "The @(tsee defiso) event macro is now
     a specialization of @(tsee defmapping),
     implemented as a thin wrapper of @(tsee defmapping).")

   (xdoc::p
    "A new event macro @(tsee definj) has been added
     to verify and record injective mappings.
     It is a specialization of @(tsee defmapping),
     implemented as a thin wrapper of @(tsee defmapping).")

   (xdoc::p
    "A new event macro @(tsee defsurj) has been added
     to verify and record surjective mappings.
     It is a specialization of @(tsee defmapping),
     implemented as a thin wrapper of @(tsee defmapping).")

   (xdoc::p
    "A new event macro @(tsee defthm-commutative) has been added,
     to generate commutativity theorems for binary operations
     more concisely.")

   (xdoc::p
    "Support for @(':prepwork') has been added to @(tsee std::deflist).")

   (xdoc::p
    "Support for @(tsee defun-sk)'s option @(':constrain')
     has been added to @(tsee std::define-sk).")

   (xdoc::p
    "A macro @(tsee std::tuple) has been added,
     to mimic the @(tsee mv) return specifier notation
     for tuple (i.e. list) results, useful inside error triples.")

   (xdoc::p
    "The macro @(tsee std::define-sk) has been moved
     from @('kestrel/utilities/') to @('std/util/').")

   (xdoc::p
    "A new event macro @(tsee add-io-pairs) has been added, to speed
     up a function using verified input-output pairs.  Related
     utilities include @(tsee add-io-pair), @(tsee remove-io-pairs),
     @(tsee show-io-pairs), and @(tsee get-io-pairs).")

   (xdoc::p
    "A new event macro @(tsee defmin-int) has been added,
     to declarative define the minimum of
     a (possibly infinite) set of integers.
     This is similar to @(tsee defmax-nat).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Utilities Library (Kestrel)")

   (xdoc::p
    "A large number of utilities have been added, covering a wide range of
     topics.  These include dealing with event forms, making fresh names,
     manipulating hints, dealing with untranslated terms, building simple list
     structures, dealing with quoted entities, building strings, checking
     whether a symbol has properties, dealing with runes, parsing options,
     processing keyword args, and recognizing legal variable names.

     New utilities also deal with importing and legal variable names, format
     strings, printing, translation, manipulating terms, invariant risk,
     submitting events to ACL2, creating temp dirs, process IDs, usernames,
     calling scripts, macroexpansion and translation, asserts,
     untranslated-terms, redundant events, guard-holders, ruler-extenders,
     lets/lambdas, fake worlds, clause identifiers, @('progn'), unification,
     dependencies, ensuring rules are known, quieting @('make-event'), checking
     for closed lambdas, processing @('defun') and @('defthm') forms, processing
     declares, the ACL2 state, @('system-books-dir'), fixing functions,
     @('acl2-count'), @('make-ord'), @('coerce'), @('map-symbol-name'), tuples,
     @('myif'), and @('mv-nth').")

   (xdoc::p "Various improvements have been made to @('defopeners') and
   @('defopeners-mut-rec').")

   (xdoc::p "New utilities support computing a constant using @('make-event'),
   reading a value from a file into a @('defconst'), and printing constants
   nicely.")

   (xdoc::p "A new ACL2 Lint tool can detect common ACL2 errors.")

   (xdoc::p "Reasoning about I/O channels has been improved.")

   (xdoc::p "A new tool, @('bind-from-rules') can bind free variables in rules
   by searching existing rules.")

   (xdoc::p "A new data structure, string trees, can efficiently represent a
   sequence of strings (e.g., for writing to a file).")

   (xdoc::p "A new tool supports polarity-based rewriting, whereby a term can be
   either strengthened or weakened depending on whether it is an assumption or
   a conclusion.")

   (xdoc::p "Sorting utilities have been added, including @('split-list-fast'),
   @('merge-sort-generic'), and @('defmergesort').")

   (xdoc::p "Various xdoc-related utilities have been added, including new xdoc
   constructors (such as one that creates paragraphs from blocks of text
   separated by blank lines).  A new tool, @('gen-xdoc-for-file') can generate
   xdoc topics for the events (defuns, defthms, etc.) in a file by extracting
   the actual relevant text (the definition and any immediately preceding or
   following comment lines) from the file.  Helpful wrappers for xdoc
   archiving utilities have also been added; these can help speed up manual
   building.")

   (xdoc::p "See @('kestrel/utilities/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Xdoc Library")

   (xdoc::p
    "The web-based manual now includes a clickable link to GitHub at the top of
    each documentation topic from the Community Books.  The link lets you view
    the contents of the source file that introduced that topic.")

   (xdoc::p
    "The file @('doc/top-slow.lisp') no longer actually builds a manual.
    Instead, it serves as a top-level book to detect name conflicts between
    community books.  Manual building is now taken care of by
    @('doc/top.lisp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Licensing Changes")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Build System Updates")

   (xdoc::p
    "By default, @('make') commands for certifying ACL2 books take advantage of
     files @('*@useless-runes.lsp').  See @(see useless-runes).")

   (xdoc::p
    "One line of file @('Makefile-generic') has been tweaked to avoid the
     @('+make') construct, which may help avoid errors in FreeBSD systems.")

   (xdoc::p
    "Building of the combined ACL2+Books manual (by certifying
     @('doc/top.lisp')) has been made more efficient (more than 20% reduction
     measured when such changes were made).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Testing")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Miscellaneous")

   (xdoc::p
    "The line containing @('#!/bin/bash') at the top of various shell scripts
     has been replaced by a line containing @('#!/usr/bin/env bash'), for
     increased portability.")

   (xdoc::p
    "The book @('tools/defttag-muffled.lisp') provides a way, using a trust
     tag, to turn off all subsequent ``TTAG NOTE'' messages.  Use with care!!")

   (xdoc::p
    "See @(see rewrite$) for a flexible, convenient interface to the ACL2
     rewriter that can be called programmatically.  See @(see rewrite$-hyps)
     for a related utility that rewrites a list of hypotheses.")

   (xdoc::p
    "See @(see open-trace-file!) for a variant of @(tsee open-trace-file)
     suitable for use within @(tsee make-event).")

   (xdoc::p
    "There are some changes in the utility @(tsee make-flag) (descibed in more
     detail in its documentation).  (1) The value for keyword argument
     @(':flag-mapping') is now expected to be a list of doublets, @('(old
     new)').  The use of a list of cons pairs @('(old . new')) is still
     permitted for now, but is deprecated and will likely be unsupported with a
     future ACL2 release.  (2) The keyword argument, @(':last-body'), has been
     replaced by @(':body'), where: value @('nil') has the same meaning as
     before; the value @('t') that was supplied to @(':last-body') is supplied
     as @(':last') to the new keyword, @(':body'); and a new form, a list of
     doublets, is permitted for specifying which @(see definition) rules to
     use.  (3) The tool is more robust when @(see xargs) declaration
     @(':normalize nil') is involved.")

   (xdoc::p
    "The utility @(tsee install-not-normalized) now takes an additional keyword
     argument, @(':enable'), specifying whether the generated @(tsee defthm)
     event is enabled.  In addition to Boolean values, it allows the default
     value, @(':auto'), specifying that the new rule is enabled if and only if
     the original definition is enabled.  This is a change in default behavior,
     since before, the new rule was always enabled.")

   ))

(defxdoc note-8-3-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in <h3>..</h3>
; tags (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  (xdoc::h4 "Your Library Title")
;  (xdoc::p "Details go here.")

; Please put the h4's in alphabetical order, each preceded by 40 semicolons.
; If you are stuck, see the entries about other libraries.

; Note (probably too low level to mention in the :doc string): modified
; defxdoc-raw so that the :from field is a string rather than nil, which can be
; important for avoiding errors when building the "fast" documentation.  This
; change has avoided an error using SBCL.

  :parents (note-8-3 release-notes-books)

  :short "Release notes for the ACL2 Community Books for ACL2 8.3"

  :long

  (xdoc::topstring

   (xdoc::p
    "The following is a brief summary of
     changes made to the @(see community-books)
     between the releases of ACL2 8.2 and 8.3.")

   (xdoc::p
    "See also @(see note-8-3) for the changes made to ACL2 itself.
     For additional details,
     you may also see the raw "
    (xdoc::a :href "https://github.com/acl2/acl2/commits/master"
      "commit log")
    ".")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "New Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Alists-light library")

   (xdoc::p "A new library, @('alists-light') has been added.  It aims to
   provide basic reasoning about alists while being as lightweight as possible.
   See the directory @('kestrel/alists-light').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arithmetic-light library")

   (xdoc::p "A new library, @('arithmetic-light') has been added.  It aims to
   provide basic arithmetic reasoning while being as lightweight as possible.  See
   the directory @('kestrel/arithmetic-light').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Axe")

   (xdoc::p "A directory has been started to contain the implementation of
   Kestrel's Axe tool.  This will be populated over time as we open source Axe.
   See the directory @('kestrel/axe').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Booleans library")

   (xdoc::p "A new library, @('booleans') has been added.  It provides
   definitions and rules about operations on booleans.  See the directory
   @('kestrel/booleans').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "BV (bit vector) library")

   (xdoc::p "A new library, @('bv'), has been added.  It contains a
   formalization of bit vectors as natural numbers.  The library underlies
   several tools developed by Kestrel researchers. See the directory
   @('kestrel/bv').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "BV-Lists library")

   (xdoc::p "A new library, @('bv-lists'), has been added. It formalizes
   notions related to lists of bit vectors from the @('bv') library, including
   packing, unpacking, and conversions between lists of bits and lists of
   bytes. See the directory @('kestrel/bv-lists').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Centaur meta-reasoning library")

   (xdoc::p "The @('centaur/meta') directory contains various new books focused
     on meta-reasoning, differing from previous efforts in their use of
     @('clause-processors/pseudo-term-fty.lisp') to treat pseudo-terms as a
     sum-of-products type.  Among other things, this directory contains an
     unconditional rewriter, a let-abstraction clause processor, and a clause
     processor that quickly removes irrelevant parts of a clause during mutual
     inductions using @('tools/flag.lisp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "hdwallet::crypto-hdwallet"
                           "Cryptocurrency Hierarchical Deterministic Wallet"))

   (xdoc::p
    "This is a simple proof of concept of
     a hierarchical deterministic wallet for cryptocurrencies,
     which makes use of the "
    (xdoc::seetopic "crypto::cryptography" "cryptographic") ", "
    (xdoc::seetopic "bitcoin::bitcoin" "Bitcoin") ", and "
    (xdoc::seetopic "ethereum::ethereum" "Ethereum") " libraries.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "File-io-light library")

   (xdoc::p "A new library, @('file-io-light') has been added.  It aims to
   provide rules about basic input/output operations on files, while being as
   lightweight as possible.  See the directory
   @('kestrel/file-io-light').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Library-wrappers library")

   (xdoc::p "A new library, @('library-wrappers'), has been added. It contains
   books that aim to improve other libraries by including them and then
   disabling or replacing rules that may be problematic. See the directory
   @('kestrel/library-wrappers').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Lists-light library")

   (xdoc::p "A new library, @('lists-light') has been added.  It aims to
   provide basic reasoning about lists while being as lightweight as possible.  See
   the directory @('kestrel/lists-light').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Prime-fields library")

   (xdoc::p "A new library, @('prime-fields') has been added.  It contains a
   formalization of prime fields and associated operations.  A prime field is a
   finite field consisting of the integers modulo some prime. See the directory
   @('kestrel/prime-fields').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/system" "Standard System Library"))

   (xdoc::p
    "A new library for standard system utilities has been started.
     This is currently mostly under the Kestrel books,
     but it will be gradually moved directly under @('std/system').
     This new library is being populated
     with existing utilities factored out of
     some Kestrel Books with system utilities,
     as well as with some new utilities.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/testing" "Standard Testing Library"))

   (xdoc::p
    "A new library for standard testing utilities has been started.  The
     contents of the files @('misc/assert.lisp') and
     @('misc/eval.lisp') have been moved here (with the same names),
     while the two files under @('misc/') have been turned into
     relocation stubs.  The utilities in those two files have been moved to new
     individual files for greater modularity.  Some new testing utilities have
     been added to this new library as well.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/typed-alists"
                             "Standard Typed Alists Library"))

   (xdoc::p
    "A new library has been added,
     to collect recognizers and theorems for typed alists,
     i.e. alists whose keys and values have specified types.
     This is analogous to @(csee std/typed-lists).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Changes to Existing Libraries")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "abnf::abnf" "ABNF Library"))

   (xdoc::p
    "Some functions have been improved slightly.")

   (xdoc::p
    "Some theorems have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "aignet" "Aignet Library"))

   (xdoc::p
    "Added @('centaur/aignet/cube-sat.lisp'), containing utilities for checking
     satisfiability using @(see satlink) of a cube of aignet literals, possibly
     after applying combinational-equivalence-preserving transformations.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "apply$" "Apply$") " Books")

; The timings discussed below were reported as follows, before and after the
; change, respectively, on Matt Kaufmann's Mac.

; 1662.81 seconds realtime, 1660.71 seconds runtime
; (234,962,012,832 bytes allocated).

; 178.47 seconds realtime, 174.30 seconds runtime
; (47,399,184,272 bytes allocated).

   (xdoc::p
    "The proof of lemma @('apply$-prim-meta-fn-correct') is much faster in the
    @('\"apply-prim\"') books in directories @('\"system/apply/\"'),
    @('\"projects/apply-model/\"'), and @('\"projects/apply-model-2/\"').  In
    particular, the time for proving that lemma in
    @('\"projects/apply-model-2/apply-prim.lisp\"') has been measured (on a
    Mac) at just under 3 minutes after the change but at 27.7 minutes before
    the change.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "apt::apt" "APT"))

   (xdoc::p
    "A new transformation, @(tsee apt::casesplit),
     has been added to rephrase a function by cases.")

   (xdoc::p
    "A new transformation, @(tsee apt::isodata),
     has been added to transform data between isomorphic representations.")

   (xdoc::p
    "@(tsee apt::parteval) now provides better support
     for recursive functions whose static arguments
     do not change across recursive calls.
     @(tsee apt::parteval) has also been extended to support "
    (xdoc::seetopic "apt::untranslate-specifier" "untranslate specifiers")
    ".")

   (xdoc::p
    "@(tsee apt::restrict) now supports reflexive functions,
     i.e. functions that occur in their termination theorem.")

   (xdoc::p
    "An input has been added to @(tsee apt::tailrec) to control whether
     the wrapper function is generated or not.")

   (xdoc::p
    "A table of APT defaults has been started.
     See @('kestrel/apt/utilities/defaults-table.lisp').")

   (xdoc::p
    "New APT-specific XDOC constructors have been added.
     Some APT-specific XDOC constructors have been extended and improved.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arithmetic-3")

   (xdoc::p "The inclusion of @('arithmetic-3/floor-mod/mod-expt-fast') in
   @('arithmetic-3/top') has been commented out to prevent clashes with
   @('arithmetic-5').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Arithmetic-5")

   (xdoc::p "The inclusion of @('arithmetic-5/lib/floor-mod/mod-expt-fast') in
   @('arithmetic-5/lib/floor-mod/top'), which is in turn included by
   @('arithmetic-5/top'), has been commented out to prevent clashes with
   @('arithmetic-3').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "bitcoin::bitcoin" "Bitcoin Library"))

   (xdoc::p
    "Some theorems have been added.")

   (xdoc::p
    "Verified executable attachments have been added
     for some of the non-executable functions in the BIP 32 formalization.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "crypto::cryptography" "Cryptographic Library"))

   (xdoc::p
    "A " (xdoc::seetopic "ecurve::elliptic-curves" "sub-library for elliptic curves")
    " has been added,
     which currently contains all the secp256k1 domain parameters,
     and fixtypes for secp256k1 field elements, points, and keys.
     The parameters and the fixtypes that were previously part of the "
    (xdoc::seetopic "ecurve::secp256k1-interface"
                  "elliptic curve secp256k1 interface")
    " have been removed from that interface,
     which now includes the domain parameters and the fixtypes
     from the new sub-library.")

   (xdoc::p
    "A " (xdoc::seetopic "ecdsa::elliptic-curve-digital-signature-algorithm"
		       "sub-library for ECDSA")
    " (Elliptic Curve Digital Signature Algorithm)
     has been added, which now contains the secp256k1 signing interface,
     which was previously part of the "
    (xdoc::seetopic "ecurve::secp256k1-interface"
                  "elliptic curve secp256k1 interface") ".")

   (xdoc::p
    "A sub-library has been added that includes formal specifications for the
    SHA-2 hash functions: SHA-224, SHA-256, SHA-384, and SHA-512.  The new
    sub-library is in @('kestrel/crypto/sha-2/').")

   (xdoc::p
    "A " (xdoc::seetopic "keccak::keccak" "sub-library for KECCAK / SHA-3 hash functions")
     " has been added.")

   (xdoc::p
    "A sub-library has been added that includes formal specifications for
    HMAC-SHA-256 and HMAC-SHA-512, i.e., for the HMAC keyed-hash message
    authentication code, using either SHA-256 or SHA-512 as the underlying hash
    function.  The new sub-library is in @('kestrel/crypto/hmac/').")

   (xdoc::p
    "A sub-library for Password-Based Key Derivation Function 2 (PBKDF2)
     as specified by RFC 8018, and specialized to use HMAC SHA-512,
     has been added.
     See @(tsee kdf::pbkdf2-hmac-sha-512).")

   (xdoc::p
    "A sub-library has been added that includes formal specifications for
    several common padding operations used in cryptography.  The new
    sub-library is in @('kestrel/crypto/padding/').")

   (xdoc::p
    "A macro @(tsee crypto::definterface-hash) has been added
     to introduce interfaces of hash functions.")

   (xdoc::p
    "A macro @(tsee crypto::definterface-hmac) has been added
     to introduce interfaces of HMAC functions.")

   (xdoc::p
    "A macro @(tsee crypto::definterface-pbkdf2) has been added
     to introduce interfaces of PBKDF2 functions.")

   (xdoc::p
    "A macro @(tsee crypto::definterface-encrypt-block) has been added
     to introduce interfaces of block encryption/decryption functions.")

   (xdoc::p
    "A macro @(tsee crypto::definterface-encrypt-init) has been added
     to introduce interfaces of encryption/decryption functions
     that use initialization vectors
     (as in certain block cipher modes of operation).")

   (xdoc::p
    "Interfaces have been introduced (via @(tsee crypto::definterface-hash))
     for the hash functions
     Keccak-256, Keccak-512, RIPEMD-160, SHA-256, and SHA-512.
     These supersede the previously existing placeholders
     for Keccak-256, RIPEMD-160, and SHA-256, which have been removed.")

   (xdoc::p
    "Interfaces have been introduced (via @(tsee crypto::definterface-hmac))
     for the HMAC functions HMAC-SHA-256 and HMAC-SHA-512.
     These supersede the previously existing placeholder
     for HMAC-SHA-512, which has been removed.")

   (xdoc::p
    "Interfaces have been introduced (via @(tsee crypto::definterface-pbkdf2))
     for the PBKDF2 functions HMAC-SHA-256 and PBKDF2 HMAC-SHA-512.
     These supersede the previously existing placeholder
     for PBKDF2 HMAC-SHA-512, which has been removed.")

   (xdoc::p
    "Interfaces have been introduced
     (via @(tsee crypto::definterface-encrypt-block))
     for the AES-128, AES-192, and AES-256 block ciphers.")

   (xdoc::p
    "Interfaces have been introduced
     (via @(tsee crypto::definterface-encrypt-init))
     for the AES-128 CBC PKCS7, AES-192 CBC PKCS7, and AES-256 CBC PKCS7
     ciphers (CBC mode, PKCS7 padding).")

   (xdoc::p
    "The `placeholder' for elliptic curve secp256k1
     has been turned into an `interface' for elliptic curve secp256k1,
     consistently with the changes above.
     There are no more cryptographic `placeholders',
     but `interfaces' instead.
     Their structure is quite similar,
     but the nomenclature indicates a more permanent status.")

   (xdoc::p
    "The "
    (xdoc::seetopic "ecurve::secp256k1-interface"
                  "elliptic curve secp256k1 interface")
    " has been extended with an (abstract) signing operation.")

   (xdoc::p
    "Executable attachments have been added for
     the Keccak-256 interface that operates on bytes,
     the SHA-256 interface that operates on bytes,
     the HMAC-SHA-512 interface,
     the PBKDF2 HMAC-SHA-512 interface,
     the secp256k1 interface, and
     the secp256k1 ECDSA interface.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "ethereum::ethereum" "Ethereum Library"))

   (xdoc::p
    "A function to construct signed transactions has been added.")

   (xdoc::p
    "Functions to calculate an account address
     from a public key and from a private key (via its public key)
     have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "event-macros" "Event Macros Library"))

   (xdoc::p
    "Utilities for applicability conditions have been added.")

   (xdoc::p
    "XDOC constructors for documenting the implementation of event macros
     have been added.")

   (xdoc::p
    "More XDOC constructors for documenting event macros at the user level
     have been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "fty" "Fixtype Definition Library"))

   (xdoc::p
    "The @(tsee fty::defbyte) macro has been improved
     to generate additional theorems.")

   (xdoc::p
    "The @(tsee fty::defbytelist) macro has been improved
     to generate additional theorems.")

   (xdoc::p
    "The @(tsee fty::defset) macro has been improved
     to generate additional theorems.
     It has also been extended with an option @(':elementp-of-nil'),
     similar to @(tsee std::deflist),
     which results in some better theorems when supplied.")

   (xdoc::p
    "A new macro @(tsee fty::deffixequiv-sk) has been added
     to automate the proof of @(tsee fty::deffixequiv) theorems
     for @(tsee defun-sk) (including @(tsee std::define-sk)) functions.")

   (xdoc::p
    "A new macro @(tsee fty::defflatsum) has been added
     to introduce ``flat'' (i.e. not tagged) sums of disjoint types.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "gl::gl" "GL"))

   (xdoc::p
    "Changed accumulated-persistence-style profiling so that it doesn't count
     the frames contained in nested applications of a rule multiple times
     toward that rule's frame count.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "java::java" "Java Library"))

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "java::atj" "ATJ, the Java Code Generator for ACL2"))

   (xdoc::p
    "The implementation of ATJ has been improved
     to use a more general abstract syntax and pretty-printer for Java
     (which are currently part of the implementation of ATJ),
     instead of writing directly to the output channel piecewise.
     This provides more flexibility, and the ability to have more code
     in logic mode and guard-verified.")

   (xdoc::p
    "ATJ has been extended with an option to generate Java code
     according to a shallow embedding approach,
     besides the previous deep embedding approach.")

   (xdoc::p
    "ATJ has been extended with an option to generate Java code
     under the assumption that the guards are always satisfied.
     This option should be used only with guard-verified ACL2 code
     and with external Java code that calls the generated Java code
     always with values that satisfy the guards.")

   (xdoc::p
    "ATJ has been extended with the ability to generate Java code
     that operates on narrower types than the one for all ACL2 values.
     This ability is available in the shallow embedding approach,
     when guards are assumed satisfied.")

   (xdoc::p
    "ATJ has been extended with the ability to generate Java code
     that uses Java primitive values and operations.
     This ability is available in the shallow embedding approach,
     when guards are assumed satisfied.")

   (xdoc::p
    "ATJ has been extended with the ability to generate Java code
     that uses Java primitive arrays and operations,
     and to destructively update arrays.
     This ability is available in the shallow embedding approach,
     when guards are assumed satisfied.")

   (xdoc::p
    "ATJ has been extended with the ability to generate Java loops
     from tail-recursive ACL2 functions.
     This ability is available in the shallow embedding approach,
     when guards are assumed satisfied.")

   (xdoc::p
    "A comprehensive tutorial on ATJ has been started.
     It is available at @(tsee java::atj-tutorial).")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "java::aij"
                             "AIJ, the Deep Embedding of ACL2 into Java"))

   (xdoc::p
    "The return types of some of the methods that provide
     native Java implementation of the ACL2 primitive functions
     have been made more precise than the general type @('Acl2Value').
     For instance, the method for @(tsee equal)
     now returns @('Acl2Symbol').")

   (xdoc::p
    "Some of the native Java implementations of the ACL2 primitive functions
     have been optimized.")

   (xdoc::p
    "Variant native Java implementations of the ACL2 primitive functions
     have been added that operate
     on narrower types than the one for all ACL2 values.
     These are used by ATJ-generated code that operates on narrower types
     (see release notes about ATJ).")

   (xdoc::p
    "Native Java implementations of a few more ACL2 built-in functions
     have been added.")

   (xdoc::p
    "The documentation of AIJ has been extended and improved.
     In particular, explicit preconditions have been added for public methods,
     and explicit invariants have been added for non-public fields
     and for arguments and results of non-public methods.")

   (xdoc::p
    "A number of JUnit unit tests have been added
     for some of the AIJ Java code.
     More unit tests are planned.")

   ;;;;;;;;;;;;;;;;;;;;

   (xdoc::h5 (xdoc::seetopic "java::language" "Java Language Formalization"))

   (xdoc::p
    "An ABNF grammar has been added for the whole Java language,
     consisting of the lexical and syntactic sub-grammars
     from the Java language specification.
     The grammar files have been parsed with "
    (xdoc::seetopic "abnf::grammar-parser" "the verified ABNF grammar parser")
    ", obtaining a formal representation of the grammar of Java,
     which can be used to formally specify. at a very high and assured level,
     the concrete syntax of Java.
     Various properties of the thus-obtained grammar representation (e.g. "
    (xdoc::seetopic "abnf::closure" "closure")
    ") have been proved, for validation.")

   (xdoc::p
    "A model of Java Unicode characters has been added,
     along with a model of their ASCII subset.")

   (xdoc::p
    "Models have been added
     of the null and boolean literals,
     of (non-restricted and restricted) keywords,
     and of identifiers.
     The consistency of these models with the grammar (see above)
     has been proved.")

   (xdoc::p
    "Models have been added
     of the decimal, hexadecimal, octal, and binary integer literals.
     Abstract models have been added
     of the floating-point literals.
     Models have been added
     of the character and string literals.")

   (xdoc::p
    "A model of the processing of Unicode escapes has been added.
     This is Java's first lexical translation steps.")

   (xdoc::p
    "Models have been added of all the boolean and integer operations,
     as well as of all the primitive conversions on integral values.
     Abstract models have also been added of all the floating-point operations,
     as well as of all the primitive conversions
     involving floating-point values.")

   (xdoc::p
    "A model of (opaque) pointers has been added.
     A model of reference values (consisting of pointers and a null reference)
     has been added.
     A model of all values, consisting of primitive and reference values,
     has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Kestrel Utilities")

   (xdoc::p
    "Note that some of the books below are not as polished as they could be.
    Such books contain the text @('STATUS: IN-PROGRESS') near the top of the
    file.")

   (xdoc::p
    "A new book, @('kestrel/utilities/conjunctions') contains
     utilities for manipulating conjunctions.")

   (xdoc::p
    "A new book, @('kestrel/utilities/declares0') contains
     utilities for manipulating @(tsee declare)s .")

   (xdoc::p
    "A new book, @('kestrel/utilities/def-constant-opener')
    contains a utility that generates an opener theorem for a function when all
    arguments are constant (this is used by Axe).")

   (xdoc::p
    "A new book, @('kestrel/utilities/defopeners') contains a
    utility for making opener rules for recursive functions.")

   (xdoc::p
    "A new book, @('kestrel/utilities/deftest'), contains a utility,
     @('deftest') for isolating tests and running them with extensive guard
     checking.")

   (xdoc::p
    "A new book, @('kestrel/utilities/defthm-events') contains
    utilities for processing @(tsee defthm) forms.")

   (xdoc::p
    "A new book, @('kestrel/utilities/defun-events') contains
    utilities for processing @(tsee defun) forms.")

   (xdoc::p
    "A new book, @('kestrel/utilities/disables') disables some
    built-in functions that may be convenient to have disabled from the
    start.")

   (xdoc::p
    "A new book, @('kestrel/utilities/doublets2') contains
    utilities that deal with doublets (true lists of length 2).")

   (xdoc::p
    "A new book, @('kestrel/utilities/equal-of-booleans'), contains
     rules to break an equality of two booleans into the equivalent conjunction
     of two implications.")

   (xdoc::p
    "A new book, @('kestrel/utilities/erp') contains utilities
    for returning errors (which are often assigned to a variable called @('erp').")

   (xdoc::p
    "A new book, @('kestrel/utilities/forms') contains basic
    utilities about forms that look like function calls.")

   (xdoc::p
    "A new book, @('kestrel/utilities/keyword-value-lists2')
    contains utilities about keyword-value-lists.")

   (xdoc::p
    "A new book, @('kestrel/utilities/make-and') contains a
    utility to make an untranslated conjunction.")

   (xdoc::p
    "A new book, @('kestrel/utilities/make-and-nice') contains a
    utility to make a, possibly simplified, untranslated conjunction.")

   (xdoc::p
    "A new book, @('kestrel/utilities/make-or') contains a
    utility to make an untranslated disjunction.")

   (xdoc::p
    "A new book, @('kestrel/utilities/make-or-nice') contains a
    utility to make a, possibly simplified, untranslated disjunction.")

   (xdoc::p
    "A new book, @('kestrel/utilities/my-get-event') contains a utility
    to get the (untranslated) event that introduced a function.")

   (xdoc::p
    "A new book, @('kestrel/utilities/pack') contains utilities for
    making symbols from strings, natural numbers, characters, and other
    symbols.")

   (xdoc::p
    "A new book,
    @('kestrel/utilities/remove-duplicates-equal-dollar') contains a
    utility to remove duplicates, keeping the first of each set.")

   (xdoc::p
    "A new book, @('kestrel/utilities/smaller-termp'), contains
     a utility to compare the sizes of terms.")

   (xdoc::p
    "A new book, @('kestrel/utilities/substitution') contains
   utilities that perform substitution.")

   (xdoc::p
    "A new book, @('kestrel/utilities/terms') contains various
    utilities for manipulating terms.")

   (xdoc::p
    "A new book, @('kestrel/utilities/world') contains utilities
    for querying the ACL2 logical world.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "list-utilities" "Kestrel List Utilities"))

   (xdoc::p
    "A theorem about @(tsee prefixp) has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "set::theorems-about-osets" "Kestrel Oset Theorems"))

   (xdoc::p
    "A theorem has been added.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Pseudo-good-world")

   (xdoc::p
    "Some functions have been factored out of the file
     @('[book]/system/pseudo-good-worldp.lisp'),
     and put into new individual files,
     for greater modularity.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "remove-hyps" "Remove-hyps utility"))

   (xdoc::p
    "Now, @(tsee remove-hyps) succeeds when applied to a call of @(tsee thm)
    whose formula is not in the form of a valid rewrite rule.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/alists" "Standard Association Lists Library"))

   (xdoc::p
    "The functions @(tsee alist-map-keys) and @(tsee alist-map-vals)
     have been moved to @('std/alists/')
     from @('kestrel/utilities/alists/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/basic" "Standard Basic Library"))

   (xdoc::p
    "The function @(tsee pos-fix),
     along with its accompanying theorems and XDOC topic,
     has been moved from @('centaur/fty/basetypes.lisp')
     to a new file @('std/basic/pos-fix.lisp').")

   (xdoc::p
    "The function @(tsee symbol-package-name-lst)
     has been moved to the Std extensions in the Kestrel Books,
     under @('kestrel/std/basic/').")

   (xdoc::p
    "The function @(tsee symbol-package-name-non-cl),
     originally called @('symbol-package-name-safe') but now renamed,
     has been moved to the Std extensions in the Kestrel Books,
     under @('kestrel/std/basic/').")

   (xdoc::p
    "The functions @(tsee organize-symbols-by-name)
     and @(tsee organize-symbols-by-pkg)
     has been moved to the Std extensions in the Kestrel Books,
     under @('kestrel/std/basic/').")

   (xdoc::p
    "A variant @(tsee mbt$) of @(tsee mbt) has been introduced,
     which requires the argument to be just non-@('nil')
     instead of exactly @('t').
     This is in the Std extensions in the Kestrel Books,
     under @('kestrel/std/basic/').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/lists" "Standard Lists Library"))

   (xdoc::p
    "A file @('union.lisp') has been added
     with theorems about @(tsee union-equal).")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "stobjs::std/stobjs" "Standard STOBJs Library"))

   (xdoc::p
    "The theorems about range equivalences in
     @('std/stobjs/updater-independence.lisp') have been somewhat improved and
     a new utility @('def-range-equiv') added to allow defining new types of
     equivalences over ranges of indices.")

   (xdoc::p
    "A new book @('std/stobjs/nicestobj.lisp') defines @('defnicestobj'), a
     utility for defining a stobj with non-interference theorems about its
     accessors and updaters in the style discussed in @(see
     stobjs::stobj-updater-independence), with accessors that apply fixing
     functions to provide unconditionally well-typed results.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/strings" "Standard Strings Library"))

   (xdoc::p
    "A variant @(tsee str::strtok!) of @(tsee str::strtok) has been added,
     which does not treat contiguous delimiters as one.
     This is under the Std extensions in the Kestrel Books.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std/typed-lists" "Standard Typed Lists Library"))

   (xdoc::p
    "A file for lists of strings and symbols has been added.
     The recognizer has been factored out of
     @('system/pseudo-good-worldp.lisp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "std::std/util" "Standard Utilities Library"))

   (xdoc::p
    "A new book @('std/util/defret-mutual-generate') provides a utility "
    (xdoc::seetopic "std::defret-mutual-generate" "defret-mutual-generate")
    " intended for generating mutually-inductive theorems over large mutual
     recursions by applying a set of rules referencing the @(see define)
     formals and returns to determine what hypotheses to assume and conclusions
     to prove about each function in the mutual recursion.")

   (xdoc::p
    "@(csee std::defret) now substitutes the list of return value names for
     symbols named @('<VALUES>') in the body and hints.")

   (xdoc::p
    "A new macro @(tsee defarbrec) (for `define arbitrary recursion')
     has been added, to introduce recursive functions
     without having to prove termination right away.
     There exist similar macros in the community books,
     but the specifics of this new macro are motivated for use with "
    (xdoc::seetopic "apt::apt" "APT")
    ". See the `Related Tools' section
     of the documentation of @(tsee defarbrec) for more information.
     This macro is currently in the Std/util extensions in the Kestrel Books,
     but could be moved to @('std/util') at some point.")

   (xdoc::p
    "A new macro @(tsee std::deffixer) has been added
     that automates the definition of fixing functions,
     and the generation of theorems about them,
     according to a common pattern.
     The macro can be extended to cover variations in the pattern if needed.
     This can be used as a building block
     for extending @(tsee fty::deffixtype) to generate
     not only the equivalence, but also the fixer for the fixtype.
     This macro is currently in the Std/util extensions in the Kestrel Books,
     but could be moved to @('std/util') at some point.")

   (xdoc::p
    "A new macro @(tsee defiso) has been added,
     to establish isomorphic mappings by verification.")

   (xdoc::p
    "A new macro @(tsee defmax-nat) has been added,
     to introduce functions to return maxima of sets of natural numbers.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Tools")

   (xdoc::p
    "The tool @(tsee remove-hyps) no longer causes an error when the number of
     prover steps exceeds the value of @('*default-step-limit*') (which is
     @(`*default-step-limit*`)).  Thanks to Mihir Mehta for reporting this bug.
     @(tsee Remove-hyps) also avoids skipping proofs, which can lead to false
     ``theorems''.  Thanks to Stephen Westfold for reporting this issue.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 "Toothbrush")

   (xdoc::p
    "Warnings have been eliminated when creating the file
    @('books/system/toothbrush/defined-syms.lsp').")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "x86isa::x86isa" "X86ISA"))

   (xdoc::p
    "The following instructions have been added to the model:")
   (xdoc::ul
    (xdoc::li "@('MOV moffs8, AL')")
    (xdoc::li "@('MOV moffs16, AX')")
    (xdoc::li "@('MOV moffs32, EAX')")
    (xdoc::li "@('MOV moffs64, RAX')")
    (xdoc::li "@('SHLD r/m16, r16, imm8')")
    (xdoc::li "@('SHLD r/m32, r32, imm8')")
    (xdoc::li "@('SHLD r/m64, r64, imm8')")
    (xdoc::li "@('SHLD r/m16, r16, CL')")
    (xdoc::li "@('SHLD r/m32, r32, CL')")
    (xdoc::li "@('SHLD r/m64, r64, CL')")
    (xdoc::li "@('SHRD r/m16, r16, imm8')")
    (xdoc::li "@('SHRD r/m32, r32, imm8')")
    (xdoc::li "@('SHRD r/m64, r64, imm8')")
    (xdoc::li "@('SHRD r/m16, r16, CL')")
    (xdoc::li "@('SHRD r/m32, r32, CL')")
    (xdoc::li "@('SHRD r/m64, r64, CL')"))

   (xdoc::p
    "The @('def-inst') macro has been extended
     to generate more boilerplate code.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h4 (xdoc::seetopic "xdoc" "XDOC"))

   (xdoc::p
    "A new generic composite constructor has been added,
     namely @(tsee xdoc::ahref).")

   (xdoc::p
    "The generic composite constructor @('xdoc::seeurl')
     has been renamed to @(tsee xdoc::seetopic).
     The previous name is still temporarily available as a synonym,
     for compatibility with existing uses.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Licensing Changes")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Build System Updates")

   (xdoc::p
    "The `@('basic')' target in @('GNUmakefile') now certifies
     @('projects/apply/top.lisp'), as is necessary for using @(tsee defun$) or
     @(tsee defwarrant).")

   (xdoc::p
    "Modified custom makefiles @('books/projects/apply-model/Makefile') and
     @('books/projects/apply-model-2/Makefile') to avoid apparent mishandling of
     dependency analysis.")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Testing")

   ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

   (xdoc::h3 "Miscellaneous")

   (xdoc::p
    "Some @(see xdoc) string processing has been made a bit more efficient.")

   (xdoc::p
    "It was possible for some web-based @(see xdoc) manual pages to be
     mysteriously empty due to control characters in the source documentation.
     It is now checked before saving a web-based manual that the :short
     and :long strings, when supplied, consist solely of standard
     characters (see @(see standard-char-p)), except that tabs are also
     permitted.")

   (xdoc::p
    "Supporting materials for ACL2 Workshop 2020 have been added.  They are in
    directory @('workshops/2020/'); see the @('README') file there.")

   ))

(defxdoc note-8-2-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in <h3>..</h3>
; tags (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  <h4>Your Library Title</h4>
;  <p>Details go here.</p>

; If you are stuck, see comments in previous (defxdoc note-xxx-books ...).

  :parents (note-8-2 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 8.2"

  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 8.1 and 8.2.</p>

 <p>See also @(see note-8-2) for the changes made to ACL2 itself.  For
 additional details, you may also see the raw <a
 href='https://github.com/acl2/acl2/commits/master'>commit log</a>.</p>

 <h3>New Libraries</h3>

 <h4>Kestrel Alist Utilities</h4>

 <p>Added an operation @(tsee remove-assocs), which generalizes @(tsee
 remove-assoc) from single keys to lists of keys.</p>

 <h4><see topic='@(url crypto::cryptography)'>Cryptography</see></h4>

 <p>Started a library with placeholders for cryptographic functions that will
 be eventually replaced with complete specifications of those functions.</p>

 <h4>Declarative Definitions of Maxima</h4>

 <p>Added a macro @(tsee defmax-nat) to declaratively define the maximum of a
 set of natural numbers.</p>

 <h4><see topic='@(url event-macros)'>Event Macros</see></h4>

 <p>Started a library of concepts and utilities to develop event
 macros (i.e. macros at the event level) more quickly and consistently.</p>

 <p>This library includes some XDOC constructor utilities for the reference
 documentation of event macros.</p>

 <p>This library also includes functions to process inputs common to multiple
 event macros.</p>

 <h4>Graphviz</h4>

 <p>Added a book @('centaur/misc/graphviz.lisp') defining a syntax tree
 for the Graphviz @('.dot') file syntax and a printer for that syntax.</p>

 <h4><see topic='@(url irv::instant-runoff-voting)'>Instant Run-Off Voting</see></h4>

 <p>Formalized an instant run-off voting scheme and proved that it
 meets certain fairness criteria.</p>

 <h4>Integer Arithmetic</h4>

 <p>A library for integer arithmetic has been added at
 @('kestrel/utilities/integer-arithmetic').</p>

 <h4><see topic='@(url java::java)'>Java</see></h4>

 <p>Added a library for Java-related formalizations and tools, including:</p>

 <ul>

 <li><see topic='@(url java::aij)'>AIJ (<b>A</b>CL2 <b>I</b>n
 <b>J</b>ava)</see>, a deep embedding in Java of an executable,
 side-effect-free, non-stobj-accessing subset of the ACL2 language without
 guards.</li>

 <li><see topic='@(url java::atj)'>ATJ (<b>A</b>CL2 <b>T</b>o
 <b>J</b>ava)</see>, a simple Java code generator that turns ACL2 functions
 into AIJ representations that are evaluated by the AIJ interpreter.</li>

 <li>A <see topic='@(url java::language)'>formalization</see> in ACL2 of some
 aspects of the Java language.</li>

 </ul>

 <h4><see topic='@(url omap::omaps)'>Omaps</see></h4>

 <p>Added a library for omaps (ordered maps), analogous to @(csee
 std/osets).</p>

 <h3>Changes to Existing Libraries</h3>

 <h4><see topic='@(url aignet::aignet)'>Aignet library</see></h4>

 <p>Improved the @(see aignet::constprop) transform so that it canonicalizes
 inputs known to be equivalent or opposite to each other, not just to
 constants.  Added @(see aignet::obs-constprop) that combines this
 with the existing observability transform, which works better than running
 the two transforms separately.</p>

 <h4><see topic='@(url apt::apt)'>APT</see></h4>

 <p>Slightly extended the applicability of the @(tsee apt::tailrec)
 transformation, by relaxing a requirement on the function to be
 transformed.</p>

 <p>Improved and extended some documentation.</p>

 <p>Added some XDOC constructor utilities tailored to APT transformations.</p>

 <h4><see topic='@(url bitcoin::bitcoin)'>Bitcoin</see></h4>

 <p>Replaced uses of @(tsee ubyte8) and @(tsee ubyte8-list) with @(tsee byte)
 and @(tsee byte-list).</p>

 <p>Moved the previous placeholders for cryptographic functions into <see
 topic='@(url crypto::cryptography)'>a new library</see>.</p>

 <p>Added a formalization of BIPs (Bitcoin Improvement Proposal) 32, 39, 43,
 and 44 for hierarchical deterministic wallets.</p>

 <p>Improved the existing documentation.</p>

 <h4>Bytes</h4>

 <p>Added fixers @(tsee unsigned-byte-fix), @(tsee signed-byte-fix), @(tsee
 unsigned-byte-list-fix), and @(tsee signed-byte-list-fix) for @(tsee
 unsigned-byte-p), @(tsee signed-byte-p), @(tsee unsigned-byte-listp), and
 @(tsee signed-byte-listp).</p>

 <h4><see topic='@(url std::define)'>Define</see></h4>

 <p>Added support for configuration objects that can be used to specify some
 extended options.  Also added support for @(':verify-guards :after-returns')
 that indicates that guards are to be verified after the returns
 specifiers.</p>

 <h4><see topic='@(url rstobj::defrstobj)'>Defrstobj</see></h4>

 <p>Added support for defining universal accessor and updater functions.</p>

 <h4>Digits in Arbitrary Bases</h4>

 <p>The files @('kestrel/utilities/digits-any-base*.lisp') have been
 moved to a new subdirectory @('kestrel/utilities/digits-any-base/')
 and renamed.  Some files have been refactored into smaller files.</p>

 <p>Some theorems have been added.</p>

 <p>Added operations to group digits in a smaller base into digits in a larger
 base, and vice versa, in both big-endian and little-endian.</p>

 <p>The macro to generate additional return types for conversions from natural
 numbers to digits has been generalized and renamed.</p>

 <p>A macro @(tsee defdigits) has been added, to generate specialized versions
 of the conversion operations, and some theorems about them, for specific bases
 and specific recognizers and fixers of (lists of) digits.  Used this macro for
 some library fixtypes (e.g. bits and bytes as digits in base 2 and 256
 respectively).</p>

 <p>A macro @(tsee defdigit-grouping) has been added, to generate specialized
 versions of the digit grouping functions, and some theorems about them, for
 specific pair of bases such that the larger base is a positive power, greater
 than 1, of the smaller base.  Used this macro for some library fixtypes
 (e.g. to convert between bits and bytes).</p>

 <h4><see topic='@(url error-checking)'>Error-Checking Utilities</see></h4>

 <p>Added more error-checking functions.</p>

 <p>The files @('kestrel/utilities/error-checking*.lisp') have been
 moved to a new subdirectory @('kestrel/utilities/error-checking/')
 and renamed.  Some files have been refactored into smaller files.</p>

 <h4><see topic='@(url ethereum::ethereum)'>Ethereum</see></h4>

 <p>Replaced uses of @(tsee ubyte8), @(tsee ubyte8-list), @(tsee ubyte4), and
 @(tsee ubyte4-list) with @(tsee byte), @(tsee byte-list), @(tsee nibble), and
 @(tsee nibble-list).</p>

 <p>Modified the formalizations of RLP encoding and decoding to return an
 explicit error flag.  Added theorems showing that RLP encodings are decodable:
 RLP encoding is injective, and no valid encoding is a strict prefix of another
 one.  Added executable RLP decoders and proved them correct with respect to
 the ones declaratively defined as inverses of the RLP encoders.  Added the RLP
 tests from the Ethereum Wiki's page on RLP.</p>

 <p>Added a formalization of hex-prefix decoding, declaratively defined as the
 inverse of hex-prefix encoding.</p>

 <p>Added a formalization of Modified Merkle Patricia trees.</p>

 <p>Added a formalization of the database that underlies Modified Merkle
 Patricia trees.  This database is a finite map from Keccak-256
 hashes (i.e. byte arrays of length 32) to byte arrays.</p>

 <p>Added a formalization of the format of transactions and of their RLP
 encoding and decoding.</p>

 <p>Added several other theorems.  Improved some existing theorems.</p>

 <p>Improved some documentation.</p>

 <p>Moved the previous placeholders for cryptographic functions into <see
 topic='@(url crypto::cryptography)'>a new library</see>.</p>

 <h4>Filesystem Books</h4>

 <p>The filesystem books @('projects/filesystems/') have been
 substantially expanded; in particular, they now contain a new model which
 faithfully represents the state of a FAT32 disk image. More details about this
 work are available in the paper <i>Formalising Filesystems in the ACL2 Theorem
 Prover: an Application to FAT32</i>, to appear in the proceedings of
 ACL2-2018.</p>

 <p>Recent improvements to the filesystem books include proofs of correctness of
 filesystem representation transformations in terms of invertibility, and an
 expanded set of POSIX system calls verified through refinement.</p>

 <h4>FTY Type Definition Library</h4>

 <p>Added an option @(':non-emptyp') to @('fty::deflist') and @('std::deflist')
 to define list types that must contain at least one element.</p>

 <p>Added a book @('centaur/fty/typegraph.lisp') containing a utility that
 writes a Graphviz @('.dot') file showing an FTY type hierarchy.</p>

 <p>Added a book @('clause-processors/pseudo-term-fty') that supports
 for treating pseudo-terms as an FTY sum-of-products type; see @(see
 pseudo-term-fty).</p>

 <p>Collected several <see topic='@(url fty::fty-extensions)'>FTY
 extensions</see> under the <see topic='@(url acl2::kestrel-books)'>Kestrel
 Books</see>:</p>

 <ul>

 <li>A new macro @(tsee fty::deflist-of-len) that generates fixtypes for lists
 of specified lengths, based on existing fixtypes of lists of arbitrary
 lenghts (introduced via @(tsee fty::deflist)).</li>

 <li>A new macro @(tsee fty::defset) that generates fixtypes for @(csee
 std/osets) with elements of specified fixtypes.  This is analogous to @(tsee
 fty::deflist) and @(tsee fty::defalist).</li>

 <li>A new macro @(tsee fty::defomap) that generates fixtypes for <see
 topic='@(url omap::omaps)'>omaps</see> with keys and values of specified
 fixtypes.  This is analogous to @(tsee fty::deflist) and @(tsee
 fty::defalist).</li>

 <li>The @('acl2::defbyte') macro, which generated fixtypes and additional
 theorems for both bytes and lists of bytes, has been split into two macros
 @(tsee fty::defbyte), which generates a fixtype and some additional theorems
 for bytes, and @(tsee fty::defbytelist), which generates a fixtype and some
 additional theorems for lists of byte.</li>

 <li>A new macro @(tsee fty::deffixtype-alias) to introduce an ``alias'' of an
 existing fixtype, as well as of its recognizer, fixer, and equivalence.</li>

 <li>An existing fixtype @(tsee omap::map) for <see topic='@(url
 omap::omaps)'>omaps</see> with keys and values of any types.</li>

 <li>An existing fixtype @(tsee set::set) for @(csee std/osets) with elements
 of any types.</li>

 <li>An existing fixtype @(tsee nati) for natural numbers and infinity.</li>

 <li>New fixtypes @(tsee byte), @(tsee byte-list), @(tsee byte-list20), @(tsee
 byte-list32), and @(tsee byte-list64) for (unsigned 8-bit) bytes, true lists
 of bytes, and true lists of 20, 32, and 64 bytes.</li>

 <li>New fixtypes @(tsee nibble) and @(tsee nibble-list) for (unsigned 4-bit)
 nibbles and true lists of nibbles.</li>

 <li>A new fixtype @(tsee bit-list) for true lists of bits.</li>

 <li>Existing fixtypes @('ubyteN'), @('sbyteN'), @('ubyteN-list'), and
 @('sbyteN-list') for standard(ly named) fixtypes for unsigned or signed (true
 lists of) bytes of various sizes.</li>

 </ul>

 <h4><see topic='@(url ipasir::ipasir)'>Ipasir library</see></h4>

 <p>Used new ACL2 system features to fix the remaining known soundness bug and
 remove a trust tag.</p>

 <h4><see topic='@(url list-utilities)'>List Utilities</see></h4>

 <p>Added some theorems about functions on lists.</p>

 <h4>Profiling</h4>

 <p>Attempts to run @(tsee profile-acl2) or @(tsee profile-all) had failed, for
 ACL2 built on SBCL, with an obscure SBCL error message.  Now, the error
 message gives instructions for how to avoid the error by rebuilding SBCL from
 sources after doing a specified edit.  Thanks to Stas Boukarev for pointing to
 the appropriate SBCL source code line.</p>

 <h4>Quadratic Reciprocity</h4>

 <p>In @('projects/quadratic-reciprocity/'), certain include-books, namely
 those that bring in books from @('support/'), have been made local.  This follows
 the standard pattern of putting all proof work in separate \"support books\"
 which are included only locally in the main files.  (The main files simply
 re-iterate, redundantly, the events to be exported.)  If this change causes
 proof failures, and your development includes books such as
 @('projects/quadratic-reciprocity/fermat'), consider now also including the
 corresponding support books (e.g.,
 @('projects/quadratic-reciprocity/support/fermat')).  (Actually, to get
 broken proofs working again, it may suffice to include simpler books that were
 previously brought in via the support books, such as
 @('rtl/rel11/support/basic') or @('rtl/rel11/support/util').)</p>

 <h4>RAC: Restricted Algorithmic C</h4>

 <p>Minor modifications of @('projects/rac/') include a bug fix in the parser
 and a rewrite of @('examples/hello.cpp')
 (hat-tip to D. Hardin).</p>

 <h4>@(csee rtl)</h4>

 <p>A number of new lemmas have been added to @('rtl/rel11/lib/'), which were
 required in the verification of an Arm FPU currently under development.  This
 in turn required some minor modifications of @('projects/arm/*/').</p>

 <h4><see topic='@(url soft::soft)'>SOFT</see></h4>

 <p>The @(tsee soft::defun2), @(tsee soft::defchoose2), @(tsee
 soft::defun-sk2), and @(tsee soft::defun-inst) macros no longer include an
 explicit list of function parameters.  The function is implicitly
 parameterized over the function variables that it depends on.</p>

 <h4>@(csee std/alists)</h4>

 <p>Added a function @(tsee remove-assocs), moved from
 @('kestrel/utilities/').</p>

 <p>Added some theorems about @(tsee remove-assoc-equal), moved from
 @('kestrel/utilities/').</p>

 <h4>@(csee std/basic)</h4>

 <p>Added a recognizer @(tsee bytep) for ``standard'' (i.e. unsigned 8-bit)
 bytes, moved from @(csee std/io).</p>

 <p>Added a recognizer @(tsee nibblep) for ``standard'' (i.e. unsigned 4-bit)
 nibbles, moved from
 @('projects/oracle/stv-invariant-extraction-pitfall/alu.lisp').</p>

 <h4>@(csee std/io)</h4>

 <p>Added new lemmas to the <see topic='@(url combine-functions)'>Std/io
 byte-combining libraries</see>.</p>

 <p>Factored out the @(tsee bytep) predicate into a new file under @(csee
 std/basic).</p>

 <h4>@(csee std/lists)</h4>

 <p>The definition of function @(see list-fix) from
 @('\"books/std/lists/list-fix.lisp\"') has been incorporated into the ACL2
 sources in a way that minimizes changes to existing books.  See @(see
 note-8-2) for details.</p>

 <p>The built-in function @(tsee take) has been redefined exactly along the
 lines suggested by the theorem @('take-redefinition') that was previously
 introduced in @('\"books/std/lists/take.lisp\"').  This theorem has been now
 removed.  See @(see note-8-2) for details.</p>

 <h4>@(csee std/util)</h4>

 <p>Added macros @(tsee std::defthm-natp), @(tsee std::defthm-unsigned-byte-p),
 and @(tsee std::defthm-signed-byte-p), from the X86ISA model.</p>

 <h4><see topic='@(url string-utilities)'>String Utilities</see></h4>

 <p>Added new lemmas and generalized and improved some existing lemmas.</p>

 <p>Redefined more compactly the predicates in
 @('kestrel/utilities/string/char-kinds.lisp') via @(tsee
 str::defcharset).  Added a new predicate.</p>

 <p>Added functions @(tsee hexchars=>ubyte8) and @(tsee ubyte8=>hexchars) to
 convert between single bytes and pairs of hexadecimal digit characters;
 rephrased @(tsee ubyte8s=>hexchars) in terms of @(tsee ubyte8=>hexchars).
 Added functions @(tsee hexchars=>ubyte8s) and @(tsee hexstring=>ubyte8s),
 inverses of @(tsee ubyte8s=>hexchars) and @(tsee ubyte8s=>hexstring).</p>

 <h4>System Utilities</h4>

 <p>The new utility @(tsee sublis-expr+) replaces terms by variables even
 inside @('lambda') (@('let')) bodies.</p>

 <p>Several files @('kestrel/utilities/*.lisp') that contain system
 utilities have been moved to the subdirectory
 @('kestrel/utilities/system/').</p>

 <p>The utility, @(tsee directed-untranslate), has been improved in several
 ways, including more complete handling of @(tsee mv-let), @(tsee let*), @(tsee
 b*), @(tsee progn$), @(tsee er), @(tsee cw), and @(tsee mbe).</p>

 <p>For the event macro @(tsee orelse*), the default for the @(':expansion?p')
 argument has been changed from @('nil') to @('t'), for consistency with @(tsee
 orelse).</p>

 <p>Added utilities @(tsee macro-keyword-args) and @(tsee macro-keyword-args+)
 to retrieve an alist of the keyword arguments of a macro, associated to their
 default values.</p>

 <p>The file @('kestrel/utilities/system/event-forms.lisp') has been split,
 with material on lists of event forms put into the new file
 @('kestrel/utilities/system/event-form-lists.lisp').  When @('event-forms') is
 included, @(tsee std::deflist) is now no longer brought in, so
 @('std/util/deflist') may now need to be explicitly included in more
 places.</p>

 <h4><see topic='@(url use-termhint)'>Termhint utility</see></h4>

 <p>The @('use-termhint') utility has been moved to its own book
 @('std/util/termhints') from its former location at
 @('clause-processors/use-by-hint').</p>

 <p>Added a new utility, @(see function-termhint), for creating termhints from
 existing function definitions containing @(see hintcontext) annotations.</p>

 <h4>Typed List Utilities</h4>

 <p>Refactored the old file
 @('kestrel/utilities/typed-list-theorems.lisp') into separate files
 under a new directory @('kestrel/utilities/typed-lists').</p>

 <p>Added a recognizer @(tsee bit-listp) for true lists of bits, and associated
 theorems.</p>

 <h4><see topic='@(url x86isa)'>X86ISA</see></h4>

 <p>Finished adding support for 32-bit application-level execution for all the
 instructions, including the floating-point ones, supported by the model.</p>

 <p>Added support for enabling/disabling machine features that depend on CPUID
 flags.</p>

 <p>Detection of many decode-time exceptions is now done during opcode
 dispatch, as opposed to inside the instruction semantic functions.  This not
 only lets us catch exceptions early, but also allows us to specify them
 even if the semantic functions themselves are missing.</p>

 <p>Improved incrementing and decrementing of the stack pointer to be modular:
 64, 32, or 16 bits, based on the current mode and on the SS.B bit of the
 current stack segment.</p>

 <p>Modified the logical definitions of the x86 state (i.e., the abstract
 stobj).  Now, the x86 state accessor functions unconditionally return
 well-formed values and the x86 state updater functions return a well-formed
 state, provided that the initial state was well-formed; thus, constraints on
 the index (in case of array fields) and value being written have been
 eliminated.</p>

 <p>Improved the @('defthm-natp'), @('defthm-usb'), and @('defthm-sb')
 utilities to generate minimal and reliable hints for corollaries.  Improved
 the @('defthm-natp') utility to also generate a rewrite rule.  Extended
 @('defthm-natp') with the ability to turn on/off the generation of the type
 and linear corollaries, to modify their hypotheses, to supply more specific
 hints for the corollaries, and to specify @(':otf-flg'); these options are
 like the ones provided by @('defthm-usb') and @('defthm-sb').  Improved the
 @('defthm-usb') utility to also generate a linear linear saying that the value
 is greater than or equal to 0.  Renamed @('defthm-usb') and @('defthm-sb') to
 @('defthm-unsigned-byte-p') and @('defthm-signed-byte-p'), for consistency
 with @('defthm-natp').  Moved all three utilities to @(csee std/util).</p>

 <p>Extended top-level memory reading functions to take into account the R bit
 of code segment descriptors, when they access for reading (not execution) a
 code segment in 32-bit mode: in this case, if R = 0, the code segment is
 execute-only and thus reading data from it is not allowed.  Extended top-level
 memory functions to take into account the W bit of data segment descriptors,
 in 32-bit mode: if W = 0, the data segment is read-only and thus writing data
 to it is not allowed; writing to a code segment is not allowed either.</p>

 <p>Opcode maps are now represented using @(see fty::defprod)s, which makes it
 easier to operate on them in order to automatically generate dispatch
 functions and documentation, and to precompute some kinds of decoding
 information.</p>

 <p>Extended effective-to-linear address translation to check that the visible
 part of the DS, ES, FS, and GS segment registers does not contain a null
 segment selector.  A similar check on CS and SS is not needed because a null
 segment selector cannot be loaded into these two segment registers.</p>

 <p>Improved the `PUSH segment register' instruction to handle a 32-bit operand
 size as in modern processors: instead of zero-extending the 16-bit content of
 the segment register to 32 bits, now the model writes the low 16 bits, leaving
 the high 16 bits unchanged.</p>

 <p>Extended @(tsee x86isa::select-operand-size) to accommodate instructions
 that do not follow the ``normal'' rules.  The extended function has additional
 parameters, whose different values trigger the use of the non-``normal''
 rules.  Now many more instructions use this function, avoiding repeated blocks
 of identical codes in their semantic functions.</p>

 <p>Improved and extended some documentation.</p>

 <h4>XDOC Utilities</h4>

 <p>Improved the <see topic='@(url xdoc::constructors)'>XDOC constructors</see>
 to use a tree representation that is converted into a flat string only at the
 top level.  This enforces a better type discipline and facilitates future
 optimizations if needed.</p>

 <p>Introduced several additional constructors.</p>

 <p>Extended the documentation of the constructors.</p>

 <p>Moved the constructors to @('xdoc/constructors.lisp').</p>

 <h3>Licensing Changes</h3>

 <h3>Build System Updates</h3>

 <p>Added a feature to @('books/GNUMakefile') that allows books to specify
 dependencies on cert ACL2 system features, so that they will be automatically
 be recertified when such features are changed.  See @(see
 build::acl2-system-feature-dependencies).</p>

 <p>Added utilities @(see ifdef-define) and @(see ifdef-undefine) in
 @('books/build/ifdef.lisp') which set or unset environment variables while
 allowing the build system to correctly track them for its support of @(see
 ifdef) and @(see ifndef).</p>

 <p>Cleaned up the Perl scripts implementing <see topic='@(url build::cert.pl)'>cert.pl</see>,
 factoring them into several supporting libraries.</p>

 <h3>Testing</h3>

 <h3>Miscellaneous</h3>

 <p>We now avoid causing an error when building the manual in the case that the
 @('zip') program is not installed; that causes a warning instead.</p>

 ")

(defxdoc note-8-1-books

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in <h3>..</h3>
; tags (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  <h4>Your Library Title</h4>
;  <p>Details go here.</p>

; See also comments in (defxdoc note-8-0-books ...).

; Too trivial to mention in the xdoc string below:

; - Added a check in defopener -- actually, in supporting function
;   simplify-with-prover in books/misc/bash.lisp -- that :hints is indeed an
;   alist, to avoid an ugly raw Lisp error when that's not the case.

  :parents (note-8-1 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 8.1"

  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 8.0 and 8.1.</p>

 <p>See also @(see note-8-1) for the changes made to ACL2 itself.  For
 additional details, you may also see the raw <a
 href='https://github.com/acl2/acl2/commits/master'>commit log</a>.</p>

 <h3>New Libraries</h3>

 <p>A new regular expression library, @(see acre::acre), is available in
 @('books/centaur/acre/').  Compared to the implementation in
 @('projects/regex'), this version's features are less similar to GNU grep and
 somewhat more similar to Perl regular expressions.  However, it does not aim
 to be fully compatible, but to have a well-defined set of features with clean
 code that can be easily extended and behaves predictably (as much as possible,
 for regular expressions).</p>

 <p>Added PLTP(A), The Pure Lisp Theorem Prover, reimplemented in ACL2.  An
 ACL2 reconstruction of the 1973 Pure Lisp Theorem Prover (PLTP), the original
 ``Boyer-Moore theorem prover'' after which both NQTHM and ACL2 were modeled,
 is available in @('books/projects/pltpa/pltpa.lisp').  More importantly, a <a
 href='http://www.cs.utexas.edu/users/moore/best-ideas/pltp/index.html'>PLTP
 archive</a> has been set up.  That archive includes much original source
 material (e.g., scanned images of the 1973 POP-2 implementation of PLTP) as
 well as an extensive discussion of the differences between PLTP and PLTP(A),
 and an OCaml version of PLTP, named PLTA(O), by Grant Passmore.</p>

 <p>A new directory, @('books/projects/arm/'), contains proofs of correctness
 of the Floating-point operations of addition, multiplication, fused
 multiply-add, division, and square root, as implemented in the FPU of an Arm
 Cortex-A class high-end processor.</p>

 <p>Added utility @(see include-book-paths) to list paths via @(tsee
 include-book) down to a given book, which may be useful for reducing book
 dependencies.</p>

 <p>Added utility @(see apply-fn-if-known) to apply a function that might not
 exist; even the package for the function symbol might not exist.</p>

 <p>Added a fixer @(tsee integer-range-fix) for @(tsee integer-range-p), as
 well as a recognizer @(tsee integer-range-listp) and and a fixer @(tsee
 integer-range-list-fix) for true lists of @(tsee integer-range-p), all with
 accompanying theorems.</p>

 <p>Added a <see topic='@(url digits-any-base)'>library</see> to convert
 between natural numbers and their representations as lists of digits in
 arbitrary bases in big-endian and little-endian order.  Digits are natural
 numbers below the base.  There are variants for minimum-length,
 non-zero-minimum-length, and specified-length lists of digits.  The library
 includes, among others, theorems stating that the number-to-digits and
 digits-to-number conversions are mutual inverses in a suitable sense.</p>

 <p>Added a new utility, @(tsee skip-in-book), that wraps around a form to
 prevent its evaluation during book certification or inclusion.</p>

 <p>The new utility @(tsee defthm<w) will attempt to prove a theorem directly
 from previously-proved theorems.  It does this by generating suitable @(see
 hints) using the new utility, @(see previous-subsumer-hints).</p>

 <p>Added some utilities for building XDOC documentation.  The <see
 topic='@(url xdoc::constructors)'>XDOC constructors</see> are utilities to
 construct well-tagged XDOC strings via ACL2 function calls whose nesting
 structure mirrors the nesting of the XML.  @(tsee defxdoc+) extends @(tsee
 defxdoc) with additional conveniences.</p>

 <p>A new event, @(tsee defunt), is a variant of @(tsee defun) that uses
 termination theorems from a large set of @(see community-books) &mdash;
 namely, all books included in @('books/doc/top.lisp'), which is the book that
 creates the ACL2+Books manual &mdash; to generate termination proofs
 automatically.  Those proofs use @(':')@(tsee termination-theorem) @(see
 lemma-instance)s that reference @('defun') events in those included books.
 Several new supporting utilities are documented: @(tsee fms!-lst), which
 writes a list to a character output channel; @(tsee injections), which lists
 all maps from a domain to a range; @(tsee strict-merge-sort-<), which sorts without
 duplicates; and @(tsee subsetp-eq-linear), which is a linear-time subset test
 for sorted lists of symbols.</p>

 <p>Added a new macro @('defbyte') for introducing fixtypes for unsigned and
 signed bytes of specified sizes, as well as fixtypes of lists of such bytes,
 along with theorems relating the fixtype recognizers to the built-in binary
 predicates @(tsee unsigned-byte-p) and @(tsee signed-byte-p) and to the
 library binary predicates @(tsee unsigned-byte-listp) and @(tsee
 signed-byte-listp).</p>

 <p>Started a new library for <a href=\"https://ethereum.org\">Ethereum</a>.</p>

 <p>Started a new library for <a href=\"https://bitcoin.org\">Bitcoin</a>.</p>

 <p>A new book, @('clause-processors/bindinglist.lisp'), supports a meta-level
 structure for a list of bindings of variables to values, with functions that
 convert these to and from nests of lambdas and proofs that establish these
 functions' semantics with respect to an evaluator.</p>

 <h3>Changes to Existing Libraries</h3>

 <p>The behavior and code for the expander (see @(see defthm?)) have been
 improved in a few ways (some of them technical), as follows.</p>

 <ul>

 <li>A bug has been fixed that was preventing @(see hints) from being passed to
 the forcing round (if any).  An example may be found in the new book,
 @('misc/expander-tests.lisp').</li>

 <li>The deprecated @(tsee fmt) directives @('~p') and @('~q') have been
 replaced by @('~x') and @('~y'), respectively.</li>

 <li>Error messages have been improved for the function @('simplify-hyps') when
 there is a contradiction.</li>

 <li>The @(see state) globals @('tool2-result') and @('tool2-error') are no
 longer set.  (They appear to have been unused.)</li>

 <li>The functions @('tool2-fn'), @('tool2-fn-lst'), and @('simplify-hyps') now
 have a new final argument, @('ctx').  Also, the macro @('tool2') now has a
 @(':ctx') keyword argument.</li>

 </ul>

 <p>Updated the ACL2+books manual to accommodate the replacement of David
 Russinoff's online rtl manual by his upcoming Springer book.</p>

 <p>Improved @(tsee install-not-normalized) to handle cases in which
 recursively-defined functions have non-recursive normalized definitions.</p>

 <p>The @('misc/assert.lisp') book no longer includes @('misc/eval.lisp'),
 since tests about the @('misc/assert.lisp') utilities are now in a separate
 book @('misc/assert-tests.lisp').</p>

 <p>The @('misc/eval.lisp') utilities @(tsee ensure-error), @(tsee
 ensure-soft-error), @(tsee ensure-hard-error), @(tsee thm?), and @(tsee
 not-thm?)  have been renamed to @(tsee must-fail-with-error), @(tsee
 must-fail-with-soft-error), @(tsee must-fail-with-hard-error), @(tsee
 must-prove), and @(tsee must-not-prove).  The old names are still available as
 deprecated synonyms, which will be removed in one of the next releases.</p>

 <p>The old directory @('books/projects/masc/') has been replaced by the bew
 directory@('books/projects/rac/').  The reason is that our RTL modeling
 language now uses the register class templates of Algorithm C instead of those
 of SystemC, so the name <i>Modeling Algorithms in SystemC</i> now makes even
 less sense than it did; the best we could come up with as a replacement is
 <i>Restricted Algorithmic C</i>. </p>

 <p>The utility @(tsee make-flag) has a new keyword argument, @(':last-body'),
 to specify using the most recent @(see definition) rule for a function symbol
 instead of its original definition.</p>

 <p>Extended and simplified the <see topic='@(url
 defun-sk-queries)'>@('defun-sk') query utilities</see>.  The utilities now
 handle the recently introduced @(':constrain') option.  The utilities no
 longer build a record with all the information about the @(tsee defun-sk)
 function (whose fields can then be accessed); instead, now the utilities
 retrieve the various pieces of information directly.</p>

 <p>Extended the <see topic='@(url defchoose-queries)'>@('defchoose') query
 utilities</see> with a recognizer for symbols that name @(tsee defchoose)
 functions.</p>

 <p>Made several improvements to @(tsee directed-untranslate), including: avoid
 assertion errors that could occur when using @(tsee declare) forms with @(tsee
 let), @(tsee let*), or @(tsee mv-let) expressions: enhance insertion of
 appropriate @(tsee mv) calls; extend dropping of unused @(tsee let) bindings;
 avoid an assertion error with @('mv-let') expressions; and preserve basic uses
 of @(tsee b*).</p>

 <p>Removed the @('keywords-of-keyword-value-list') utility, because it is
 subsumed by the built-in @(tsee evens) utility.</p>

 <p>Extended the <see topic='@(url error-checking)'>error-checking
 utilities</see> with several error-checking functions.</p>

 <p>Extended the Kestrel world query utilities with functions to collect the
 names of all the known packages in the ACL2 @(see world) and to check if a
 function is primitive.</p>

 <p>Extended the <see topic='@(url std/system/term-function-recognizers)'>term
 function recognizers</see> with recognizers for true lists of
 (pseudo-)lambda-expressions and (pseudo-)term-functions.</p>

 <p>Extended the Kestrel term utilities with operations to substitute function
 symbols without performing simplification, to construct terms that are
 functions applications of certain forms, to collect all the lambda expressions
 in terms, and to collect all the package names in (symbols in) terms.</p>

 <p>The utility @(tsee install-not-normalized-event) now includes option
 @(':allp nil') in the generated @(tsee install-not-normalized) event.  The new
 utility, @(tsee install-not-normalized-event-lst), can thus handle @(tsee
 mutual-recursion) nicely, e.g.: @('(install-not-normalized-event-lst (getpropc
 'f1 'recursivep nil) nil nil (w state))').  Also, added new utility @(tsee
 install-not-normalized$) to submit the event generated by @(tsee
 install-not-normalized-event).</p>

 <p>Extended the <see topic='@(url set::oset-utilities)'>oset utilities</see>
 with a <see topic='@(url fty)'>fixtype</see> for osets.</p>

 <p>Added some <see topic='@(url nat-list-fix-theorems)'>theorems about lists
 of natural numbers</see>.</p>

 <p>Added a theorem about lists of strings.</p>

 <p>Merged the utilities in @('kestrel/utilities/characters.lisp') into
 the <see topic='@(url string-utilities)'>string utilities</see>.  Extended the
 combined utilities with some theorems about the pre-existing functions and
 with new functions to check if (lists of) characters are all of specified
 kinds, to convert a list of unsigned 8-bit bytes to a corresponding list or
 string of hex digit characters.  Refactored all the old and new utilities into
 separate files to reduce dependencies.</p>

 <p>Extended the Kestrel symbol utilities with a utility that lifts @(tsee
 symbol-package-name) to lists.</p>

 <p>Moved @(tsee maybe-msgp) under newly created <see topic='@(url
 message-utilities)'>message utilities</see>.  Extended these utilities with a
 recognizer of true lists of messages.</p>

 <p>Moved @(tsee msg-downcase-first) and @(tsee msg-upcase-first) from the <see
 topic='@(url string-utilities)'>string utilities</see> to the <see
 topic='@(url message-utilities)'>message utilities</see>.</p>

 <p>A new book, @('kestrel/utilities/proof-builder-macros.lisp'), is a place to
 define @(see proof-builder) macros.  This book currently defines a simple
 macro, @('when-not-proved') (see @(tsee acl2-pc::when-not-proved)), for
 skipping instructions when all goals have been proved.  It also defines two
 (more complex) macros, @('prove-guard') (see @(tsee acl2-pc::prove-guard)) and
 @('prove-termination') (see @(tsee acl2-pc::prove-termination)), for
 (respectively) using previously-proved @(see guard) or termination theorems
 efficiently, as well as a more general macro, @(tsee acl2-pc::fancy-use), for
 using lemma instances (via @(':use')) efficiently.</p>

 <p>Improved the @('copy-def') utility (community book
 @('kestrel/utilities/copy-def.lisp')) in several ways: added an @(':expand')
 hint in the recursive case (as is sometimes necessary), improved it to work
 better with @(tsee mutual-recursion), and improved it to work better with an
 @(':equiv') argument.</p>

 <p>Fixed the utility, @(tsee orelse), so that @(':quiet t') pushes the output
 stack, as per existing documentation.</p>

 <p>Fixed a few books that broke due to the change in @(tsee defevaluator) (see
 @(see note-8-1) for details).</p>

 <h4><see topic='@(url soft::soft)'>SOFT</see></h4>

 <p>Added a @(':print') option to control screen output.</p>

 <p>Improved user input validation.</p>

 <p>Added support for the new @(':constrain') option of @(tsee defun-sk).  This
 option is now supported by SOFT's @(tsee soft::defun-sk2) and @(tsee
 soft::defun-inst) macros.</p>

 <h4><see topic='@(url x86isa)'>X86ISA</see></h4>

 <p>Most of the model has been extended to 32-bit mode.  The only instructions
 that remain to be extended to 32-bit mode are JMP far and the floating-point
 instructions.  The 32-bit-only instructions PUSHA, POPA, INC with opcodes
 40h-47h, DEC with opcodes 48h-4Fh, and PUSH CS/SS/DS/ES have been added to the
 model.  Support for the kinds of paging in 32-bit mode is still missing, but
 this is only needed for the system view of the model, not the application
 view.</p>

 <p>Some of the XDOC documentation and some of the comments have been slightly
 expanded.</p>

 <p>The notion of programmer-level mode and system-level mode have been renamed
 to `application-level view' and `system-level view', to avoid overloading the
 word `mode', which in the x86 has a more specific meaning.  Similarly, the
 notion of page structure marking mode has been renamed `marking view'.  This
 involved renaming the @('programmer-level-mode') and
 @('page-structure-marking-mode') field of the state stobj to the shorter
 @('app-view') and @('marking-view'), and also renaming some functions and
 theorems acccordingly.</p>

 <p>The instruction decoder has been extended to detect VEX- and EVEX-encoded
 (AVX, AVX2, AVX512) instructions, in both 64- and 32-bit modes of operation.
 However, semantic functions of many of these instructions are still
 unimplemented.</p>

 <p>Annotated opcode maps are now used to generate opcode dispatch functions
 and instruction coverage information.</p>

 <h4><see topic='@(url apt::apt)'>APT</see></h4>

 <p>Improved documentation.</p>

 <p>Improved options to control the screen output.</p>

 <p>Improved @(tsee apt::tailrec) transformation with an option to attempt to
 automatically infer the domain for some of the transformation's applicability
 conditions.</p>

 <p>Improved @(tsee apt::restrict) transformation to wrap the restriction test
 with @(tsee mbt); added an applicability condition to ensure that the
 restriction test is boolean-valued.</p>

 <p>Imported more symbols from the @('\"ACL2\"') package into the @('\"APT\"')
 package.</p>

 <h4><see topic='@(url acl2::bitops)'>Bitops</see></h4>

 <p>Added the @(see bitops::sparseint) library, which represents large integers
 as balanced binary trees, which can save memory by sharing structure among many
 such objects.</p>

 <h4><see topic='@(url acl2::sv)'>SV</see></h4>

 <p>Improved scalability of several SV utilities when large variables are present
 by recoding several functions that previously used Lisp bignums to use a
 @(see bitops::sparseint) based encoding.</p>

 <h4><see topic='@(url gl::gl)'>GL</see></h4>
 <p>Added optional accumulated-persistence-style profiling of attempted rule
 applications, available with keyword argument @(':prof-enabledp t').</p>

 <p>Changed the representation of symbolic objects, removing the @(':g-number')
 form which could represent complex rationals and replacing it with a simpler
 @(':g-integer') form.  (Complex rationals may still be supported using
 rewriting.  Also, the @(':g-number') shape specifier is still supported for
 backward compatibility, though it is restricted to only represent integers and
 translates directly into @(':g-integer') symbolic objects.)  Removed some
 native symbolic counterparts for functions that can be dealt with more cleanly
 via rewrite rules.</p>

 <h4><see topic='@(url gl::glmc)'>GLMC</see></h4>
 <p>Added option to bind some variables that can be used by the nextstate, property,
 constraint, and initstate terms.  These bindings will be symbolically evaluated once,
 which can perhaps improve performance by not requiring them to be repeated.</p>

 <h4><see topic='@(url acl2::xdoc)'>Xdoc</see></h4>

 <p>Added a utility, @(see xdoc::archive-xdoc), that saves the documentation
 generated by a series of local events, partially preprocessing it to avoid
 references to definitions that might only be locally available.</p>

 <p>The @(tsee defpointer) utility for @(see xdoc) now accepts names that have
 special characters such as @('<').</p>

 <h4><see topic='@(url acl2::std)'>STD</see></h4>

 <p>The @('std/typed-lists/unsigned-byte-listp.lisp') book now includes
  @('std/lists/take') locally. As a result,
  @('projects/x86isa/tools/execution/exec-loaders/mach-o/mach-o-reader.lisp'),
  @('std/io/take-bytes.lisp'), @('unicode/read-utf8.lisp'), and
  @('unicode/utf8-decode.lisp') also include this book locally.</p>

 <h3>Licensing Changes</h3>

 <h3>Build System Updates</h3>

 <p>The build system now has support for @(see ifdef) and @(see ifndef), which
 are @(see make-event)-supported macros defined in @('books/build/ifdef.lisp').
 In particular, this allows the community books' makefile to support building
 different versions of the manual depending what external tools are
 installed.</p>

 <h3>Testing</h3>

 <h3>Miscellaneous</h3>

 <p>A BibTeX file has been added to the community books, containing reference
 information for papers published at the ACL2 Workshops.  This may be useful to
 you if you wish to cite such a paper in a LaTeX document.  It is available at
 @('books/workshops/references/').  That directory also contains an example
 LaTeX file demonstrating how the references may be cited, as well as a README
 with some more information.</p>

 <p>A Developer's Guide (see @(see developers-guide)) has been added, to assist
 those who may wish to become ACL2 Developers.  It replaces the much smaller
 ``system-development'' topic.</p>

 <p>The download button now works in the web-based manual.</p>

 <p>When the @(tsee include-raw) utility with option @(':do-not-compile t') was
 followed by @(':')@(tsee comp), it was possible for that subsequent
 compilation to overwrite intended raw Lisp definitions, for a host Lisp that
 does not compile on-the-fly (i.e., for a host Lisp other than CCL or SBCL).
 The way to prevent such overwrites is to extend @(see state) globals
 @('program-fns-with-raw-code') and @('logic-fns-with-raw-code'), which however
 was not always done.  This is now done automatically, which fixes the
 overwrite problem.</p>

 ")

(defxdoc note-8-0-books

; Note: To see all git log entries with a given author, for example Joe
; Q. Bignerd, you can issue a command such as the following (use a substring of
; the author name) and then look at the new file, tmp:

;    git log -n 1000 --name-only --author='gnerd' > tmp

; Shilpi Goel: As discussed in the ACL2 2017 Workshop, I am adding
; this doc topic in the hopes that the members of the ACL2 community
; will track changes to their books as they go by logging them here.
; The idea is that the information in this topic can be somewhat more
; high-level than is normally provided in commit messages.

; Please add information about your library in the appropriate
; category below --- the category title is enclosed in <h3>..</h3>
; tags (of course, feel free to add a new category if needed).  To
; ensure consistency with the style of previous book release doc
; topics, please follow the following convention:

;  <h4>Your Library Title</h4>
;  <p>Details go here.</p>

  :parents (note-8-0 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 8.0"

  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 7.4 and 8.0.</p>

 <p>See also @(see note-8-0) for the changes made to ACL2 itself.  For
 additional details, you may also see the raw <a
 href='https://github.com/acl2/acl2/commits/master'>commit log</a>.</p>

 <h3>New Libraries</h3>

 <h4>Supporting materials for the 2017 ACL2 Workshop</h4>

 <p>See the new directory, @('workshops/2017/') &mdash; specifically, its
 @('README') file.</p>

 <h4>SAT proof-checker for cube-and-conquer</h4>

 <p>The new directory is @('projects/sat/lrat/cube/').  See file @('README') in
 that directory.</p>

 <h4>SAT proof-checker from 2011</h4>

 <p>An early SAT proof-checker based on resolution may be found in directory
 @('books/projects/sat/zz-resolution-checker/'); see the @('README') in that
 directory.  It was sufficiently efficient to get limited use in industry, but
 ultimately was superseded by much more efficient clause-based
 proof-checking (see directory @('books/projects/sat/lrat/')).</p>

 <h4>EDIF conversion</h4>

 <p>See @('projects/async/tools/convert-edif.lisp') for tools to convert
 between EDIF format and corresponding convenient s-expressions.</p>

 <h4>try-gl-concls</h4>

 <p>See @(see try-gl-concls) for a small but convenient utility to
 find all the true conclusions (if any) from a user-provided list of
 possible conclusions using @(see GL::GL).</p>

 <h4>GLMC</h4>

 <p>GLMC (in directory @('centaur/glmc')) is a connection from ACL2 to
 AIG-based hardware model checkers, via @(see gl::gl); this can be used to
 prove safety properties without finding an inductive invariant.  See @(see
 gl::glmc) for details.</p>

 <h4>Truth</h4>

 <p>Directory @('centaur/truth') contains a library for using integers as a
 representation for Boolean functions with small (single-digit) numbers of
 variables, expressing the functions as truth tables.  Truth tables for 5 or
 fewer variables are especially efficient since the formulas are represented as
 fixnums (at least in 64-bit lisps).</p>

 <h4>Ipasir</h4>

 <p>The @(see ipasir::ipasir) library (in directory @('centaur/ipasir'))
 contains an axiomatized interface for using incremental SAT solver libraries in
 ACL2.  A solver object is represented as an abstract stobj, and actual solver
 functions from a suitable shared library can be called as the implementation.
 Integration with @(see aignet::aignet) is also provided in the book
 @('centaur/aignet/ipasir').</p>

 <h4>ABNF</h4>

 <p>The <see topic='@(url abnf::abnf)'>ABNF (Augmented Backus-Naur Form)
 library</see> provides (1) a formalization of the syntax and semantics of the
 ABNF notation, (2) a verified parser that turns ABNF grammar text (e.g. from
 the HTTP RFC) into a formal representation suitable for formal
 specification (e.g. for HTTP parsing), and (3) executable operations on ABNF
 grammars, e.g.  to check their well-formedness and to compose them.</p>

 <h4>APT</h4>

 <p>The <see topic='@(url apt::apt)'>APT (Automated Program Transformations)
 library</see> provides tools to transform programs and program specifications
 with automated support.</p>

 <h3>Changes to Existing Libraries</h3>

 <h4>@(see std/io)</h4>

 <p>The @(see std/io) library now contains lemmas to help users prove
 that opened input and output channels remain open until closed, to
 aid guard theorem proofs.  See @(see open-channel-lemmas).</p>

 <h4>Miscellaneous @(see std) changes</h4>

 <p>The @('why') and @('why-explain') convenience macros in
 @('std/std-customization.lsp') now support rule classes other than
 @(':rewrite').</p>

 <p>The rule @('sets-are-true-lists') has been split into three rules with the
 same formula: a disabled @(see rewrite) rule of that name, a @(see
 compound-recognizer) rule @('sets-are-true-lists-compound-recognizer'), and a
 rewrite rule @('sets-are-true-lists-cheap') whose @(see backchain-limit) is
 1.</p>

 <p>A new utility @('def-updater-independence-thm') for proving stobj (and
 stobj-style) accessors independent of updaters has been added to
 @('std/stobjs/updater-independence.lisp').</p>

 <h4>Kestrel Utilities</h4>

 <p>The <see topic='@(url kestrel-utilities)'>Kestrel Utilities</see> have
 undergone several improvements and extensions.</p>

 <p>Improved an error message for @('verify-guards-program') (thanks to Eric
 Smith for feedback); see
 @('kestrel/utilities/verify-guards-program.lisp').</p>

 <p>Added utilities @(tsee trans-eval-state) and @(tsee
 trans-eval-error-triple), which provide convenient interfaces to the ACL2
 evaluator, @(tsee trans-eval).</p>

 <p>Improved the utility, @(tsee directed-untranslate), especially for handling
 @(tsee let) and @(tsee mv-let) expressions (and @('lambda') expressions) and
 towards ensuring executability of its results.</p>

 <p>Improved the utility, @('copy-def'), to avoid failures for some functions
 defined by @(tsee mutual-recursion).  Thanks to Eric Smith for a helpful bug
 report.</p>

 <p>Added utility @(tsee er-soft+) for producing soft errors with @(':')@(tsee
 logic) mode code, returning a specified @(see error-triple).  The new utility
 @(tsee er-soft-logic) is similar but a bit simpler, for use when the only
 property needed of the returned @(see error-triple) is that its error
 component is not @('nil').</p>

 <p>Added utility @(tsee manage-screen-output) which is an improved version of
 @(tsee control-screen-output) (which may eventually be removed).  Added
 utilities @(tsee make-event-terse), @(tsee restore-output), @(tsee
 restore-output?), @(tsee fail-event), and @(tsee try-event) to fine-tune
 screen output in event-generating macros.  Moved obsolete utility
 @('control-screen-output-and-maybe-replay') to Workshop supporting materials,
 where the only remaining use of this utility was.</p>

 <p>The new utility @(tsee orelse) arranges to evaluate an event and, if that
 fails, then to evaluate a second event.</p>

 <p>The applicability condition utilities have been replaced with the <see
 topic='@(url named-formulas)'>named formula utilities</see>, which are
 slightly more general and include a few improvements.</p>

 <p>New <see topic='@(url paired-names)'>paired name utilities</see> have been
 added, to construct names consisting of two names separated by a global
 customizable separator.</p>

 <p>A new @(tsee add-const-to-untranslate-preprocess) utility has been added
 that extend @(tsee untranslate-preprocess) to keep a constant unexpanded in
 output.</p>

 <p>New @(see error-checking) utilities have been added that check conditions
 on data (e.g. user input) and provide informative and consistent error
 messages. These utilities include a macro @(tsee def-error-checker) to
 concisely define error-checking functions.</p>

 <p>A new macro @('defbyte') has been added that introduces <see topic='@(url
 fty)'>fixtypes</see> for signed or unsigned bytes of specified sizes. Several
 instances of applications of this macro for common sizes of both signed and
 unsigned bytes is also provided.</p>

 <p>Utilities @(tsee doublets-to-alist) and @(tsee keyword-value-list-to-alist)
 have been added that convert lists of doublets and keyword-value lists to
 corresponding alists.</p>

 <p>A utility @(tsee assert?) has been added that is a variant of @(tsee
 assert$) with customizable context and message.</p>

 <p>The @(tsee integers-from-to) utility now has a logical definition that is
 easier to reason about than its tail-recursive definition for execution (which
 has not changed).</p>

 <p>The Kestrel world query utilities, term utilities, <see topic='@(url
 string-utilities)'>string utilities</see>, and character utilities
 (@('kestrel/utilities/characters.lisp')) have undergone several
 improvements and extensions.</p>

 <p>A few theorems about world-related functions and theorems about lists (in
 @('kestrel/utilities/list-theorems.lisp')) have been added.</p>

 <p>A new @(see logic)-mode utility, @(tsee magic-macroexpand), performs
 macroexpansion when all macros to be expanded are in logic mode.</p>

 <p>There is a new Kestrel symbol utilities book (initially with a single
 function, @('symbol-package-name-safe')).</p>

 <h4>The apply books</h4>

 <p>Updated books pertaining to @('apply$'); see @('projects/apply-model/') and
 @('projects/apply/').</p>

 <h4>SAT proof-checker</h4>

 <p>Additions and improvements have been made to the SAT proof-checker
 directories, under @('projects/sat/lrat/').  In particular, the proof was
 completed for the incremental checker (subdirectory @('incremental/') with an
 improved soundness theorem; a new directory was added (@('cube/'), as
 mentioned above); and renamed subdirectory @('main/') to @('sorted/').  The
 key subdirectory is @('incremental/'); a new top-level book @('top.lisp')
 includes the top-level book in that subdirectory.</p>

 <h4>Aignet library</h4>

 <p>A few new verified <see topic='@(url aignet::aignet-comb-transforms)'>
 combinational logic transforms</see> have been
 added to aignet, most notably <see topic='@(url aignet::fraig)'>fraiging</see>,
 DAG-aware <see topic='@(url aignet::rewrite)'>rewriting</see>, and
 DAG-aware and-tree <see topic='@(url aignet::balance)'>balancing</see>.
 These can be used as preprocessors for SAT solving with GL via @(see
 gl::gl-simplify-satlink-mode).</p>

 <h4>VL/SV libraries</h4>

 <ul>

 <li>SystemVerilog @('unique case') and @('unique0 case') can now optionally be
 treated differently from regular @('case') statements: either a constraint may
 be generated off to the side expressing the one-hot constraint, or logic may be
 added that assigns @('X') instead of the stated values when the one-hot constraint
 is violated.</li>

 <li>Somewhat similarly, @('enum') type variables may optionally either
 generate constraints stating that they take proper enum values, or may generate
 extra logic that forces them to @('X') when assigned an improper value.</li>

 <li>When composing together 0-delay update functions, if bit-level
 combinational loops are present, these are composed together to a fixpoint.</li>

 <li>@(see Vl::vl-lint) has yet another use-set check, @(see vl::vl-design-sv-use-set),
 which uses SV's interpretation of SystemVerilog semantics to more exactly
 analyze the usage and updates of module variables.  The previous @(see vl::Lucid)
 use-set check is still useful since sv-use-set only checks variables, not
 parameters, functions, types, etc., and also does not analyze variables local
 to procedural code blocks.</li>

 </ul>

 <h4>SOFT</h4>

 <p>The <see topic='@(url soft::soft)'>SOFT (Second-Order Functions and
 Theorems) library</see> has been improved in several ways. The @(':thm-name')
 option is now fully supported for second-order quantifier functions and their
 instances.  The treatment of user inputs is more robust. The user interface is
 more terse. The implementation is more streamlined. A more comprehensive test
 suite now exists.</p>

 <h4>X86ISA</h4>

 <ul>

 <li>The <see topic='@(url x86isa)'>X86ISA</see> has been slightly extended with
 infrastructure to support 32-bit mode of operation; in particular, the
 @('64-bit-modep') predicate is no longer always true. Some documentation
 topics and some comments have been expanded and clarified. Some exceptions are
 now being added to the fault field of the x86 state rather than the
 model-specific field. A complete model of segment address translation has been
 added.</li>

 <li>Codewalker can now be used to reason about 64-bit user-level x86
 programs --- see
 @('books/projects/x86isa/proofs/codewalker-examples') for demos.</li>

 <li>Memory functions do not traffic in lists anymore.  Instead of a
 list of canonical addresses, a contiguous linear memory region is now
 specified by: @('<n, lin-addr>'), where @('n') is the number of bytes
 to be read or written and @('lin-addr') is the first address of the
 memory region.</li>

 <li>In the programmer-level mode, disjointness of memory regions can
 be conveniently expressed using a function called @('separate').  All
 the proofs in the programmer-level mode have been updated to use this
 paradigm.</li>

 </ul>

 <h4>AVR ISA</h4>
 <p>Julien Schmaltz and Peter Schwabes' AVR ISA model has been contributed in book
 @('projects/avr-isa').</p>

 <h4>Miscellaneous Books</h4>

 <p>The book @('clause-processors/use-by-hint') now contains an additional
 utility, @(see use-termhint), that helps structure hints in a way that
 coincides with the structure of a proof and allows hints to contain terms that
 have been simplified along with the goal.</p>

 <p>A new book @('tools/symlet') introduces a macro @('let-syms') and @('b*')
 binder @('symlet') that simply replace occurrences of some symbols with some
 corresponding terms in the enclosed term.  Like Common Lisp's
 @('symbol-macrolet') but much less smart.</p>

 <p>Fixed @('misc/profiling.lisp') for newer distributions of CCL (Clozure
 Common Lisp), both from SVN and from GitHub.</p>

 <p>The macro @(tsee defconsts) now provides a better error message when given
 a symbol that does not have the syntax of a constant.</p>

 <p>The macro @(tsee must-fail) has a new keyword option, @(':expected'), to
 indicate the kind of error that is expected.  New macros @(tsee
 ensure-soft-error), @(tsee ensure-hard-error), and @(tsee ensure-error)
 provide nice interfaces to @('must-fail') with the legal values of this new
 option.  See @(see must-fail).  Thanks to Eric Smith for discussions leading
 to these changes.</p>

 <p>Modified @(tsee removable-runes) to allow a multiplier greater than 1.
 Modified output accordingly.  Also, the multiplier @('m') now provides
 non-strict bounds @('(floor (* m steps) 1)') rather than the previous
 strict bound @('(1- (ceiling (* m steps) 1))').  Moreover, a related new utility,
 @(tsee minimal-runes), returns a list of runes to enable that is sufficient
 for admitting the event.</p>

 <h3>Licensing Changes</h3>

 <h3>Build System Updates</h3>

 <p>Improved books cleaning slightly, in @('books/GNUmakefile').</p>

 <p>By default, the @(''make'') targets for certifying books now include the
 books that depend on quicklisp, except when the host Lisp is GCL.  Specify
 @('USE_QUICKLISP=0') if that is not what you want.</p>

 <p>Improved @('books/GNUmakefile') so that by default, it reports an error
 when the @('bash') shell is missing.  (Note that a version of @('sh') on a
 FreeBSD machine caused an error.)</p>

 <p>Also see @(see note-8-0), specifically the section on ``Changes at the
 System Level''.</p>

 <h3>Testing</h3>

 <p>The documentation topics for testing have been reorganized, with
 introduction of a new topic, @('kestrel-testing-utilities'), as a parent of
 the testing utilities that are part of the @(see kestrel-books), so that now
 the topic @(see testing-utilities) is the top-level topic for the testing
 utilities.</p>

 <p>The Kestrel Testing Utilities have been integrated with similar testing
 utilities under @('misc').  The utilities in
 @('kestrel/utilities/testing.lisp') have been added to @('misc/eval.lisp') and
 @('misc/assert.lisp'), and the tests in
 @('kestrel/utilities/testing-tests.lisp') have been moved into two new files
 @('misc/eval-test.lisp') and @('misc/assert-tests.lisp').</p>

 <p>The utility @(tsee run-script) supports testing of evaluation of the forms
 in a given file, to check that the output is as expected.  So far, several
 existing scripts have been adapted to take advantage of this utility:</p>

 <ul>

 <li>@('books/demos/mini-proveall-input.lsp') &mdash; a long-standing, small
 basic test of ACL2</li>

 <li>@('books/demos/marktoberdorf-08/') &mdash; based on material originally
 presented by J Moore in 2008 at the Marktoberdorf Summer School; see the
 @('README') file in that directory</li>

 <li>@('books/demos/big-proof-talks/') &mdash; based on material about ACL2
 presented by J Moore on July 6 and 7, 2017, at the <a
 href='https://www.newton.ac.uk/event/bpr'>Big Proof workshop</a>; see the
 @('README') file in that directory</li>

 <li>@('books/projects/paco/books/proveall-input.lsp'), formerly named
 @('proveall.lsp')</li>

 </ul>

 <h3>Miscellaneous</h3>

 <p>Added file @('system/to-do.txt') to list some potential developer
 tasks.</p>

 <p>Fixed a bug in the package redefinition utility in community book
 @('books/misc/redef-pkg.lisp').</p>

 <p>Defined a constant @(tsee *acl2-system-exports*) that extends @(tsee
 *acl2-exports*) for system programmers.</p>

 ")

(defxdoc note-7-2-books

; Shilpi Goel
; A note on how I prepared :doc note-7-2-books
;
; Of course, the easiest (and the fairest?) way to prepare the books
; release notes is for everyone to update them the way Matt updates the
; ACL2 release notes --- as and when updates are made.  But we all don't
; do that.
;
; In this note, I've mentioned some useful git filtering commands that
; I used to sift through the commit messages. Please feel free to add
; suggestions, advice, etc. or delete this note altogether.

; Actually, this wasn't too bad to do, considering the huge amount of
; work that was done in the community between 7.1 and 7.2 releases. It
; took me about six hours, in two 3 hour increments. Note though that
; note-7-2-vl was prepared by Jared Davis.
;
; # Get a commit log from the date of last release onwards; in this
;   case, the date was May 5, 2015.
;
; > git log --since="May 5, 2015" --no-merges > note-7-2-books-raw.txt
;
; # Get a list of all authors that contributed during this period:
;
; > fgrep "Author:" note-7-2-books-raw.txt | sort | uniq
;
; # Separate out commit messages by author --- the assumption is that an
;   author will usually work on the same corpus of books and it'll be
;   easier to consolidate commmits made to them.
;
; > git log --since="May 5, 2015" --no-merges --author=shigoel > shigoel.txt
;
;   and so on for every author in the list above.
;
; # Check if any commits were missed out during this separation of
;   commits by authors: the outputs of the following two commands must
;   be the same. Note that the second command assumes that the only
;   *.txt files in the current directory are those created during this
;   process.
;
; > fgrep "Author:" note-7-2-books-raw.txt | wc -l
;
; > fgrep "Author:" --exclude=note-7-2-books-raw.txt *.txt | wc -l
;
; # Look in system/doc/acl2-doc.lisp (the book where users are
;   free to contribute documentation) for clues about where the books
;   release notes must be placed. For 7.2 release (and for others before
;   it till 6.4 release), this is in doc/relnotes.lisp, as is
;   noted in *acl2-broken-links-alist*.
;
; # Start writing the release notes by going over the author-specific
;   text files.
;
;   - I mentioned the authors of "New Libraries" but I did not mention
;     the names of those who made changes to existing libraries, unless
;     their contribution was "overwhelming" or "total" in some
;     way. E.g., Dmitry Nadezhin made considerable changes to the RTL
;     books between 7.1 and 7.2 and so I've mentioned his name in the
;     release notes under RTL.
;
;   - In case a commit message is unhelpful in determining whether that
;     commit is weighty enough to warrant a mention in the release
;     notes, it can be useful to get a list of files changed by an
;     author along with the commit SHA and date.
;
;     > git log --since="May 5, 2015" --no-merges --stat --author="Foo"
;
;   - It can also help to read discussions on closed pull requests and
;     steal stuff from there (see
;     https://github.com/acl2/acl2/pulls?q=is%3Apr+is%3Aclosed). You can
;     choose to filter the pull requests by author, term, etc., and even
;     sort them.
;
;   - If you want to go crazy and do a thoroughly good job, you can
;     examine the patch introduced at each commit. You might want to
;     redirect the output to a temp file for the following command.
;
;     > git log --since="May 5, 2015" --no-merges -p --author="Foo"
;
;   - Sometimes, it can be helpful to see whether a new file was added
;     in a commit or merely modified. Use --name-status for that.
;
;     > git log --since="May 5, 2015" --no-merges --author="Foo" --name-status
;
;   - To see the history of a particular file:
;
;     > git log --since="May 5, 2015" --no-merges --stat filename
;
  :parents (note-7-2 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 7.2 (Jan 2016)"
  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 7.1 and 7.2.</p>

 <p>See also @(see note-7-2) for the changes made to ACL2 itself.  For
 additional details, you may also see the raw <a
 href='https://github.com/acl2/acl2/commits/master'>commit log</a>.</p>

 <h3>New Libraries</h3>

<h4>@(see kestrel-books)</h4>

 <p>Kestrel Institute's contributions are now available under
 @('kestrel/') directory. This directory contains some system
 utilities to complement the built-in @(see system-utilities). It also
 includes some general utilities to build and execute tests, retrieve
 constituents of ACL2 events like @(see defun-sk), etc.</p>

 <h4>Modeling Algorithms in SystemC and ACL2</h4>

 <p>David Russinoff has contributed a library, @('projects/masc/'),
 for modeling algorithms in SystemC and ACL2.</p>

 <h4>SOFT</h4>

 <p>Alessandro Coglio has contributed a tool called SOFT (Second-Order
 Functions and Theorems) that mimics second-order behavior. See
 @('tools/soft.lisp').</p>

 <h4>stateman</h4>

 <p>J Strother Moore's @('stateman') books are located in
 @('projects/stateman/'). @('Stateman') is a utility that uses
 metafunctions to manage large terms tepresenting machine states.</p>

 <h4>@(see sv)</h4>

 <p>SV is a new hardware verification library from Centaur Technology
that includes a vector-based expression representation, efficient
symbolic simulation integrated with @(see gl), and support for many
SystemVerilog features.  It replaces @(see esim) as a backend to @(see
vl); see @(see sv::sv-versus-esim) for a comparison.</p>

 <h4>@(see x86isa)</h4>

 <p>Shilpi Goel, Warren A. Hunt, Jr., and Matt Kaufmann have
 contributed a library, @('projects/x86isa/'), containing the
 specification of the x86 instruction set architecture and utilities
 to simulate and reason about x86 machine code.</p>

 <h4>Other new books</h4>

 <p>A toy cache coherency protocol called VI and its proof of
  correctness have been contributed by Ben Selfridge and David Rager
  in @('projects/cache-coherence/'). This effort takes an approach
  that starts with a goal invariant and develops many helper
  invariants while trying to prove this goal invariant.</p>

 <p>David Russinoff has contributed a proof of the group axioms for
 the addition operation on the elliptic curve known as
 @('Curve25519'); these books can be found in
 @('projects/curve25519/'). Another library in @('projects/shnf')
 contains a formalization of the theory of sparse Horner normal forms
 for integer polynomials.</p>

 <p>Ben Selfridge has contributed his library @('projects/sb-machine')
 that contains a formalization of the x86-TSO memory model. This model
 contains a machine with multiple processors, a shared memory, and
 store buffers.</p>

 <p>The book @('demos/meta-wf-guarantee-example.lisp') has an example
 that demonstrates the use of @(':well-formedness-guarantee') for
 @(see meta) rules</p>

 <p>The book @('misc/install-not-normalized.lisp') installs an
 unnormalized definition; see @(see install-not-normalized).</p>

 <p>The book @('hints/hint-wrapper.lisp') allows you to supply hints
 in the statement of a theorem; see @(see hint-wrapper).</p>

 <p>@('system/event-names.lisp') defines @(see ep) and @(see ep-) to
  return the list of event names (resp., excluding those events built
  into ACL2) with a given case-insensitive prefix.</p>

 <p>@('system/termp.lisp') contains work done to verify the guards of
  the ACL2 built-in function @(see termp).</p>

 <p>A new book @('tools/flag.lisp') creates a flag-based induction
 scheme for a mutual recursion; see @(see make-flag).</p>

 <p>New timing tools like @(see oracle-time) and @('oracle-timelimit')
 in @('tools/oracle-time.lisp') provide the run time and bytes
 allocated during the execution of a form.</p>

 <p>A new book @('tools/removable-runes.lisp') automatically computes
    runes to disable in order to speed up a proof. See @(see
    removable-runes).</p>

 <h4>Libraries in @('workshops/2015/')</h4>

 <p>Supporting materials for some accepted papers in the <a
 href='https://www.cs.utexas.edu/users/moore/acl2/workshop-2015/'>ACL2
 Workshop, 2015</a> can be found in the directory
 @('workshops/2015/').</p>

 <ul>

 <li>Cuong Chau, Matt Kaufmann, and Warren Hunt contributed their
 books on Fourier Series Formalization in ACL2(r) in subdirectory
 @('chau-kaufmann-hunt/').</li>

 <li>David Hardin contributed his books involving reasoning about LLVM
 code using Codewalker in the subdirectory @('hardin/').</li>

 <li>Panagiotis Manolios and Mitesh Jain submitted their work on
 proving skipping refinement with ACL2s in the subdirectory
 @('jain-manolios/').</li>

 <li>Yan Peng and Mark Greenstreet contributed their libraries to
 extend ACL2 with SMT solvers using SMTLINK in the subdirectory
 @('peng-greenstreet/').</li>

 </ul>

 <h3>Changes to Existing Libraries</h3>

 <h4>@(see ACL2-sedan) related books</h4>

 <p>The book @('acl2s/defdata/defdata-attach.lisp'), which is used to
 attach or modify metadata for a @(see defdata) type, now truely uses
 defattach for enumerators, i.e., enumerators have constant names that
 can be attached to different enumerator functions. This facility thus
 deprecates enum/test and separate test-enumerators. For now, most
 enumerators are in @(see program) mode and non-guard-verified, and
 hence, defattaching them requires trust-tags.</p>

 <p>The @(see cgen) books have been updated as follows:</p>

 <ul>

 <li>Support has been added for collecting statistics on which
    hypotheses are failing in vacuous tests.</li>

 <li>First-class support (e.g., for equality) has been added for
    membership relation/constraint, i.e., member/enum has the same
    status as range types.</li>

 <li>Nested testable events like @('thm'), @('defthm'), etc. are not
    supported anymore. This results in the simplification of the
    @('event-stack') global to just a @('event-ctx') global, which
    stores the @('ctx-form'). This simplification also allows us to
    aim for a global timeout on cgen/testing thm/defthm forms.</li>

 <li>Support for complex-rationals has been added in number
    ranges.</li>

 </ul>

 <p>The @(see acl2s::defunc) books have been udpated as follows:</p>

 <ul>

  <li>The @('print-summary') event prints total time taken by
    @('defunc') events.  Now time is only printed twice, once for
    @('test?') and once for @('defunc') logical events. Both these
    times are computed using @(see read-run-time) ACL2 function and is
    the accurate run time (not wall-clock time).</li>

  <li>A new timeout abort event is inserted at the beginning of the
    defunc/static/non-static events set (generated by
    @('defunc-events-with-staticp-flag') function) . This event checks
    if the elapsed time has exceeded the timeout limit and if it has,
    then it aborts with an error and thus we fall through the outer
    @(':OR') to the next choice.</li>

  <li>The @('program-mode-p') predicate function now checks the
   following: Is there a program-mode sub-function in the body?</li>

  <li>The @('cgen-timeout') parameter is used to restrict time spent
   by all the body contract testing as a global timeout.</li>

 </ul>

 <h4>@(see b*)</h4>

 <p>The syntax for FUN binders @(see patbind-fun) has been extended to
    allow inline/notinline declarations on the resulting @('FLET')
    forms.</p>

 <p>@('b*') now requires that variables be bound to a form and it will
 no longer treat @('nil') and @('t') as aliases for @('&'). Error
 messages produced by @('b*') have been made more informative.</p>

 <h4>@(see bitops)</h4>

 <p> Reduction XOR related functions have been added to the
 @('bitops') library in @(see bitops::parity). Lemmas in @(see
 bitops::bitops/ihsext-basics) have been cleaned up. Theorems about
 @(see unsigned-byte-p) have been added for @(see
 bitops::rotate-right) and @(see bitops::rotate-left).</p>

 <p>A small book about @(see floor) has been added:
 @('centaur/bitops/floor.lisp').</p>

 <p>More slice and merge functions have been added in @(see
 bitops::bitops/merge). Some @(see integer-length) rules in
 @('centaur/bitops/integer-length.lisp') have been changed to allow
 better free variable matching.</p>

 <h4>coi</h4>

 <p>A new book for reasoning about modular arithmetic using @('nary')
 congruences has been contributed; see
 @('coi/nary/nary-mod.lisp').</p>

 <p>Books in @('coi') have been updated so as to avoid name conflicts
 with @('std') books.</p>

 <h4>@(see fty)</h4>

 <p>The @('fty') books have been re-organized --- @('deftypes.lisp')
 has been split up into different files, and tests have been moved to
 a subdirectory @('tests/'). Performance problems with certain macros,
 mostly related to reasoning about tag and kind functions, have been
 fixed.</p>

 <p>@(see fty::deftranssum) has been extended to support nested @(see
 fty::defprod)s.</p>

 <h4>@(see quicklisp)</h4>

 <p>The bundled quicklisp libraries have been updated.  The quicklisp
books work only for ACL2 built on CCL or SBCL.</p>

 <h4>@(see rtl)</h4>

 <p>The @('rtl/rel11') books have seen many updates, courtesy of
 Dmitry Nadezhin.</p>

 <p>Guards have been added to functions in
 @('rtl/rel11/lib/'). General cleanup of the @('rtl/rel11/') books,
 like removing unnecessary hypotheses and @(see include-book)s, has
 also been done.</p>

 <p>New radix-aware versions of functions in @('rtl/rel11/support/')
 directory have been added. E.g., the old function @('bitn') has a
 fixed radix of 2 and takes @('x') and @('n') as input arguments and
 the new radix-aware version corresponding to this function is
 @('digitn'), which takes the radix @('b') in addition to @('x') and
 @('n') as inputs.</p>

 <p>The books @('rtl/rel11/support/basic.lisp'),
 @('rtl/rel11/support/bits.lisp'),
 @('rtl/rel11/support/float.lisp'),
 @('rtl/rel11/support/reps.lisp'), and
 @('rtl/rel11/support/masc.lisp') are now certifiable by ACL2(r).</p>

 <p>Some books from @('rtl/rel11/rel9-rtl-pkg/lib'), like
 @('reps.lisp'), @('rom-helpers.lisp'), and
 @('simple-loop-helpers.lisp'), along with their supporters, have been
 moved to @('rtl/rel11/support/').</p>

 <p>Bugs in @('rtl/rel11/lib/excps.lisp') related to divide-by-zero
 exception and the @('ep') exponent width in the function
 @('convert-nan-to-op') have been fixed.</p>

 <h4>@(see std)</h4>

 <p>A new macro called @(see impliez) has been added in
 @('std/basic/defs.lisp'). This macro expands to an @(see if), so
 unlike @(see implies), guards in the consequent can be verified
 assuming the antecedent.</p>

 <p>New theorems about @(see acl2-count) and @(see nth) have been
 added to @('std/lists/nth.lisp').</p>

 <p>The guards of @(see list-equiv) in @('std/lists/list-defuns.lisp')
 have been verified. The function @(see list-fix) was tweaked so that
 it avoids consing if its input is indeed a @('true-listp'). A new
 function @(see llist-fix), which is logically @('list-fix') but is
 the identity function for execution, has been also added.</p>

 <p>A possibly better non-CCL raw Lisp implementation of @(see
 bitsets::bignum-extract) has been added.</p>

 <p>A new rule @('pick-a-point-subset-constraint-helper') was added in
    @('std/osets') to allow pick-a-point proofs to be used even when
    subset is disabled.</p>

 <p>For @(see std::define), @('defretd') has been added to go with
 @(see std::defret). Also, @('defret') now allows the @('otf-flg')
 flag. @(':guard t') declarations in @('define') have been eliminated
 if guards have already been provided. Also, information displayed by
 @(see pe) of functions introduced using @('define') has been cleaned
 up using @(see pe-table).</p>

 <p>A new macro @(see std::rule) is a @('THM')-like version of @(see
 std::defrule).  @('Rule') and @('defrule') produce leaner output now,
 almost identical to that produced by @('thm') and @('defthm').</p>

 <h4>@(see vl)</h4>

 <p>For details about changes made to VL, see @(see note-7-2-vl).</p>

 <h4>@(see xdoc)</h4>

 <p>Topics with missing parents are now placed under a new topic @(see
 xdoc::missing-parents) instead of under @('top').</p>

 <p>The title of xdoc manuals can be easily configured by editing
 @('xdoc/fancy/config.js'). No warning about a redefined topic is
 produced when the topic is identical to the original one.</p>

 <p>@('xdoc') now loads @('acl2-doc-wrap') instead of @('acl2-doc') so
 that the loaded documentation doesn't overwrite the user's
 topics.</p>

 <p>A bug in @('see') that did not allow properly escaping the printed
 name of a symbol has been fixed. The implementation of @(see
 xdoc::defsection) had another bug that caused 'Definitions and
 Theorems' section to be added to topics even when there were no
 definitions or theorems in that section; this bug has been fixed as
 well. Also, @('defsection') does not explicitly turn on error
 printing during event submission anymore.</p>

 <p>The output from @(see xdoc::save) now shows more timing
 information.</p>

 <p>Legacy stuff like @('write-acl2-xdoc'), @(':import') option with
 @(see xdoc::save), and @('xdoc-verbose') has been removed.</p>

 <h4>Other Libraries</h4>

 <p>A new book @('projects/codewalker/demo-fact-partial.lisp') is a
 variant of @('projects/codewalker/demo-fact.lisp') that provides a
 guide to how Codewalker might be modified so that termination proofs
 can be avoided or delayed.</p>

 <p>Multiple values and stobjs are now supported in the
 @('coi/defung/') libraries.</p>

 <p>@(see Must-fail) and related utilities in @('misc/eval.lisp')
 produce much less output by default. Also,
 @('make-event/eval-check.lisp') no longer duplicates code from
 @('misc/eval.lisp').  Instead, it defines @('!') utilities that
 behave like the counterparts previously defined (without the @('!')
 suffix).</p>

 <p>A bug in @(see remove-hyps) that occurred when no proof steps are
 required in a proof has been fixed.</p>

 <p>A new @('tarai-measure') has been added in
 @('coi/termination/assuming/complex.lisp'), which is allows this book
 to certify quickly in ACL2(r) as well. Consequently, this book was
 removed from @('SLOW_BOOKS') in @('books/GNUmakefile').</p>

 <p>Some floating-point support has been added to the JVM M5 model;
 see @('models/jvm/m5/m5.lisp').</p>

 <p>@(see GL) now displays a more informative error message about
 duplicated indices in @(':g-bindings').</p>

 <p>@(see Satlink) now uses @('drat-trim'), available at
 @('tools/drat-trim/'), instead of @('drup-trim').</p>

 <p>The book @('tools/untranslate-for-exec.lisp') has been improved to
 handle nested mv-lets.</p>

 <h4>Deleted Books and Stubs</h4>

 <p>The book @('defexec/other-apps/records/records-bsd.lisp') has been
 deleted --- it was out of sync with @('records.lisp') in the same
 directory.</p>

 <p>The book @('make-event/assert-check-include-1.lisp') has been
 deleted.</p>

 <p>The book @('misc/dead-events.lisp') has been moved to
 @('tools/dead-events.lisp'), and a relocation stub has been added in
 the older location.</p>

 <p>In the directory @('misc/'), @('*-bsd.lisp') books are now
 @('reloc_stub') books.</p>

 <p>Books in @('projects/concurrent-programs/german-protocol/') have
 been moved to @('projects/cache-coherence/german-protocol/').</p>

 <p>The @('rtl/rel10') has been removed from the community
 books. These books were not in use anywhere in the contributed
 books.</p>

 <p>The book @('system/gather-dcls.lisp') has been deleted after its
 contents were moved to
 @('system/verified-termination-and-guards.lisp').</p>

 <h3>Licensing Changes</h3>

 <p>The following books now have BSD-3-Clause license.</p>

 <ul>

 <li>@('arithmetic-2/') and @('arithmetic-3/')</li>

 <li>@('misc/rtl-untranslate.lisp')</li>

 <li>M5 books @('models/jvm/m5/')</li>

 <li>@('rtl') books</li>

 <li>@('system/cantor-pairing-bijective.lisp')</li>

 <li>@('tools/with-arith5-help.lisp')</li>

 </ul>

 <h3>Build System Updates</h3>

 <h4>@(see build::cert.pl)</h4>

 <p>The @('cert.pl') documentation at @('build/doc.lisp') has been
 moved to its own @('BUILD') package.</p>

 <p>@('cert.pl') now produces successful certification messages that
 include times and color coding.  @('cert.pl') has also been patched
 to correctly handle filenames with dollar signs. It has new options
 for removing @('.cert.out') files after successful certifications and
 for sending them to a temporary directory.</p>

 <p>A new @(see build::cert_param) for SMTLINK, @('uses-smtlink'), has
    been added so that books using it will not be certified unless
    supporting software such as Z3 is installed. Another
    @('cert_param') called @('non-gcl') has been added.</p>

 <p>A new @('CERT_PL_SHOW_HOSTNAME') environment variable has been
 added to @('cert.pl') that can show the hostname after each book gets
 certified.</p>

 <h4>make system</h4>

 <p>The topic @(see Books-certification) gives clearer instructions on
 building the books and the manual.</p>

 <ul>

 <li>@('make manual') now just builds @('doc/top.cert') and
 @('system/doc/acl2-manual.cert').</li>

 <li>@('make everything') now just depends on all the books it was
 going to build.</li>

 <li>@('make quicklisp') now just causes an error if
 @('USE_QUICKLISP') is not set.</li>

 </ul>

 <h3>Miscellaneous</h3>

 <p>A new tool @('build/memsum.pl') analyzes memory usage during
 regressions.</p>

 <p>A new tool @('build/slowevents.pl') attempts to identify the
 slowest events in a book or a set of books.</p>")

(defxdoc note-7-2-vl
  :parents (note-7-2-books)
  :short "Notes about changes to @(see vl) and @(see sv) in ACL2 7.2."

  :long "<p>Below we describe changes since the ACL2 7.1 release to the
unstable, development version of @(see VL).  Note that the stable version,
@(see vl2014), is essentially unchanged except for minor bugfixes.  See also
@(see note-7-1-vl) for some background about VL and VL2014.</p>


<h3>Extended SystemVerilog Support</h3>

<p>Much of the development work has focused on supporting additional features
of SystemVerilog.</p>

<p><b>Interfaces.</b> VL and SV now have much better support for interfaces.
They can now contain functions, tasks, assignments, etc.  Modports are now
generally understood: they participate in scopes, are sanity checked for name
clashes, are supported in submodule instantiation, etc.  Interface usage in
submodule instances are properly type checked and are generally supported in VL
and through SV.  Note that interface arrays are not yet supported.</p>

<p><b>Assertions.</b> VL's parser and pretty-printer now support many
SystemVerilog assertion features, including at least sequence/property
expressions (see @(see vl::property-expressions)), procedural assertions (see
@(see vl::vl-assertstmt) and @(see vl::vl-cassertstmt)), sequence and property
declarations (see @(see vl::vl-sequence) and @(see vl::vl-property)), and
module-level assertions (see @(see vl::vl-assertion) and @(see
vl::vl-cassertion)).  Note that all of this assertion-related stuff is
currently ignored by the SV flow.  However, modules with assertions should at
least no longer result in parse errors, and these structures may some day be a
useful basis for implementing assertion checking tools.</p>

<p><b>Aliases.</b> Alias constructs should now work in VL and are also
supported by SV.</p>

<p><b>Expressions.</b> The @('**') (exponent/power) operator, @('inside')
operator are now supported in both @(see vl) and SV.  Note that NCV/VCS
disagree about the sizing of @('inside') operators and that in general these
operators may be buggy on commercial tools.  Added support for a few additional
system functions like @('$dimensions'), etc.</p>

<p><b>Statements.</b> The parsing and representation of @(see vl::statements)
has been extended in various ways.  Note that our support for statements in SV
is still rather limited, so just because we can parse these things doesn't
necessarily mean they will be handled all the way through the SV flow:</p>

<ul>

<li>@('break') and @('continue') statements are now implemented.</li>

<li>Statement labels are now supported.</li>

<li>There is better support for subroutine call statements; so we can now parse
things like @('void'(...)') and otherwise do slightly better with calls of
tasks/functions in statements.</li>

<li>We now permit function calls/task enables with explicit parens but no
arguments.  (In Verilog-2005, was is syntactically legal to write statements
like @('mytask;') but not @('mytask();') with the explicit parens, even though
they seem like they should be equivalent.  In SystemVerilog both forms are
allowed, but we had previously only supported the @('mytask;') version.)</li>

<li>Block statements (@('begin/end'), @('fork/join'), ...) can now have
typedefs.  We can now parse @('fork/join_any') and @('fork/join_none')
statements.</li>

<li>@('final') statements are now allowed.  Much like @('initial') statements,
these are simply ignored in the SV flow.</li>

</ul>


<p><b>DPI import/exports.</b> DPI import/exports, used to connect SystemVerilog
to C programs, are now tolerated by VL's parser and are now to some degree
understood by other parts of VL.  For instance, they are known to @(see
vl::scopestack)s and can be considered when checking for name clashes,
introducing implicit wires, etc.  See @(see vl::vl-dpiimport) and @(see
vl::vl-dpiexport).</p>


<p><b>Instances.</b> Module and gate instance arrays can now use the
single-expression ranges, i.e., we now support things like:</p>

@({
      and foo [3] (o, a, b);
      submod foo [3] (a, b, c);
})

<p>Note that SystemVerilog also allows multiple-dimension instance arrays, but
those are still unsupported.</p>


<p><b>Other.</b> Many bugfixes (e.g., to the parser, scoping, etc) have
resulted in VL being able to successfully load additional designs.</p>


<h3>Scoping and @(see vl::annotate) improvements.</h3>

<p>The SV and Linter flows now use a unified @(see vl::annotate) meta-transform
to prepare the design for analysis.  This transform has been significantly
improved to do a better job with scoping issues related to functions, tasks,
generate constructs, and statements.  This provides broad improvements to what
VL can successfully parse and translate.</p>

<p>The @(see vl::make-implicit-wires) transformation, which plays a
surprisingly important role in getting scoping right, now more closely matches
commercial tools like NCV and VCS.  We are particularly more careful about how
implicit wires are inferred from expressions involving indexing/selection like
@('foo[w]').  In general, in a structure pattern like @(''{foo : 3}'), it's
tricky to tell whether @('foo') is a structure member or a parameter.  VL now
handles this much better and our strategy is documented; see @(see
vl::vl-patternkey-ambiguity).  It also used to be that such patterns could fool
VL into inferring implicit wires for @('foo')!  This has been fixed.</p>

<p>Much of @('make-implicit-wires') has been moved into the related @(see
vl::shadowcheck) transform.  The representation of functions and tasks has been
adjusted to better support correct scoping and shadowchecking, and shadowcheck
now understands user-defined types.  Shadowcheck was also incorrectly handling
certain situations with package imports, which has been fixed.  It also now
checks for name clashes in all scopes and produces good warnings in this case.
Finally, shadowcheck treats the global scope in a less incorrect way, fixing
many problems with global package imports.</p>

<p>VL's scoping of generates also used to be completely wrong.  While it still
has some known bugs, it has been significantly improved.  The scoping of
@('genvars') is also improved.  Bugs have also been fixed related to
disambiguating types from expressions in functions and tasks, and also in the
handling of types versus interfaces in ports.</p>


<h3>Generates, Elaboration</h3>

<p>One of the trickiest parts of VL is elaboration, where parameters are
expanded into constants, generate blocks are resolved, etc.  To evaluate a
parameter like</p>

@({
     parameter foo = $bits(mypkg::mytype_t) + blah2size(settings.blah);
})

<p>we need to evaluate its expression.  This can involve looking up the values
of other parameters from other places in the hierarchy, evaluating system and
user-defined functions, etc.  Functions are defined in terms of statements, so
we need to understand statements as well.  This all gets to be a very messy
mutual recursion.</p>

<p>VL's implementation of elaboration now reuses much of the SV code for
converting Verilog expressions into @(see sv::svex)es, and is now able to
resolve many significantly more complex parameters and generates.</p>


<h3>Linter</h3>

<p>The @(see vl::vl-lint) tool now uses much more of the SV code.  It shares the
@(see vl::annotate) code with the SV flow and also uses SV-based elaboration,
which provides much better handling of generates and allows it to
unparameterize modules involving types and other complex expressions.  The very
useful size warnings from VL2014 have also been ported to work with the new SV
code base.</p>

<p>Various warning heuristics and messages have been tweaked.  We no longer
complain about duplicate interface instances, since that's perfectly
reasonable.  Parse errors have some additional context.  Lucid has been
extended to understand new features like interfaces and modports, DPI
imports/exports, and final blocks.</p>


<h3>Test Suites</h3>

<p>Significant work has gone into testing VL.  VL now has three test
suites:</p>

<ul>

<li><b>centaur/vl/linttest</b> &mdash; tests of Linter functionality.  This
notably includes a lot of tests of scoping and sizing issues.</li>

<li><b>centaur/sv/cosims</b> &mdash; tests comparing VL+SV behavior against
that of commercial simulators such as NCV and VCS.  These are our main tests of
SV.  You can also search for @('no_ncv') or @('no_vcs') to discover places
where VL disagrees with one tool or another (e.g., because the commercial tools
don't agree.)</li>

<li><b>centaur/sv/failtest</b> &mdash; tests that ensure VL+SV report fatal
errors for modules that have some bad problem.  This turns out to be a nice way
to test many scoping issues and make sure that we will reject bad
constructs.</li>

</ul>

<p>Running @('make vl') in the @('acl2/books') directory now automatically also
runs all of the linttests and failtests.  It doesn't automatically run the
cosims, since that requires commercial simulators.)</p>

<p>Each of the test suites has been extended considerably, especially in the
tricky areas of scoping, implicit wire creation, generate handling, and also in
order to test new features like interface support.  Many of the old VL2014
@('systest') tests have also been ported to the new @('cosims') format.</p>



<h3>Other Notes</h3>

<p>VL and SV are still evolving rapidly and a lot is in flux.</p>

<p>There has been significant renaming of files, moving of files, and deleting
of dead files.  The documentation has gotten a lot of work in some areas, but
of course there is more to do.</p>

<p>Numerous minor bugfixes in all areas of VL are not mentioned, but can be
found in the change log.</p>")

(defxdoc note-7-1-books
  :parents (note-7-1 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 7.1 (May 2015)"

  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 7.0 and 7.1.</p>

 <p>The <a
 href='https://github.com/acl2/acl2/wiki/Release-version-numbers'>acl2-books
 Wiki page on Release Version Numbers</a> gives the Git/SVN revision numbers
 corresponding to releases.  See also @(see note-7-1) for the changes made to
 ACL2 itself.  For additional details, you may also see the raw <a
 href='https://github.com/acl2/acl2/commits/master'>commit log</a>.</p>


 <h3>Deleted Books and Stubs</h3>

 <p>When we move a book, we often add a <b>stub</b> book in its previous
 location to help you transition your @(see include-book) commands.  The @(see
 build::cert.pl) build system prints warnings when a stub book is being
 included.  Stub books have a lifespan of one release.  The following books
 were stubs in ACL2 7.0, so we've deleted them.</p>

 @({
     Previous Location                          Replacement
   --------------------------------------------------------------------------------
     centaur/vl/mlib/context                    centaur/vl/parsetree
     centaur/vl/util/toposort                   centaur/depgraph/toposort
     centaur/vl/transforms/xf-unparameterize    centaur/vl/transforms/unparam/top
     misc/{qi,qi-correct}                       centaur/ubdds/lite
     oslib/logic-defs                           oslib/top-logic
     tools/defredundant                         std/util/defredundant
   --------------------------------------------------------------------------------
 })

 <p>The directory @('fix-cert/') has been deleted, as it is no longer necessary
 now that it is possible to move the system books directory after certifying
 its books (see @(see note-7-1)).</p>

 <p>The directory @('regex/') has been moved to @('projects/regex/').</p>


 <h3>New Libraries and Documentation</h3>

 <p>David Russinoff has contributed a new version of the rtl library:
 @('rtl/rel10/').  This time the new version depends on a previous version,
 namely, @('rtl/rel9/').  The new @('rtl/rel10/') library has, in turn, been
 adapted to reside in a new @('\"RTL\"') package; the result is
 @('rtl/rel11/').</p>

 <p>Marijn Heule's @('drat-trim') tool, for checking SAT solver proofs, is now
 available in @('tools/drat-trim').</p>

 <p>Matt Kaufmann and Cuong Chau have formalized the overspill property in
 ACL2(r), see @('nonstd/nsa/overspill.lisp').</p>

 <p>The new @('clause-processors/induction') book demonstrates a (not very
 practical) clause processor that does induction.</p>

 <p>The new directory @('projects/fifo') has a list-based FIFO implementation,
 that has some properties proven about it.</p>

 <p>The new book @('books/tools/include-an-arithmetic-book.lisp')
 provides short-hand includes of the arithmetic libraries, including
 various configurations of @('arithmetic-5').</p>

 <p>The @('misc/assert') book is now documented; see for instance @(see
 assert!).</p>

 <p>The documentation for @(see data-structures) is now included in the manual;
 previously it was excluded because of name conflicts with other libraries, but
 these have now been resolved.</p>

 <h3>Name Changes</h3>

 <p>As mentioned above, the newest @(see rtl) library is now in an @('RTL')
 package.</p>

 <p>The @(see bitops) library is now in a new @('BITOPS') package.  See below
 (under ``bitops'') for more information and suggestions about porting books.</p>

 <p>Renamed @('remove-keywords') to @('remove-any-keywords') in
 @('coi/nary/nary.lisp') to avoid a name conflict between the @('coi') and
 @('ccg') books; also updated the @('nary') workshop books.</p>


 <h3>@(see std)</h3>

 <p>The @(see b*) book has moved from @('tools/bstar') to @('std/util/bstar').
 There is a stub in the previous location.  As a special compatibility measure,
 this stub will be kept available for two releases.</p>

 <p>Added new @(see print-legibly) and @(see print-compressed) functions to
 @(see std/io).  These can print to @(':object') channels with or without @(see
 serialize)-style compression, and have the necessary theorems about state and
 output-channel preservation.</p>

 <p>There is new syntactic sugar based on @(see define)'s named return values.
 The new @(see defret) macro offers a more comfortable syntax for proving
 theorems about return values by their name.  Also, the new <see topic='@(url
 patbind-ret)'>ret</see> binder for @(see b*) allows you to name the bundled
 return values from a @(see define) and then access individual components using
 a C-like or @(see std::defaggregate)/@(see fty::defprod)-like @('.') syntax.</p>

 <p>The @(see define) macro now checks the arity of @(':returns') specifiers
 when possible.</p>

 <p>Some @('std/lists') books have been tweaked:</p>

 <ul>

 <li>The @(see acl2-count) book now provides stronger rules.</li>

 <li>The @('equal-sets') book now includes the lemma
 @('set-equiv-of-nil').</li>

 <li>The @('append') book now includes a few rules about (ca/dr (append ...))
 to std/lists.  (Two of the new rules are disabled, and there's a theory
 invariant to make sure things stay reasonable.)</li>

 <li>The @('duplicity') book now have stronger theorems relating @(see
 duplicity) to @(see member-equal).</li>

 </ul>


 <h3>@(see oslib)</h3>

 <p>Added a new @(see oslib::universal-time) function.</p>

 <p>Fixed a raw lisp bug with the definition of @9see oslib::ls), and added a
 regression test.</p>

 <p>Fixed minor bugs with @(see oslib::copy).</p>


 <h3>@(see bitops)</h3>

 <p>Bitops is now in a package.  To minimize backwards incompatibility, the new
 package imports a lot of stuff that you might not expect.  For instance all of
 the @(see logops-definitions), and their recursive @('**') variants are still
 found in the ACL2 package, as are most of the bitops rulesets, its new
 function definitions, and many frequently instantiated theorems.  When
 updating your books, you may find it convenient to import
 @('*bitops-exports*') into packages that use bitops functions.</p>

 <p>Extended the @(see bitops::bitops/merge) book with several new 256- and
 512-bit merges, @(see bitops::merge-8-u2s), and improved its
 documentation.</p>

 <p>Added @(see nth-slice128).</p>


 <h3>@(see fty::fty)</h3>

 <p>The case macros from @(see fty::defflexsum) and @(see fty::deftranssum) now
 require a variable, and cannot bind that variable itself, because the syntax
 for doing so was too weird and unintuitive.  They can now also be used to
 carry out type-checks, e.g., @('(foo-case x :mytag)') now returns true when
 @('x') has tag @(':mytag').</p>

 <p>The macros @('defoption') and @('deftranssum') macros, formerly part of
 @(see vl), are now integrated into the @(see fty::deftypes) framework.</p>


 <h3>@(see xdoc)</h3>

 <p>The fancy viewer's jump-to box should perform better.  It now suggest exact
 name matches first and otherwise shows results in importance order, instead of
 alphabetical order, which may be better when there are many matches.</p>

 <p>The fancy viewer now features a mobile-friendly version with many features.
 This should greatly improve access to ACL2 documentation at parties, sporting
 events, and other social occasions.</p>

 <p>Fixed a bug with @('<em>') tag handling that affected the @(':xdoc')
 command and Emacs-based @(see acl2-doc) tool.</p>

 <p>Fixed a bug with using multiple @(see defsection) extensions with the same
 name.  Defsection now requires a non-nil symbol as the section name.</p>

 <p>As the manual has grown substantially, some memory management measures have
 been taken in @('doc/top.lisp').</p>


 <h3>@(see quicklisp)</h3>

 <p>The approach to distributing Common Lisp libraries has been updated to use
 the new <a href='http://www.quicklisp.org/beta/bundles.html'>Quicklisp
 bundles</a> feature.  Some additional Common Lisp libraries have been
 added to the bundle.</p>

 <p>The @(see tshell) library is now based on the <a
 href='https://github.com/jaredcdavis/shellpool'>Shellpool</a> Common Lisp
 library (via @(see quicklisp)).  This may improve reliability and cross-lisp
 portability for @('tshell') itself and also for libraries like @(see satlink)
 which are based on it.</p>


 <h3>@(see vl), @(see esim), and now @(see vl2014)</h3>

 <p>VL and ESIM have undergone major changes, including a fork of VL.  For
 details about these changes, see @(see note-7-1-vl).</p>


 <h3>Other Libraries</h3>

 <p>Ben Selfridge's @(see leftist-trees) library is now available under an
 MIT/X11 style license instead of the GNU General Public License.</p>

 <p>The bounding theorems for @(see logext) in @('ihs/logops-definitions') have
 been tightened.</p>

 <p>For the @(see tau-system), there is now a @(see UNARY--) bounder in
 @('tau/bounders/elementary-bounders').</p>

 <p>The @(see defsort) macro has been enhanced to better support the fixtype
 discipline of the @(see fty::fty) library.  In support of this, it now
 requires a stricter transitivity property, i.e., the comparison function must
 support unconditional transitivity, regardless of element type.  (This is
 typically easy to achieve by using @('<<') as a fallback in case of malformed
 elements.)</p>

 <p>The Codewalker demo books have been improved to use built-in function
 nat-listp and weaken the hyps (state invariant) so that the state components
 consist of integers, not naturals.</p>

 <p>@(see gl) now uses an improved theory for better @(see
 def-gl-clause-processor) event performance.</p>

 <p>The @(see template-subst) tool now has some extended repetition
 capabilities.</p>

 <p>Various other libraries have received minor cleanups.</p>


 <h3>Build System Updates</h3>

 <p>@(see build::cert.pl), et al. now tolerate @('( include-book...') instead
 of @('(include-book...'), etc.</p>

 <p>Errors during portcullis events (i.e., @('.acl2') files) should now cause
 certification to fail; many books have been updated to avoid problems that
 were, until now, just being ignored.</p>

 <p>Various updates have been made to the Jenkins scripts to keep things up to
 date.</p>

 <p>For most Lisps, @(see build::cert.pl) will now include garbage collection
 messages in output logs files.  This may occasionally be useful when debugging
 performance issues.</p>

")


(defxdoc note-7-1-vl
  :parents (note-7-1-books)
  :short "Notes about changes to @(see vl) and @(see esim) in ACL2 Version
7.1."

  :long "<h3>VL Fork</h3>

 <p>There have been many changes to @(see vl) and @(see esim).  Most notably,
 VL has been forked into two versions.</p>

 <dl>
 <dt>@(see vl2014) is a ``stable'' fork of VL.</dt>
 <dd>It lives in a new directory: @('books/centaur/vl2014')</dd>
 <dd>It uses the @('VL2014') package.</dd>
 <dd>It continues to work with @(see esim) and other, older tools.</dd>
 <dd>It is no longer under active development by Centaur.</dd>

 <dt>@(see vl) continues as the ``development'' version of VL.</dt>
 <dd>It continues to live in: @('books/centaur/vl').</dd>
 <dd>It continues to use the @('VL') package.</dd>
 <dd>It <b>no longer supports @(see esim)</b>.</dd>
 <dd>It remains under active development.</dd>
 <dd>It targets a new backend (instead of esim) which is still under development.</dd>
 <dd>It may be rather unstable and not yet particularly usable.</dd>
 </dl>

 <p>The new @('vl') code base is in many cases significantly different than
 @(see vl2014).  It features a new, more strongly typed expression
 representation, generally better abstractions for working with
 scopes/hierarchy and types, and new approaches to elaboration and sizing that
 can handle much more of SystemVerilog.  More information on the motives and
 consequences of this split can be found in the documentation for @(see
 vl2014).</p>

 <p>Largely in support of this fork, many books have been reorganized.  Many
 books that are specific to the VL/ESIM flow have been moved into the ESIM
 directory:</p>

 @({
    centaur/vl/top.lisp --> centaur/vl/defmodules.lisp (with a stub)
    centaur/vl/defmodules.lisp --> centaur/esim/defmodules.lisp
    centaur/vl/translation.lisp --> centaur/esim/translation.lisp
    centaur/vl/toe --> centaur/esim/vltoe (filenames have been unsmurfed)
    centaur/vl/util/esim-lemmas.lisp --> centaur/esim/vltoe
    centaur/vl/transforms/occform/* --> centaur/esim/occform
 })

 <p>Various other files have also been moved into ESIM:</p>

 @({
    centaur/tutorial --> centaur/esim/tutorial
    centaur/vcd --> centaur/esim/vcd
    centaur/regression --> centaur/esim/tests
 })

 <p>Many other minor file-name changes have been made to help improve the
 organization of the code base.</p>

 <p>The various VL <i>flows</i> are also now better separated.  For
 instance:</p>

 <ul>

 <li>The ESIM flow no longer performs certain linter checks that are better
 handled by VL-Lint.  For instance, it no longer generates a classic
 use-set-report since the new Lucid reporting is much better.</li>

 <li>The @('vl model') command (based on the ESIM flow) is no longer used in
 the module browser.  Instead, the module browser now reads @('.vlzip') files
 that are produced by the @('vl zip') command, which is independent of
 ESIM.</li>

 </ul>


 <h3>Extended Support for Verilog/SystemVeriog</h3>

 <p>The new VL (and in some cases VL2014) now have better support for at least
 the following Verilog/SystemVerilog features:</p>

 <ul>
 <li>@('.*') connections that involve interface ports,</li>
 <li>@('return') statements in functions,</li>
 <li>@('inside') expressions like @('a inside {b, c, [d:e]}'),</li>
 <li>@('generate') constructs,</li>
 <li>System functions like @('$bits') and @('$clog2'),</li>
 <li>Unpacked dimensions in various contexts,</li>
 <li>Matched @('end : foo') style endings on blocks,</li>
 <li>Declarations on unnamed blocks,</li>
 <li>Typedefs with a single unpacked dimension, i.e., @('typedef ... foo_t [3]'),</li >
 <li>Ports whose expressions involve parameters,</li>
 <li>Scope expressions and other complex hierarchical expressions,</li>
 <li>Module level begin/end blocks (not in the spec but supported by simulators),</li >
 <li>Package imports in block statements, functions, and tasks,</li>
 <li>Certain complex assignment patterns,</li>
 <li>The @('`\"'), @('`\\`\\\"'), and @('``') escapes in @('`define') macros,</li>
 <li>Certain macro invocations in @('`include')/@('`ifdef') forms,</li>
 </ul>


 <h3>@(see vl::vl-lint) Improvements</h3>

 <p>The loader works harder to attach parse-time warnings to the appropriate
 modules.</p>

 <p>The new @(see vl::lucid) check is a far more capable check for unused,
 unset, and multiply driven wires, with proper understanding of SystemVerilog
 scoping.  The old use-set and multidrive warnings have been retired.</p>

 <p>Heuristic improvements have been made to leftright checking,
 extension/fussy size warnings for @(''1')/@(''0')/..., and duplicate instance
 checking involving interfaces and portless modules.  Extension warning
 heuristics are also now attachable.</p>

 <p>Improved the warning messages for zero-sized replications, overflowing
 integer literals, and generally for warnings where expressions involve
 parameters after unparameterization.</p>

 <p>Portcheck now warns about stylistically undesirable ports such as
 @('foo[3:0]').</p>

 <p>There is now a basic suite of system-level tests directed at the linter;
 see the @('linttest') directory.  These tests have shed light on many minor
 linter bugs.</p>")




(defxdoc note-7-0-books
  :parents (note-7-0 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 7.0 (January
 2015)"
  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 6.5 and 7.0.</p>

 <p>The <a
 href='https://github.com/acl2/acl2/wiki/Release-version-numbers'>acl2-books
 Wiki page on Release Version Numbers</a> gives the Git/SVN revision numbers
 corresponding to releases.  See also @(see note-7-0) for the changes made to
 ACL2 itself.  For additional details, you may also see the raw <a
 href='https://github.com/acl2/acl2/commits/master'>commit log</a>.</p>

 <h2>Organizational, Build System, and Name Changes</h2>


 <h3>Source Code Moved</h3>

 <p>The ACL2 Community Books and ACL2 System source code repositories have been
 merged into one repository and are now available at</p>

 <box><p><a
 href=\"https://github.com/acl2/acl2\">https://github.com/acl2/acl2</a></p></box>

 <p>See the @('Readme.md') file found there for more details.  See also the
 @(see git-quick-start) guide if you are interested in contributing.</p>



 <h3>Deleted Stubs</h3>

 <p>When we move a book, we often add a <b>stub</b> book in its previous
 location to help you transition your @(see include-book) commands.  The @(see
 build::cert.pl) build system prints warnings when a stub book is being
 included.</p>

 <p>Stub books have a lifespan of one release.  The following books were stubs
 in ACL2 6.5, so we've deleted them.</p>

 @({
      Previous Location                New Location
    ---------------------------------------------------------------
      str/*                            std/strings/*

      xdoc/portcullis                  std/portcullis
      std/osets/portcullis             std/portcullis
      std/bitsets/portcullis           std/portcullis
      std/strings/portcullis           std/portcullis

      coi/osets/instance               std/osets/instance
      coi/osets/computed-hints         std/osets/computed-hints

      centaur/bitops/sign-extend       centaur/bitops/fast-logext

    ---------------------------------------------------------------
 })


 <h3>Build System Changes</h3>

 <p>The @('arithmetic-2') library is no longer built by default when running an
 ordinary @('make').  All books that previously depended on @('arithmetic-2')
 have been transitioned to use @('arithmetic-3') instead.  If your own work
 depends on @('arithmetic-2'), you can still build these books, e.g., by running
 @('make arithmetic-2') in the @('books') directory.</p>

 <p>Many minor tweaks and cleanups have been made to the build system
 itself.</p>

 <ul>

 <li>@('cert.pl') now has better support for @(see
 provisional-certification).</li>

 <li>The @(see build::cert_param) mechanism, which is used by @(see
 build::cert.pl) to indicate that books have special requirements, is now
 documented.</li>

 <li>New @('cert_param') directives have been added to avoid certifying certain
 books on incompatible Lisps.</li>

 <li>@(see build::cert.pl) now better avoids overflowing the maximum number of
 arguments to shell commands on some platforms when certifying large numbers of
 books.</li>

 <li>The new @(':ignore-certs') feature of @(see include-book) is now used in
 special two-pass books like @('std/strings/defs-program.lisp'), and should help
 to make building these books more reliable.</li>

 <li>Hundreds of old Makefiles from the @(see books-certification-classic) era
 have been eliminated.  Some obsolete GCL-specific directives have also been
 eliminated.</li>

 <li>Installing @(see quicklisp) now works from behind a proxy.  See <i>Using a
 Proxy</i> in @(see books-certification) for details.</li>

 <li>The implementation of ``@('make everything')'' has been cleaned up.  In
 particular, it no longer sets @('USE_QUICKLISP=1') since this is not
 appropriate for some Lisps.</li>

 <li>The @('make clean') command now does a better job of cleaning up generated
 files.</li>

 </ul>

 <p>Numerous books have been patched up for better portability across Lisps and
 integration with ACL2(p).  For instance: In many cases, previous calls of @(see
 without-waterfall-parallelism) are no longer necessary, largely due to
 thread-safe memoization; several @(see oslib) functions have been extended to
 work on additional Lisps; many books with raw Lisp code now use @(see
 include-raw) for more portable compilation behavior across Lisps.</p>

 <p>Various other utilities have been made more reliable.</p>

 <ul>

 <li>For Emacs @('TAGS') users, the @('etags.sh') script has been improved to
 permit whitespace before definitions.</li>

 <li>For ACL2 packaging mechanisms, the @('fix-cert') utility has been improved
 and now includes scripts for moving ACL2 distributions.</li>

 </ul>

 <p>Supporting scripts for the <a href='http://jenkins-ci.org/'>Jenkins</a>
 continuous integration server can now be found in the @('build/jenkins')
 directory.  These scripts have received significant attention and can now
 support multi-configuration builds for checking ACL2 books compatibility with
 many host Lisps.</p>


 <h3>Name Conflict Resolution</h3>

 <p>Progress has been made toward resolving name clashes in order to be able to
 include more books together.  This work involves renaming certain lemmas and
 may require updates to your books.</p>

 <p>Arithmetic-2</p>

 <ul>
 <li>@('floor-mod-elim') no longer forces its hypothesis.</li>
 </ul>

 <p>Arithmetic-5</p>
 <ul>
 <li>@('floor-=-x/y') now has additional corollaries.</li>
 </ul>

 <p>IHS</p>
 <ul>
 <li>@('floor-mod-elim') no longer forces its hypothesis.</li>
 <li>@('floor-=-x/y') now has additional corollaries.</li>
 <li>@('justify-floor-recursion') has been renamed to @('floor-recursion').</li>
 <li>@('cancel-floor-+') has been renamed to @('cancel-floor-+-basic').</li>
 <li>@('cancel-mod-+') has been renamed to @('cancel-mod-+-basic').</li>
 <li>@('rationalp-mod') no longer requires @('(rationalp x)').</li>
 </ul>

 <p>COI/osets</p>

 <ul>

 <li>Many @('coi/osets') books are now just small wrappers around @('std/osets')
 books.</li>

 <li>COI's @('double-containment') rule has been renamed to
 @('double-containment-expensive').</li>

 </ul>


 <h3>Licensing Changes</h3>

 <p>Robert Krug's @('arithmetic-3') library of is now available under a
 BSD-3-Clause style license instead of the GNU General Public License.</p>

 <p>Several books contributed by David Rager, which were formerly released under
 the GNU General Public License or a BSD-3-Clause style license, are now instead
 released under a (more permissive) MIT/X11-style license.</p>

 <p>Several books contributed by Oracle, which were formerly released under the
 GNU General Public License, are now instead released under an MIT/X11-style
 license.</p>

 <p>The @(see ubdds) library and a few \"miscellaneous\" books have also been
 transitioned from the GNU General Public License to a 3-clause BSD style
 license.</p>

 <p>Several books in the @('coi') library, which previously lacked explicit
 license information, now have explicit MIT/X11-style licenses.</p>


 <h2>New Libraries and Documentation</h2>

 <p>The ACL2+Books manual has a great deal of new and improved content and many
 topics have been reorganized to provide a more coherent hierarchy.  Notably,
 all documentation in the legacy <i>defdoc</i> format has been rewritten into
 the @(see xdoc) format.  Some highlights:</p>

 <ul>
 <li>The @(see ihs) documentation has been considerably updated.</li>
 <li>The @(see defsort) macro is now documented.</li>
 <li>The @(see sneaky) documentation has been considerably expanded.</li>
 <li>Topics like @(see lists), @(see strings), @(see alists), etc., now
 group together some related @(see programming) functions.</li>
 </ul>

 <p>The ACL2 @(see Sidekick) is an experimental and very preliminary graphical
 add-on to ACL2.  It currently features a session viewer, theory linter, a
 horribly primitive interface to the @(see proof-builder), and a slick
 <i>Lookup</i> feature that can show you documentation and other information
 about various symbols.</p>

 <p>The new @('system/toothbrush') directory provides a way to create
 applications with ACL2 that have a much smaller memory footprint than an
 ordinary ACL2 @(see save-exec) image.  See the @('README') file in this
 directory for more information.</p>

 <p>The new @(see depgraph::depgraph) library now contains a few algorithms for
 working with dependency graphs.  It provides @(see depgraph::toposort), a
 topological sort, @(see depgraph::invert), an edge-inversion algorithm, and
 @(see depgraph::transdeps), which can compute the transitive dependencies for a
 set of nodes.  This functionality was formerly part of @(see VL) but has now
 been made more general and extracted.</p>

 <p>The new @('projects/codewalker/') directory contains Codewalker, a utility
 for exploring code in any programming language specified by an ACL2 model to
 discover certain properties of the code.  Demos of Codewalker are also in that
 directory.</p>

 <p>The new directory @('projects/hybrid-systems/') is a
 specification/verification project by Shant Harutuntian using ACL2(r) (see
 @(see real)), in support of his 2007 Ph.D. dissertation, with a few recent
 updates (because of ACL2 changes) made by Cuong Chau.</p>

 <p>There are also several new small tools and books.</p>

 <ul>

 <li>(CCL Only) The new @(see spacewalk) tool can be used to get a report about
 heap memory usage.  It may be useful for identifying unusually large functions
 and constants in your ACL2 session.</li>

 <li>The new @(see simp) tool can be used to ask ACL2 to simplify terms under
 certain hypotheses.</li>

 <li>The new tool @('misc/check-fn-inst') can be used to check the constraints
 to a functional instantiation.</li>

 <li>The new tool, @(see def-saved-obligs), can be used to save proof
 obligations for an event as independent defthms.</li>

 <li>The new tool, @('system/dead-source-code.lisp'), may be useful
 for finding dead code in the ACL2 sources.</li>

 <li>The new books @('system/cantor-pairing-bijective.lisp') and
 @('system/hl-nat-combine-onto.lisp') contain proofs of bijectivity and
 surjectivity (one-one/onto and onto, respectively) of cantor-pairing
 functions.</li>

 </ul>

 <h2>Changes to Major Libraries</h2>

 <h3>XDOC Changes</h3>

 <p>The web-based XDOC viewer has been improved.  It now uses newer versions of
 the JQuery and Typeahead libraries.  Some bugs with the typeahead (jump to) box
 have been fixed and it has been extended to show more results.  The jump-to box
 has been extended with a @('Alt+/') hotkey (or perhaps some other key
 combination like @('Ctrl+/'), depending on your browser).  Middle clicking on
 XDOC links should now properly open them in new tabs and the fonts have been
 updated.  Some ugly quotes are now replaced by ``smart'' replacements.</p>

 <p>Significant work has been done to try to make XDOC content accessible to
 search engines such as Google.  A new PHP script largely replaces previous
 failed efforts to generate \"static\" HTML files, site maps, and so forth.</p>

 <p>XDOC now supports \"resource directories\" for incorporating images, PDF
 files, and other kinds of resources.  See @(see xdoc::add-resource-directory)
 for details.</p>

 <p>XDOC now features @(see xdoc::katex-integration) for writing LaTeX-like
 formulas like @($ \\left( \\sum_{i=0}^{n} \\sqrt{f(i)} \\right) <
 \\frac{n^2}{k} $) within your documentation.  Note that ACL2's new @(see
 fancy-string-reader) can be used to make escaping simpler, and this may be
 especially useful when trying to write LaTeX-like formulas, where the escaping
 of @('\\') characters can be irritating.</p>

 <p>There are also many other minor changes:</p>

 <ul>

 <li>The @(see defpointer) macro has been integrated into XDOC itself.  (It was
 formerly only part of the ACL2 system documentation.)</li>

 <li>@(see defsection) and @(see define) now permit plain strings to be included
 among the list of events.  These strings are incorporated into the resulting
 documentation as running commentary.</li>

 <li>The @(see defxdoc), @(see defsection), and @(see define) macros now all
 evaluate the arguments to @(':short') and @(':long') instead of quoting them.
 This may make it more convenient to write macros that produce documentation
 from boilerplate templates, e.g., you can now directly write things like
 @(':short (cat ...)').</li>

 <li>Tweaked @(see defsection) so that you can give @(':extension (foo)')
 instead of just @(':extension foo').</li>

 <li>Better error handling on @(see xdoc::xdoc-extend) and @(see
 xdoc::xdoc-prepend).</li>

 </ul>



 <h3>@(see STD) Library Changes</h3>


 <h5>@(see std/basic)</h5>

 <p>Added @(see tuplep) and @(see impossible).</p>


 <h5>@(see std/lists)</h5>

 <p>Cleaned up rules about take in @(see std/lists/take).</p>

 <p>@(see replicate) is now an alias for @(see repeat) and is compatible with
 the definition of @('repeat') in the COI libraries, fixing a longstanding
 incompatibility.</p>

 <p>The @(see all-equalp) function has been added.</p>

 <p>Several lemmas about @(see intersection$), @(see intersectp), and @(see
 set-difference$) have been extracted from @(see vl) and moved into
 @('std/lists').  See for instance @(see std/lists/intersection$),
 @(see std/lists/intersectp), and @(see std/lists/set-difference).</p>




 <h5>@(see std/util)</h5>

 <p>The @(see b*) binders for @(see std::defaggregate)s now also bind the
 variable, fixing a longstanding issue.  Also, the syntax @('((prodname name))')
 is now permitted as an abbreviation for @('((prodname name) name)').  (This is
 often useful when destructuring a function's arguments).</p>

 <p>The @(see b*) binders for @(see std::defaggregate) (and also @(see
 fty::defprod)) are now extensible and can translate bindings like @('x.foo')
 into calls of user-defined functions.  See the description of <i>Extra Binder
 Names</i> in the documentation of @(see std::defaggregate) for details.</p>

 <p>The @(see std::deflist), @(see std::defalist), @(see std::defprojection),
 and @(see std::defmapappend) macros are now \"pluggable\" and can be extended
 with additional theorems; see for instance the new book
 @('std/lists/abstract.lisp').</p>

 <p>The new books @('std/util/deflist-base') and @('std/util/defalist-base')
 offer lighter-weight alternative to @('std/util/deflist') and
 @('std/util/defalist').</p>

 <p>The @(see std::defrule) book now has fewer dependencies.</p>

 <p>Documentation for @(see std::deflist) has been improved.  @('Deflist') now
 uses @(see define) so that you get a signature block in the resulting
 documentation.  The documentation for automatically generated deflist events is
 now put in a more sensible order and split off into a @('foolistp-basics')
 section underneath of @('foolistp'), to reduce the prominence of this
 \"boilerplate\" documentation.  Deflist can now also create documentation even
 in the @('already-definedp') case.</p>

 <p>Fixed an obscure bug with @(see define)'s return-specifiers that could
 affect non-executable functions that involve stobjs.</p>

 <p>The @(see define) macro now interprets @(':inline nil') as \"make this a
 <see topic='@(url defun-notinline)'>$notinline</see> function\" instead of
 \"make this a regular function instead of an <see topic='@(url
 defun-inline)'>inline</see> one.\"</p>

 <p>The @(see define), @(see defines), and also the @(see fty::deffixequiv)
 macros now have improved, more advanced default hints set for inductive proofs
 in return specs and @('deffixequiv(-mutual)') forms.</p>


 <h5>@(see std/strings)</h5>

 <p>Certification time has been improved.</p>

 <p>The @('fast-cat') book (see @(see str::cat)) now uses @(see include-raw) to
 avoid possible issues on various Lisps.</p>

 <h5>@(see std/io)</h5>

 <p>Added @(see read-file-as-string) function.</p>

 <h5>@(see std/alists)</h5>

 <p>There are some new functions: @(see fal-find-any) and @(see
 fal-all-boundp).</p>

 <p>Moved @(see worth-hashing) into @('std/alists') from
 @('misc/hons-help').</p>

 <h5>@(see std/typed-lists)</h5>

 <p>Move @(see cons-listp) and @(see cons-list-listp) out of VL and into
 @('std/typed-lists').</p>



 <h3>Defdata (Data Definition Framework)</h3>

 <p> @('Defdata') has undergone significant improvements.  Automated theorem
 proving support has been increased by a tight integration with @(csee
 Tau-system).  A significant new capability is the support for parametric
 polymorphism via @('sig') rules. There have been many improvements in its
 engineering too.</p>

 <h5>Tau Integration</h5>
 <p>
 Defdata analyzes the predicate definition of every new type and, if
 possible, produces a set of Tau rules that completely characterize
 the type. Defdata thus provides the following guarantee: If Tau is
 complete over the type reasoning theory, then adding a type to the
 current theory via @('defdata') preserves completeness.
 </p>

 <h5>Parametric Polymorphism</h5>
 <p>
 Defdata provides a new macro @('sig') which can be used to define
 signatures of polymorphic functions
 such as <tt>append</tt>, <tt>remove1</tt>, <tt>put-assoc</tt> etc:
 </p>
 @({
   (sig append ((listof :a) (listof :a)) => (listof :a))
   (sig remove1-equal (all (listof :a)) => (listof :a))
   (sig put-assoc-equal (:a :b (alistof :a :b)) => (alistof :a :b))
 })

 <p>
 Defdata automatically instantiates these generic theorems
 (type signatures) for previously defined types and as new types are defined
 after the @('sig') forms. Defdata, thus implements parametric polymorphism, by
 providing the following invariants:</p>

 <ul>
 <li> Every new defdata type is instantiated for every polymorphic
      signature (specified via sig) that matches (one of its argument
      types).</li>
 <li> Every new polymorphic signature is appropriately instantiated for
      all defdata types of the right shape in the current world. </li>
 </ul>

 <p> Dependent type hypotheses are supported by @('sig') -- e.g. the
 polymorphic signature of <tt>nth</tt> is specified as follows.  </p>

 @({
   (sig nth (nat (listof :a)) => :a
        :satisfies (< x1 (len x2)))
 })

 <h5>Other Theory Reasoning</h5>

 <p>Theory support for Records (structs) and Maps has been tuned to be more
 robust. Destructor Elimination is now available for records.</p>

 <h5>Advanced Usage</h5>
 <p>
 @('Defdata') has been re-engineered to have a plug-in like
 architecture. The following macros provide ways to extend the Defdata
 language and its semantics.</p>
 <dl>
 <dd> @('register-type') -- Register a name as a defdata type (with its associated metadata).</dd>
 <dd> @('register-data-constructor') -- Register a data constructor (for product types).</dd>
 <dd> @('register-user-combinator') -- Add user-defined syntactic sugar to the defdata language.
 e.g. <i>alistof</i> was added with minimal coding overhead using this facility (See defdata/alistof.lisp).</dd>
 <dd> @('defdata-attach') -- Replaces/subsumes) defdata-testing; it can be used to change or add defdata type metadata. </dd>
 </dl>


 <h3>Defsort</h3>

 <p>The interface to @(see defsort) has been extended, and it can now reuse
 existing list recognizers.</p>

 <p>Defsort can now (optionally) prove that the new sorting function is
 equivalent to an insertion sort.</p>

 <p>Defsort now allows extra arguments, e.g., to parameterize the sort.</p>



 <h3>Tools</h3>

 <p>The @(see include-raw) utility has been made more robust.  It now checks the
 write-date of compiled files, to avoid including stale files.</p>

 <p>The utilities @(see profile-acl2) and @(see profile-all) now work in the
 ACL2 loop, and are documented.</p>

 <p>The @('watch') utility works again.  Thanks to Bob Boyer for providing
 fixes.  To use this utility:</p>

 @({
    (include-book \"centaur/memoize/old/watch\" :dir :system :ttags :all)
    :q
    (watch)
    (lp)
    ; Now in Emacs, bring into a buffer the file reported by (watch), whose
    ; name is of the form watch-output-temp-n.lsp.  Then execute ACL2 forms.
 })

 <p>The @(see untranslate-patterns) tool is now compatible with @(see define)'s
 @(see untranslate-preprocess) hook.</p>


 <h3>OSLIB</h3>

 <p>OSLIB has been reorganized to try to make it somewhat more coherent.  Most
 files in oslib are now split up into, e.g., argv-logic.lisp (no raw code or
 ttags) and argv.lisp (actual implementation).</p>

 <p>OSLIB has new functions including @(see oslib::dirname), @(see
 oslib::basename), @(see oslib::copy), and @(see oslib::catpaths).</p>

 <p>The @(see oslib::ls), @(see oslib::ls-files), and @(see oslib::ls-subdirs)
 functions have been improved to return better error information, and made more
 portable across Lisps.</p>

 <h3>Tau</h3>

 <p>The book @('tau/bounders/elementary-bounders') has been improved by adding
 guards, thanks to Dmitry Nadezhin.</p>

 <h2>Changes to Centaur Libraries</h2>

 <h3>@(see bitops)</h3>

 <p>The new @(see bitops::bitops/part-install) macro can be used to set particular bits of an
 integer to a value.  It is somewhat similar to utilities like @(see wrb) from
 the IHS library, but its interface is perhaps more intuitive.</p>

 <p>The new @(see bitops::bitops/fast-rotate) macros provide optimized versions of @(see
 rotate-left) and @(see rotate-right).</p>

 <p>The new @(see bitops::bitops/logbitp-bounds) book provides a few lemmas relating
 @(see logbitp) to @(see expt).</p>


 <h3>@(see fty::fty)</h3>

 <p>The @(see std::deflist) and @(see fty::deflist) books are now integrated, so
 that @('fty::deflist') can provide the ordinary @('std::deflist') theorems.
 The @('fty::deflist') and @('fty::defalist') macros now provide at least @(see
 append) theorems by default.</p>

 <p>The documentation-generating macros have been enhanced.</p>

 <p>The @(see fty::deftypes) macro now uses more aggressive theory management to
 speed up certification, and also has more comprehensive error checking.</p>

 <p>The @(see fty::deffixtype) macro has better error checking.</p>

 <p>The cases macros introduced by @(see fty::deftypes) now support an
 @(':otherwise') case.</p>

 <p>The @(see fty::deftypes) @('make-') macros now disallow duplicated
 keywords.</p>

 <p>The @(see fty::deflist) and @(see fty::defalist) macros can now tolerate
 already-defined predicates.</p>

 <p>The @(see fty::basetypes) book has been filled out a bit, e.g., it now includes
 @(see maybe-natp).</p>

 <p>By default, @(see fty::deffixtype) now verifies the guards on the equivalence
 relations it introduces.</p>

 <h3>@(see Quicklisp)</h3>

 <p>Quicklisp can now read proxy information from the @('HTTP_PROXY_WITH_PORT')
 environment variable.  See also the \"Using a proxy\" page in @(see
 books-certification).  BOZO move that into Quicklisp?  Blah, all this stuff
 always ends up duplicated everywhere.</p>

 <p>Quicklisp now includes books for loading the @('uiop') library and a more
 sensible @('cl-fad') book.  These libraries may be useful for doing file system
 things.  The CCL-only restrictions on @('bordeaux-threads') and
 @('hunchentoot') have been dropped since these libraries seem to be working
 fine on modern SBCL distributions.  A book for the @('html-template') library
 has also been added.</p>

 <p>The Quicklisp build should be more robust.  It now checks for existing
 Quicklisp installations and produce a sensible error message instead of dying
 horribly.</p>


 <h3>Other</h3>

 <p>The @(see getopt) library now has a basic test suite.</p>

 <p>The @('centaur/misc/sharedlibs') code for relocating shared libraries has
 been extended with a test/demo script.  The sharedlibs functions no longer
 cause errors when used on non-CCL Lisps (they simply print a message,
 instead.)</p>

 <p>The @(see template-subst) tool has been expanded with some additional
 functions.</p>

 <p>The @(see profile-all) and @(see profile-acl2) functions can now be used
 from within the ACL2 loop instead of only from raw Lisp.</p>

 <p>The @(see flag::def-doublevar-induction) macro has been extended and improved.</p>

 <p>For @(see esim), there is a new tool for @(see stv) decomposition theorems,
 @('oracle/stv-decomp-theory-expander.lisp'), and a demo of using this tool in
 @('centaur/regression/composed-stv.lisp').  The documentation tables for STVs
 should now look nicer in the printer-friendly xdoc view.</p>

 <p>In the @(see 4v) library, there are a few new @(see *sexpr-rewrites*).</p>

 <p>Minor bug-fix to avoid complaint in an @(see aignet) @('bind-free')
 routine.</p>

 <p>Added @(see satlink::gather-benchmarks), a plugin for collecting DIMACS
 files that SATLINK sends to the SAT solver. You could use this to gather
 benchmarks for evaluating SAT solvers or for the SAT solving competitions.</p>

 <p>In @(see gl), fixed a bug in @('trace-gl-interp').</p>



 <h3>VL Changes</h3>

 <p>VL has undergone significant extensions and changes, mostly toward extending
 VL to support a subset of SystemVerilog.  VL is intended to also still support
 Verilog-2005, and in many cases its Verilog-2005 support has been improved as
 new SystemVerilog features have been implemented.  Some highlights:</p>

 <ul>

 <li>VL now has a more extensive \"systest\" suite for checking its work against
 NCVerilog and VCS, and a preliminary \"failtest\" suite for ensuring that
 certain modules with bad constructs are properly rejected.</li>

 <li>Added parsing support for many constructs such as interfaces, packages,
 generate statements, structs, unpacked arrays, etc.  The parser functions now
 pass around a \"parse state\" object and generates warnings in a more coherent
 way.  This results in certain speedups to its certification and allows for
 distinguishing the names of data types from other identifiers, which is
 necessary for parsing certain constructs.</li>

 <li>More comprehensive parameter support.  This involved reworking
 unparameterization to handle SystemVerilog data types, and adding support for
 richer expressions in wire ranges, etc., by reworking how constant expressions
 are evaluated to handle many more operators and operands of mixed sizes/types.
 Generate statements are also now supported to some degree.</li>

 <li>Added support for fancier ports, e.g., ports with data types, module
 instances with @('.name') and @('.*') style connections, and interface
 ports.</li>

 <li>Added support for combinational user-defined primitives, and at least basic
 parsing support for sequential UDPs.</li>

 <li>Added some support for SystemVerilog packages and imports.  A new
 \"scopestack\" abstraction is now widely used to provide more comprehensive
 handling of nested scopes (e.g., named begin/end blocks), packages, etc.  There
 is now some support for functions defined at the global scope.</li>

 <li>Sizing has been extended to handle unpacked arrays.  The sizing code has
 been reorganized to be more modular, and extended to handle additional
 operators.</li>

 <li>Miscellaneous improvements.  The pretty-printer has been extended to handle
 the new SystemVerilog constructs, ansi-style ports, etc.  Some transforms are
 more configurable, e.g., gate elimination can easily use alternate replacements
 for gate instances.  There is better support for @('case') statements,
 especially in @('always_comb') blocks.  Various operators are now supported to
 various degrees, e.g., @('++'), casting operators, @('$bits'), streaming
 concatenations.  The preprocessor now supports @('`define') macros with
 arguments.  The hierarchy tools have been greatly simplified.</li>

 <li>Numerous organizational changes, bug fixes, and updates to existing tools
 and transforms to keep things working.</li>

 </ul>

 <p>Besides these improvements to the core library, there have been various
 user interface improvements.  For instance, the @(see vl::vl-server) has been
 entirely rewritten and is now included in the @(see vl::kit); it allows you to
 view Verilog modules in a web browser.  The loader has been made more
 user-friendly and more gracefully handles search paths, errors, etc.  The
 @(see vl::vl-lint)er has been tweaked to provide better output and to run more
 quickly.</p>")



(defxdoc note-6-5-books
  :parents (note-6-5 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 6.5 (August
 2014)."

  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 6.4 and 6.5.</p>

 <p>The <a
 href='https://code.google.com/p/acl2-books/wiki/ReleaseVersionNumbers'>acl2-books
 Wiki page on ReleaseVersionNumbers</a> gives SVN revision numbers corresponding
 to releases.  See also @(see note-6-5) for the changes made to ACL2 itself.
 For additional details, you may also see the raw <a
 href='http://code.google.com/p/acl2-books/source/list'>commit log</a>.</p>



 <h2>Organization, Build, and Licensing Changes</h2>

 <h3>Deleted Stubs</h3>

 <p>When we move a book, we often add a <b>stub</b> book in its previous
 location to help you transition your @(see include-book) commands.  The @(see
 build::cert.pl) build system prints warnings when a stub book is being
 included.</p>

 <p>Stub books have a lifespan of one release.  The following books were stubs
 in ACL2 6.4, so we've deleted them.</p>

 @({
      Previous Location                         New Location
    ------------------------------------------------------------------
      cutil/*.lisp                              std/util/*.lisp
      tools/defconsts                           std/util/defconsts

      parallel/with-waterfall-parallelism       misc/with-waterfall-parallelism
      parallel/without-waterfall-parallelism    misc/without-waterfall-parallelism

      serialize/unsound-read                    std/io/unsound-read

      centaur/bitops/bitsets                    std/bitsets/bitsets
      centaur/bitops/bitsets-opt                std/bitsets/bitsets-opt
      centaur/bitops/sbitsets                   std/bitsets/sbitsets
    ------------------------------------------------------------------
 })


 <h3>Book Reorganization</h3>

 <p>We've moved several books to new homes in an effort to improve the overall
 organization of the books.  Users of these libraries will need to update their
 @(see include-book) commands, and in some cases, packages have also
 changed.</p>

 <p>The table below shows which libraries have moved and where they have moved
 to.  Books with stubs may continue to work until the next release, but you'll
 need to update your @('include-book')s eventually.</p>


 @({
    Stubs?     Previous Location        New Location
   ----------------------------------------------------------------------
     Yes       str/                     std/strings/

     No        memoize/                 centaur/memoize/

     No        centaur/doc.lisp         doc/top.lisp

   ----------------------------------------------------------------------
 })

 <p>The @(see defpkg) commands for @(see xdoc), @(see std/strings), @(see
 std/osets), and @(see std/bitsets) have been merged into a single
 @('std/package.lsp') file, with a single corresponding @('std/portcullis.lisp')
 file, to simplify package management.</p>


 <h3>Name Conflict Resolution</h3>

 <p>Preliminary work has been carried out toward unifying coi/std versions of
 osets.  In particular:</p>

 <ul>
 <li>The @(see std/osets) package has been changed from @('SETS') to @('SET').</li>
 <li>The @('coi/osets') library now uses the @('std/osets') package files.</li>
 <li>Some @('coi/osets') books now merely include the corresponding files from
 @('std/osets').</li>
 </ul>

 <p>The @(see std/lists) function @('repeat') has been renamed to @(see
 replicate), and had its arguments reordered, to resolve a name clash with the
 coi library.  See <a
 href='https://code.google.com/p/acl2-books/issues/detail?id=136'>Issue 136</a>
 for additional discussion about this change.</p>

 <p>The @('data-structures') library @('STRUCTURES') package has been renamed to
 @('DEFSTRUCTURE') to resolve a name conflicts with the COI books.</p>

 <p>The @(see bitops) library's @('sign-extend') function has been renamed to
 @(see fast-logext) to resolve a name conflict with the @(see rtl)
 library.</p>

 <p>The new @('tools/book-conflicts') tool can be used to detect name conflicts
 between books.  See its @('README') file for more information.</p>


 <h3>Build System Changes</h3>

 <p>Support for ACL2(r) is now directly included in the top-level Makefile.
 ACL2(r) users no longer need to use a separate build process and can now make
 use of many additional books.  Books that are incompatible with ACL2(r) should
 be annotated with @('non-acl2r') @('cert_param')s, and books that require
 ACL2(r) should have a @('uses-acl2r') cert_param.</p>


 <p>The top-level Makefile has been made more robust in various ways.</p>

 <ul>

 <li>Certification of books under @('models/y86') has a cleaner implementation.
 These books are no longer certified by the @('make') target @('all') since they
 are resource intensive.  For ACL2(h) and host Lisps that can handle this task,
 they are certified by using the target @('everything').  Also, the value of the
 @('-j') option of the @('make') command is no longer ignored.</li>

 <li>It no longer tries to build certain long-running books when USE_QUICKLISP
 is set and Hons is not present.</li>

 <li>It no longer tries to build the @(see gl) solutions book, as this can
 overwhelm modest machines.</li>

 <li>A new @('ccl-only') @('cert_param') can be used for books that require CCL.
 Used this to avoid trying to certify certain books that require, e.g., @(see
 tshell).</li>

 <li>The @(see esim-tutorial) books have been removed from @('doc/top.lisp') to
 avoid requiring Glucose to build the ACL2+Books manual.</li>

 <li>Certain problematic books have been annotated with @(see
 non-parallel-book), to avoid incompatibilities with @(see
 waterfall-parallelism) problems on ACL2(p).</li>

 </ul>


 <p>The @(see build::cert.pl) build system has been enhanced in many ways.  Of
 particular note, it now deals more automatically with portcullis files, which
 may help to improve the reliability of including uncertified files.  Other
 improvements include:</p>

 <ul>
  <li>Better support for generated books</li>
  <li>Support for ACL2 images that start up in other packages</li>
  <li>Enhanced @('--help') message with more information</li>
  <li>Added support for @(see add-include-book-dir!)</li>
  <li>More informative error messages in certain cases</li>
  <li>Miscellaneous, minor bug fixes, e.g., support for @('$') in book names.</li>
 </ul>


 <p>The build speed has been improved in various ways.</p>

 <ul>

 <li>Many books have reordered @(see include-book) to take advantage of new
 optimizations in ACL2.</li>

 <li>The performance of the @('tau/bounders/elementary-bounders') book has been
 significantly improved, reducing the critical path time for the @('make all')
 target.</li>

 <li>A computationally expensive proof has been split out of the
 @('defung-stress') book, also substantially improving the critical path for
 @('make all').</li>

 <li>Reduced dependencies in @(see std/util), @(see std/lists), @(see
 std/alists), and @(see xdoc) to speed up certification.</li>

 </ul>

 <p>Added a TAGS target to the Makefile.</p>

 <p>Added scripts to support using a <a
 href='http://jenkins-ci.org/'>Jenkins</a> continuous integration server to
 continually rebuild ACL2 and the books on various platforms.</p>


 <h3>Licensing Changes</h3>

 <p>Books contributed by Computational Logic, Inc. are now licensed under
 a (more permissive) 3-clause BSD style license instead of the GNU General
 Public License.</p>

 <p>Books contributed by Centaur Technology, Inc. are now licensed under a (more
 permissive) MIT/X11 style license instead of the GNU General Public
 License.</p>

 <p>Books contributed by Jared Davis / Kookamara are now licensed under an
 MIT/X11 style license instead of the GNU General Public License.</p>

 <p>Many books that lacked explicit licensing information have been updated to
 include appropriate copyright headers.</p>


 <h2>New Libraries, Demos, and Documentation</h2>

 <h5>New Libraries and Tools</h5>

 <p>The @('workshops/2014') directory contains contributions from the ACL2
 Workshop for 2014.</p>

 <p>The new @(see remove-hyps) tool may be useful for identifying unnecessary
 hypotheses in theorems.</p>

 <p>@(see fty::fty) is a new library offers functionality similar to @(see std)
 or @(see defdata) libraries.  This library enforces a certain fixing-function
 discipline and may help to avoid many type-like hypotheses on theorems.</p>

 <p>The new book @('tools/rewrite-with-equality.lisp') is a certified clause
 processor that causes certain equality hypotheses to cause massive substitution
 of the \"good\" term for the \"bad\" term in clauses that are stable under
 simplification.</p>

 <p>The new @(see with-supporters) macro can be used to automatically produce
 redundant versions of events that are needed from local include books.</p>

 <p>The new @(see flag::def-doublevar-induction) macro can be used to create
 certain kinds of induction schemes, and may be especially useful for proving
 @(see congruence) rules about mutually recursive functions.</p>

 <p>The new @(see nrev) book is something like @('nreverse').  It can be used to
 implement in-order, tail-recursive list processing functions.  With a trust
 tag, these functions can avoid the memory overhead of a final @(see
 reverse).</p>

 <p>The new @(see fast-alist-pop) function provides something akin to
 @('remhash') for fast alists, with various restrictions and limitations.</p>

 <p>The new @('system/hons-check') books provide some basic tests for the @(see
 hons-and-memoization) code.</p>

 <p>The new @('oracle/') directory contains tools and examples from Oracle,
 Inc.</p>

 <h5>New Demos</h5>

 <p>A new demo, @('demos/tutorial-problems/equivalence-of-two-functions'), shows
 some ways to prove the equivalence of two functions that recur in different
 ways.</p>

 <p>A new demo, @('demos/knuth-bendix-problem-1.lisp'), has been added.</p>

 <p>COI's @('defung') has a new fractran example: see
 @('coi/defung/fractran.lisp').</p>

 <p>A new demo, @('demos/gl-and-use-example.lisp'), shows a way to use GL to
 establish the crux of an unbounded theorem.</p>


 <h5>New Documentation</h5>

 <p>The @('cowles'), @(see arithmetic-1), and @(see rtl) libraries now
 have some XDOC documentation.</p>

 <p>There are now some preliminary recommendations for @(see best-practices) for
 developing ACL2 books.</p>

 <p>The documentation for portions of the @(see ihs) library and @(see plev) had
 been inadvertently excluded from the manual, but are now included.</p>

 <p>A new topic describes some noteworthy @(see clause-processor-tools).</p>

 <p>The topic hierarchy has received some attention, e.g., all topics that were
 formerly listed under the grab-bag @('switches-parameters-and-modes') have been
 relocated to more suitable homes.</p>

 <p>Converted the documentation for @(see esim), @(see b*), and other topics
 into @(see xdoc) format.</p>

 <p>Many topics have been improved by eliminating typos, making minor
 clarifications, adding appropriate cross-references, fixing broken links, and
 ensuring that @(':parents') are correct.</p>



 <h2>Changes to Major Libraries</h2>

 <h3>XDOC Changes</h3>

 <p>The new @(see xdoc::order-subtopics) command can be used to control the
 order that subtopics are presented in.</p>

 <p>The \"classic\" XDOC viewer is no longer supported.</p>

 <p>The XDOC viewers have been improved in many ways.</p>

 <ul>

 <li>Fancy manuals now produce a clear error message for users of IE8 and IE9,
 and will work properly for users of IE11.  (IE10 still works, as before).</li>

 <li>Fancy manuals now load much more quickly (faster jump-to box
 initialization).</li>

 <li>The :doc command and the @(see acl2-doc) tool now show URLs for external
 links.</li>

 <li>XDOC now includes tools that can create a <a
 href='http://www.sitemaps.org/'>sitemap</a> and other \"static\" HTML files,
 which may be useful for search engine optimization.</li>

 <li>Added @('.htaccess') files to fancy manuals, which can enable server-side
 compression for significant file size/performance improvements.</li>

 </ul>


 <p>Various bugs have also been fixed in the core XDOC system.</p>

 <ul>

 <li>The @('@(def ...)') directive sometimes printed the wrong event; this has
 been fixed.  It also now handles mutually recursive functions more nicely.</li>

 <li>The @(see xdoc::save) command should no longer cause an error when trying
 to write manuals to paths like @('~/my-manual').</li>

 <li>Fixed bugs in XDOC's handling of <tt>@@('...')</tt> and <tt>@@({...})</tt>
 directives, and otherwise improved error messages with more context.</li>

 <li>Fixed a problem with @(see xdoc::xdoc-extend) when the topic to extend
 lacked a @(':long') string.</li>

 </ul>

 <p>Other minor changes:</p>

 <ul>

 <li>XDOC now uses @(see str::pretty) instead of @(see fmt-to-string) and the
 preprocessor uses @(see state) less than before.</li>

 <li>Factored xdoc tests out of the main directory and excluded them from the
 basic build, to improve build times.</li>

 </ul>



 <h3>@(csee Std) Library Changes</h3>

 <h5>@(see std/basic)</h5>

 <p>A new book of basic @(see induction-schemes) has been added.</p>

 <p>Certain equivalence relations like @(see chareqv) and @(see streqv) have
 been factored out of the @(see std/strings) library and moved into
 @('std/basic') instead, mainly to improve integration with the new @(see
 fty::fty) library.</p>

 <p>@(see lnfix) and @(see lifix) are now enabled, inlined functions instead of
 macros.  This may help to simplify guard obligations in functions that call
 @('lnfix') and @('lifix').</p>


 <h5>@(see std/lists)</h5>

 <p>An @(see std/lists/update-nth) book has been added.</p>

 <p>A @('remove-duplicates') book has been added with lemmas about @(see
 remove-duplicates-equal) and @(see hons-remove-duplicates).</p>

 <p>Added a missing rule about @(see acl2-count) to
 @('std/lists/acl2-count').</p>

 <p>@(see uniquep) no longer uses @(see equality-variants).  Theorems that
 target @('uniquep') should be rewritten in terms of @('no-duplicatesp').</p>

 <p>Various books have been reorganized to reduce dependencies.</p>


 <h5>@(see std/alists)</h5>

 <p>The general purpose alist functions @(see append-alist-vals) and @(see
 append-alist-keys) have been moved out of @(see vl) and into @(see
 std/alists).</p>

 <p>There are new books for @(see alist-fix) and @(see hons-remove-assoc).</p>

 <p>The new @('fast-alist-clean') book includes lemmas about @(see
 fast-alist-fork) and @(see fast-alist-clean).</p>

 <p>Various books have been reorganized to reduce dependencies.</p>


 <h5>@(see std/osets)</h5>

 <p>Most osets functions are now disabled by default.  They can be re-enabled
 using the ruleset @('set::definitions').</p>

 <p>Some useful but sometimes expensive rules, including for instance the @(see
 set::pick-a-point-subset-strategy) and @(see set::double-containment), and also
 including other rules such as the transitivity of @(see set::subset), are now
 disabled by default.  They can be re-enabled using the ruleset
 @('set::expensive-rules').</p>


 <h5>@(see std/util)</h5>

 <p>Some new macros have been added.</p>

 <ul>

 <li>@(see std::defines) can introduce mutually recursive functions, using a
 @(see std::define)-like syntax, and features automatic integration with @(see
 make-flag).</li>

 <li>@(see std::defval) is like @(see defconst) but has @(see xdoc) integration.</li>

 <li>@(see std::defsum) is a preliminary macro for tagged union types.</li>

 <li>@(see std::defaggrify-defrec) adds @(see std::defaggregate)-style emulation
 for structures introduced using @('defrec').</li>

 </ul>


 <p>The @(see std::define) macro has been improved in many ways.</p>

 <ul>

 <li>It has been modified to make it easier to extend, largely in support of
 @(see std::defines).</li>

 <li>It now uses @(see with-output) to avoid printing so much output.</li>

 <li>Theorems introduced by @(see std::returns-specifiers) now often have better
 names, and the name can also be controlled using @(':name').</li>

 <li>The new @(see std::more-returns) macro allows for additional @(see
 std::returns-specifiers) style theorems after a @('define').</li>

 <li>A performance bug with the @(see std::var-is-stobj-p) function, notably
 used by @('define'), has been fixed.</li>

 <li>Experimental <i>post-define hooks</i> can allow for custom actions to be
 carried out after submitting a @('define'); such a hook allows for a tight
 integration between @('define') and the new @(see fty::fty) library.</li>

 <li>New options allow you to avoid introducing an encapsulate and to name and
 save the termination proof.</li>

 </ul>

 <p>Other macros have also been improved in various ways.</p>

 <ul>

 <li>@(see std::defredundant) tool has been expanded to better handle @(see
 mutual-recursion) and <see topic='@(url macro-aliases-table)'>macro
 aliases</see>.</li>

 <li>@(see std::defmvtypes) now has smarter handling of @(see force).</li>

 <li>@(see std::defenum) now automatically produces a fixing function and
 forward-chaining rule to give the possible values of the objects.</li>

 <li>@(see std::defrule) now has a @(':local') option.</li>

 <li>@(see std::deflist) is now smart enough to tell whether functions are
 defined; its former @(':already-definedp') option is now useless and, hence,
 deprecated.</li>

 <li>@(see std::defprojection) now uses @(see nrev::nrev) instead of optimizing
 things with @('nreverse') directly, reducing the use of trust tags.</li>

 <li>@(see std::defprojection) now accepts @(see std::define)-like syntax for
 @(see std::extended-formals) and @(see std::returns-specifiers).</li>

 <li>A bug with @(see std::defprojection)'s @('subsetp') theorem has been
 fixed.</li>

 </ul>

 <p>Many macros now have a @(':verbosep') option that can be used to disable
 output suppression.</p>

 <p>The @('std/util') testing code has been factored out into a new
 @('std/util/tests') directory.</p>



 <h5>@(see std/typed-lists)</h5>

 <p>There are now books for many built-in ACL2 list recognizers that were
 previously not covered, e.g., @(see boolean-listp), @(see integer-listp),
 etc.</p>


 <h5>@(see std/strings)</h5>

 <p>Many logical definitions throughout the @(see std/strings) library have been
 cleaned up.  Also, many definitions have been changed to use @(see std::define)
 for better documentation.</p>

 <p>The new book @('std/strings/defs-program') contains @(see program) mode
 definitions of most functions in the @('std/strings') library.</p>

 <p>The new @(see str::pretty) routine can convert arbitrary ACL2 objects into
 pretty-printed strings.  Is a fast, state-free, logic mode reimplementation of
 much of ACL2's pretty printer.</p>

 <p>There are now a much richer collection of numeric functions, especially for
 non-decimal bases; see @(see str::numbers).</p>

 <p>The string library now has a very efficient, bitset-like way to represent
 sets of characters, and some functions for working with these character
 sets. See @(see str::charset-p).</p>


 <h5>@(see std/io)</h5>

 <p>The @(see read-string) function will now produce better error messages and
 can (optionally, via raw Lisp) avoid checking @('bad-lisp-objectp'). </p>


 <h3>Defdata Changes</h3>

 <p>Defdata's output has been tweaked.</p>

 <p>The @(see defdata) library now supports range types.</p>

 <p>Counterexample generation has been updated to use tau instead of the former
 @('graph-tc') book, and has many other updates.</p>


 <h3>COI Changes</h3>

 <p>COI's @('def::signature') macro now has support for generalized
 congruences.</p>



 <h3>@(see Quicklisp) and @(see OSLIB)</h3>

 <p>The experimental @(see quicklisp) build has been updated in many ways.
 Quicklisp files are now installed under the @('centaur/quicklisp/inst')
 directory instead of the user's home directory.</p>

 <p>The Quicklisp install can be carried out using a proxy.</p>

 <p>The @(see quicklisp) books now include support for the @('bordeaux-threads')
 and @('hunchentoot') libraries.</p>

 <p>@(see oslib::getpid) has been extended to work on Lisps other than CCL.</p>

 <p>Added minimal tests to @(see oslib) functions such as @(see
 oslib::file-kind) and @(see oslib::date).</p>

 <p>OSLIB has new @(see oslib::lisp-type) and @(see oslib::lisp-version) functions.</p>

 <p>A new book, @('centaur/misc/sharedlibs'), may be useful for relocating @(see
 save-exec) images that require shared libraries for CCL/Linux systems.</p>

 <p>We have remove dependencies on @('iolib') since its build does not seem to
 be reliable.</p>


 <h2>Changes to Centaur Libraries</h2>


 <h3>@(see GL::GL) Changes</h3>

 <p>The @('rtl9') library has been updated to better support GL.</p>

 <p>GL has better @(see if) handling, and as a result may be better able to cope
 with unsatisfiable path conditions (i.e., unreachable code regions) when using
 SAT-based @(see gl::modes).</p>

 <p>New @(see gl::preferred-definitions) may slightly improve performance of
 bit-vector operations like @(see logcar), @(see logcdr), @(see loghead), and
 @(see logtail).</p>

 <p>Some symbolic arithmetic functions have been changed so as to possibly
 improve AIG performance.</p>

 <p>GL's rewrites to @(see 4v) constants have been improved.</p>

 <p>The new macro @(see gl::gl-thm) is like @(see gl::def-gl-thm), but doesn't
 store the theorem.  That is, it's like @(see thm) is to @(see defthm).
 Similarly, @(see gl::gl-param-thm) is to @(see gl::def-gl-param-thm), and @(see
 gl::def-gl-rule) is similar to @(see std::defrule).</p>

 <p>The definitions of @('def-gl-thm'), etc., have been simplified, @(see
 gl::gl-hint) can now be told which GL clause processor to use.</p>

 <p>Minor bugs have been fixed.</p>
 <ul>

 <li>GL's @(see gl::def-gl-rewrite) macro has been reworked to avoid the
 possibility of dropping rules when books are included in different orders.</li>

 <li>The GL interpreter now uses the @('clk') from the given @(see
 gl::glcp-config).</li>

 </ul>

 <p>The documentation for GL has been generally improved.</p>


 <h3>@(see VL) Verilog Toolkit</h3>

 <p>VL has been significantly refactored.  All of the internal @(see vl::syntax)
 is now based on @(see fty::fty), which is a major change.  The representation
 of @(see vl::statements) is especially different.</p>

 <p>VL is beginning to gain support for some limited SystemVerilog constructs.
 This is a major change that affects all areas, e.g., lexing, parsing, syntax,
 and transformations.</p>

 <p>VL now support certain kinds of combinational always blocks.  It also
 supports richer edge-triggered always blocks, including, e.g., registers with
 asynchronous set/reset signals.</p>

 <p>Many bugs have been fixed, some severe.  For instance, VL was incorrectly
 translating BUF, NOT, and XNOR gates with \"extra\" terminals.  The new VL
 @('systest') directory includes various end-to-end tests of VL's translations
 of certain modules.</p>

 <p>Warnings have been improved.  For instance, VL now warns about 0-bit
 replications since some Verilog tools do not implement them correctly.</p>

 <p>Many ttags have been removed from VL, using @(see nrev::nrev).</p>

 <p>VL's always/delay transforms can now optionally produce less bitblasted
 modules.</p>

 <p>The @(see vl::kit) includes new commands such as @('vl gather') and many
 commands have additional options.  It also now prints backtraces on errors for
 improved debugging.</p>

 <p>Numerous other minor bug fixes, extensions, performance improvements,
 etc.</p>


 <h3>Other Centaur Libraries</h3>

 <p>@(see satlink) now uses @('glucose-cert') instead of @('lingeling') as the
 default SAT solver.</p>

 <p>The default @(see sexpr-rewriting) rules have been expanded and improved.
 These changes may improve decomposition proofs and also the performance of
 GL-based STV proofs.</p>

 <p>@(see tshell) should now handle interrupts more reliably.</p>

 <p>The executable counterparts of @(see symbolic-test-vectors) are now disabled
 by default.</p>

 <p>There is now better support for decomposition proofs of @(see
 symbolic-test-vectors), see files such as
 @('centaur/esim/stv/stv-decomp-proofs*') and
 @('centaur/regression/composed-stv.lisp').</p>

 <p>The new @(see stv-run-for-all-dontcares) function is a less conservative
 alternative to @(see stv-run).</p>

 <p>Some lemmas have been localized in @(see esim).</p>

 <p>@(see aignet) now has a basic @('aignet-print') function for debugging.</p>

 <p>The @(see bridge::json-encoding) routines now use @(see define) for better
 documentation.</p>

 <p>Some @(see aignet) functions and @('numlist') are now tail recursive.</p>

 <p>The @(see bitops) @('ihsext-basics') book has additional rules about @(see
 lognot) and @(see logmask).</p>

 <p>Improved and documented the @(see logbitp-reasoning) hint.</p>

 <p>Added @(see bit->bool) to the @(see bitops) library.</p>

 <p>The new @('centaur/bitops/contrib') directory contains additional lemmas.</p>


 <h2>Other Changes</h2>

 <p>(File interface/emacs/inf-acl2.el) One now gets a clear error, suggesting a
 solution, when Emacs command @('meta-x run-acl2') cannot find an ACL2
 executable.  Thanks to Scott Staley for helpful correspondence leading to this
 fix.</p>

 <p>The @(see make-flag) tool now uses slightly faster, more robust hints.</p>

 <p>The @(see witness-cp) clause processor has been made more flexible.</p>

 <p>The @('clause-processors/unify-subst') and @('clause-processors/generalize')
 books have been reworked to avoid nearly duplicate definitions.</p>

 <p>The @(see def-universal-equiv) macro now takes an @('already-definedp')
 option.</p>

 <p>The @('demos/patterened-congruences.lisp') book has been improved.</p>

 <p>The book @('centaur/misc/intern-debugging') book has been modified and
 should now be generally unnecessary, thanks to CCL improvements which have
 resolved the problems it was intended to warn about.</p>

 <p>Something happened to profiling.lisp in r2423.</p>

 <p>@(see disassemble$) now supports macro aliases.</p>

 <p>Several ordinary files that were incorrectly marked as executable are now
 properly non-executable.</p>

 <p>The tau @('elementary-bounders') book has been extended with additional
 lemmas about @(see expt) for powers of 2.</p>



 <h2>Changes to ACL2(r) Books</h2>

 <p>Many explicit function definitions have been replaced with constraints, in
 order to make theorems about those functions more useful for functional
 instantiation later.  For example, instead of insisting that @('(f+g)(x)') is
 really equal to @('f(x) + g(x)'), this is now only required for valid values of
 @('x').</p>

 <p>The theory of integration is now updated to conform to the current version
 of continuity and differentiability (which allows functions that are only
 continuous or differentiable over a particular domain).</p>

 <p>The concepts of continuity, differentiability, and integration now have both
 non-standard and classical definitions.  These are shown to be equivalent for
 classical functions without parameters.  Even when parameters are present, the
 classical definitions can be used to take advantage of important theorems, such
 as the intermediate-value theorem, mean-value theorem, fundamental theorem of
 calculus, etc.</p>")


(defxdoc note-6-4-books
  :parents (note-6-4 release-notes-books)
  :short "Release notes for the ACL2 Community Books for ACL2 6.4 (January,
 2013)."

  :long "<p>The following is a brief summary of changes made to the @(see
 community-books) between the releases of ACL2 6.3 and 6.4.  See the <a
 href='https://code.google.com/p/acl2-books/wiki/ReleaseVersionNumbers'>acl2-books
 Wiki page on ReleaseVersionNumbers</a> for svn revision numbers corresponding
 to releases.  See also @(see note-6-4) for the changes made to ACL2 itself.</p>

 <p>For additional details, you may also see the raw <a
 href='http://code.google.com/p/acl2-books/source/list'>commit log</a>.</p>


 <h3>Build System Changes</h3>

 <p>In previous versions of ACL2, the default @('make') command for building the
 Community Books could take several hours.  Starting in ACL2 6.4, the default
 build is much faster because it <b>excludes many books</b>.</p>

 <p>This particularly affects what happens when you run @('make') from the
 @('books') directory.  We have <i>not</i> changed how @('make regression')
 works from the @('acl2-sources') directory&mdash;it still builds (nearly) all
 of the books.</p>

 <p>See @(see books-certification) for details about how to use the new build
 system.</p>


 <h3>Deleted Stubs</h3>

 <p>When we move a book, we often add a <b>stub</b> book in its previous
 location to help you transition your @(see include-book) commands.  The @(see
 build::cert.pl) build system prints warnings when a stub book is being
 included.</p>

 <p>Stub books have a lifespan of one release.  The following books were stubs
 in ACL2 6.3, so we've deleted them.</p>

 @({
    Previous Location                              New Location
  -----------------------------------------------------------------------
    finite-set-theory/osets/sets.lisp              std/osets/top.lisp

    finite-set-theory/osets/map.lisp               std/osets/*
    finite-set-theory/osets/map-tests.lisp
    finite-set-theory/osets/instance.lisp
    finite-set-theory/osets/membership.lisp
    finite-set-theory/osets/sort.lisp
    finite-set-theory/osets/cardinality.lisp
    finite-set-theory/osets/under-set-equiv.lisp
    finite-set-theory/osets/quantify.lisp
    finite-set-theory/osets/computed-hints.lisp
    finite-set-theory/osets/delete.lisp
    finite-set-theory/osets/intersect.lisp
    finite-set-theory/osets/primitives.lisp
    finite-set-theory/osets/union.lisp
    finite-set-theory/osets/difference.lisp
    finite-set-theory/osets/outer.lisp
    finite-set-theory/osets/portcullis.lisp

    std/lists/make-character-list.lisp             str/*
    std/lists/coerce.lisp
    std/misc/explode-atom.lisp
    std/misc/explode-nonnegative-integer.lisp

    std/io/unsigned-byte-listp.lisp                std/typed-lists/*
    std/io/signed-byte-listp.lisp

    std/io/read-object.lisp                        std/io/base.lisp

    centaur/aig/base.lisp                          {aig,faig}-base
    centaur/aig/three-four.lisp                    faig-constructors.lisp

    centaur/misc/resize-list.lisp                  std/lists/resize-list.lisp
    centaur/misc/equal-by-nths.lisp                std/lists/nth.lisp
  -----------------------------------------------------------------------
 })


 <h3>Book Reorganization</h3>

 <p>We've moved several books to new homes in an effort to clean up the
 top-level @('books') directory.  Users of these libraries will need to update
 their @(see include-book) commands, and in some cases, packages may have also
 changed.</p>

 <p>The table below shows which libraries have moved and where they have moved
 to.  Books with stubs may continue to work until the next release, but you'll
 need to update your @('include-book')s eventually.</p>

 @({
    Stubs?     Previous Location        New Location
   ----------------------------------------------------------------------
     Yes       cutil (cutil::*)         std/util (std::*)
                                         (see also cutil/README)

     Yes       tools/defconsts          std/util/defconsts

     Yes       serialize/unsound-read   std/io/unsound-read

     No        paco                     projects/paco
     No        milawa                   projects/milawa
     No        taspi                    projects/taspi
     No        security                 projects/security
     No        security/suite-b         projects/security/sha-2
     No        wp-gen                   projects/wp-gen
     No        concurrent-programs      projects/concurrent-programs
     No        deduction/passmore       projects/equational
     No        leftist-trees            projects/leftist-trees
     No        symbolic                 projects/symbolic
     No        translators              projects/translators
     No        quadratic-reciprocity    projects/quadratic-reciprocity

     No        parallel                 misc/ or, for some books,
                                        demos/parallel or system/parallel

     No        tutorial-problems        demos/tutorial-problems

     No        workshops/2013-greve-slind    coi/defung

   ----------------------------------------------------------------------
 })

 <h3>Deprecated Books</h3>

 <p>We've deleted the RTL @('rel7') and @('rel8') directories; please upgrade to
 @('rtl/rel9').  Note that @('rel8') is essentially part of @('rel9'), so if you
 can't directly upgrade to @('rel9'), you may try replacing</p>

 @({
     (include-book \"rtl/rel8/lib/top\" :dir :system)
 })

 <p>with</p>

 @({
     (include-book \"rtl/rel9/support/lib3/top\" :dir :system)
     (include-book \"rtl/rel9/arithmetic/top\" :dir :system)
 })



 <h3>Scripts Moved</h3>

 <p>We've moved many build scripts like @(see build::cert.pl), @('clean.pl'),
 and @('critpath.pl') from the top-level @('books') directory, into a new
 @('books/build') directory.  You may need to update paths to these files in
 your Makefiles or other build scripts.</p>



 <h3>Documentation Changes</h3>

 <p>The ACL2 system documentation has been extracted from the ACL2 sources,
 converted into @(see xdoc) format, and is now located in the Community Books.
 This allows for a tighter integration between the system and book
 documentation, e.g., system topics like @(see io) can now directly link to
 related libraries like @(see std/io).  See @(see note-6-4) for details; and see
 especially the file @('system/doc/acl2-doc.lisp').</p>

 <p>A new, feature-rich Emacs-based documentation browser named @(see acl2-doc)
 has been developed by Matt Kaufmann, and has many features.</p>

 <p>We've added at least some minimal @(see xdoc) documentation for several
 @(see projects): see @(see concurrent-programs), @(see des), @(see equational),
 @(see jfkr), @(see milawa), @(see paco), @(see leftist-trees), @(see
 sha-2), @(see taspi), and @(see wp-gen).</p>

 <p>We've added significant documentation for many books and utilities,
 including at least:</p>

 <ul>
 <li>@(see build::cert.pl) - a build system for certifying ACL2 books</li>
 <li>@(see defconsts) - like @('defconst') but supports stobjs, state, and multiple values</li>
 <li>@(see defrstobj) - a macro for introducing record-like stobjs</li>
 <li>@(see bitops) - an arithmetic library especially for bit-vector arithmetic</li>
 <li>@(see def-universal-equiv) - a macro for universally quantified equivalences</li>
 <li>@(see arith-equivs) - equivalence relations for naturals, integers, and bits</li>
 <li>@(see set-max-mem) - a memory management scheme for ccl</li>
 <li>@(see str::base64) - base64 string encoding/decoding</li>
 </ul>

 <p>We've made hundreds of other minor documentation improvements, and we invite
 everyone to contribute improvements.</p>


 <h3>Enhancements to Particular Libraries</h3>

 <h4>General Libraries</h4>

 <h5>@(see std) - standard libraries</h5>
 <ul>
 <li>A new @(see std/basic) library has been added for basic definitions.</li>
 <li>Optimized bitset libraries (formerly in @(see bitops)) are now in @(see std/bitsets).</li>
 <li>@(see std/io) has a new @(see read-string) utility.</li>
 <li>@(see std::deflist) and @(see std::defprojection) macros now implement @(see std::define)-like @('///') syntax.</li>
 <li>The @(see std/util) macros now respect @(see xdoc::set-default-parents).</li>
 <li>@(see std::defaggregate) now prohibits duplicate keys in @('make-') and @('change-') macros.</li>
 <li>@(see std::defaggregate) macro now has a new @(':legiblep :ordered') option, which balances performance and legibility.</li>
 <li>@(see std::define) now saves some additional information about definitions in tables.</li>
 <li>Fixed bugs with the @(see untranslate-preprocess) support in @(see define).</li>
 </ul>

 <h5>@(see std/strings) - string library</h5>
 <ul>
 <li>Added a @('str::binify') function, similar to @(see str::hexify).</li>
 <li>Documented @('binify') and @('hexify').</li>
 </ul>

 <h5>coi - family of libraries</h5>
 <ul>
 <li>@('coi/util/defun-support') now numbers congruence theorems.</li>
 <li>@('coi/nary/nary') has been tweaked with @(see double-rewrite) and now
 has additional examples; see @('coi/nary/example2.lisp')</li>
 <li>Fixed name clashes between @('coi/generalize') and @('witness-cp')</li>
 </ul>

 <h5>@(see bitops) - arithmetic library</h5>
 <ul>
 <li>Added significant documentation, including overview documentation.</li>
 <li>Added fast @(see bitops::bitops/fast-logrev) and @(see bitops::bitops/merge) functions.</li>
 <li>Reduced dependencies and use of non-local includes.</li>
 </ul>

 <h5>@('rtl') - arithmetic library</h5>

 <ul>
 <li>@('rtl/rel9') library now certifies much faster.</li>
 <li>Clarified licensing information on RTL libraries (GPL).</li>
 </ul>

 <h5>@(see xdoc) - documentation system</h5>
 <ul>
 <li>Added support for @('<table>') tags.</li>
 <li>Added @(see xdoc::preprocessor) @('@(`...`)') syntax for Lisp evaluation within documentation strings.</li>
 <li>The @(':xdoc') command now shows where topics came from, and prints parents more nicely.</li>
 <li>@(see xdoc::save) now warns about redefined topics and broken (internal) links.</li>
 <li>@(see xdoc::save) now creates a <a href='linkcheck.html'>link checking page</a> to identify broken external links.</li>
 <li>@(see xdoc::xdoc-prepend) and @(see xdoc::xdoc-extend) now have additional error checking.</li>
 </ul>

 <h5>@(see defrstobj) - machine modeling library</h5>
 <ul>
 <li>Reimplemented defrstobj to be based on abstract stobjs.</li>
 <li>Large rstobjs are now faster to define.</li>
 <li>Good-rstobj predicates are no longer necessary.</li>
 <li>Generalized @(see def-typed-record) to support more general fixing functions,
 for better compatibility with new @(see gl) features.</li>
 <li>Moved old defrstobj code to @(see legacy-defrstobj).</li>
 </ul>


 <h5>GL and Boolean Reasoning</h5>

 <h5>@(see gl) - bit-blasting tool</h5>
 <ul>
 <li>Optimized symbolic subtraction and @(see logeqv).</li>
 <li>Optimized path condition handling in AIG modes.</li>
 <li>Added a vacuity check in AIG modes.</li>
 <li>@(see gl-mbe) has been reimplemented using @(see gl::gl-assert), a more general mechanism.</li>
 <li>A new @(see gl::gl-concretize) utility gives more control over GL in AIG modes.</li>
 <li>Added gl-force-true-strong and gl-force-false-strong.</li>
 <li>@(see logcons) can now unify with integer g-number objects.</li>
 <li>Fixed a bug with @(see gl-mbe) printing.</li>
 <li>Tweaks for better counterexample printing.</li>
 <li>Tweaks to avoid overwriting a user's gl-mode by including GL books.</li>
 </ul>

 <h5>@(see aig) and @(see aignet) - and inverter graph libraries</h5>
 <ul>
 <li>New @(see aig-constructors) ruleset.</li>
 <li>Added aignet <a href='http://fmv.jku.at/aiger/FORMAT'>aiger</a> file reader/writers.</li>
 </ul>

 <h5>@(see satlink) - interface to sat solvers</h5>
 <ul>
 <li>Improved compatibility with additional SAT solvers.</li>
 <li>Documented various @(see satlink::sat-solver-options) that are known to work.</li>
 <li>Added scripts for using solvers with (external, unverified) @(see satlink::unsat-checking) capabilities.</li>
 <li>Optimization to avoid stack overflows in @(see satlink::eval-formula).</li>
 <li>@(':verbose') mode no longer prints variable assignments (they were sometimes too long for Emacs to handle).</li>
 </ul>

 <p>@(see bed::bed) is a new, preliminary library for Boolean expression
 diagrams.</p>


 <h4>Hardware Verification Libraries</h4>

 <h5>@(see vl) - Verilog toolkit</h5>
 <ul>
 <li>Expanded @(see vl2014::always-top) with support for basic @('case') statements.</li>
 <li>Expanded @(see vl2014::expr-simp) to make more reductions and be more modular.</li>
 <li>Added new support for hierarchical identifiers.</li>
 <li>Cleaned up support for gate instances.</li>
 <li>Multiplier synthesis now better matches GL's multipliers.</li>
 <li>Modernized and documented many files.</li>
 </ul>

 <h5>@(see esim) - symbolic hardware simulator</h5>
 <ul>
 <li>Added a compiler from @(see symbolic-test-vectors) into C++ programs.</li>
 <li>Guards are now verified on @('map-aig-vars-fast').</li>
 <li>@('esim/stv/stv-decomp-proofs.lisp') adds a special theory for decomposition
 proofs; see the multiplier demo in the @(see esim-tutorial).</li>
 </ul>

 <h5>@(see 4v-sexprs) - four-valued logic of esim</h5>
 <ul>
 <li>@(see sexpr-rewriting) now works toward a fixpoint to better support decomposition proofs.</li>
 <li>Added @(see 4v-sexpr-purebool-p) for detecting pure Boolean 4v-sexprs</li>
 <li>Documented @(see sexpr-equivs).</li>
 </ul>

 <h5>@(see esim-tutorial) - ESIM hardware verification demos</h5>
 <ul>
 <li>The multiplier proof by decomposition now has comments</li>
 <li>Added a decomposition proof using rewriting, instead of by GL</li>
 </ul>


 <h4>New Tools and Examples</h4>

 <p>A new tool, @('centaur/misc/outer-local'), lets you mark events as
 local to an external context.</p>

 <p>A new tool, @('tools/last-theory-change'), lets you see when a rule was last
 enabled or disabled.</p>

 <p>A new tool, @('centaur/misc/dag-measure'), may be useful when writing
 functions that traverse directed acyclic graphs.</p>

 <p>A new book, @('misc/enumerate.lisp'), demonstrates a trick by J Moore to
 separately consider all possible cases for a particular term during a
 proof.</p>

 <p>A new book, @('misc/multi-v-uni.lisp'), includes a result from <i>A
 Mechanically Checked Proof of a Multiprocessor Result via a Uniprocessor
 View</i> by J Moore, in Formal Methods in System Design, March 1999.</p>

 <p>A new book, @('demos/patterned-congruences.lisp') demonstrates @(see
 patterned-congruence) rules.</p>


 <h4>Miscellaneous Libraries</h4>

 <p>Added some type theorems to @('regex-ui').</p>

 <p>Updated version of @('models/jvm/m1/wormhole-abstraction').</p>

 <p>@('clause-processors/magic-ev') now has special handling for OR.</p>

 <p>The @(see Cgen) library has been enhanced.</p>

 <p>@(see tshell) now has improved output-filtering capability, which @(see
 satlink) takes advantage of.</p>

 <p>@(see def-universal-equiv) now features @(see xdoc) integration.</p>

 <p>Fixed a bug related to undoing inclusion of the @('intern-debugging')
 book.</p>

 <p>Added a workaround for a program-mode bug in SULFA's
 @('sat/local-clause-simp.lisp').</p>

 <p>Fixed guard violations in @('workshops/2004/sumners-ray/support/invp.lisp')
 and @('workshops/2009/sumners/support/kas.lisp').</p>

 <p>Fixed a couple of clashes between @('arithmetic-5')/@('ihs') and @(see
 bitops).</p>

 <p>@(see milawa).  Integrated Milawa into @('books/Makefile'); fixed some
 issues with @('ccl::') prefixes and other non-portable constructs.</p>

 <p>The @('ordinals') library is now licensed under a (more permissive)
 BSD-style license.</p>


 <h3>Other Changes</h3>

 <h5>Make system</h5>
 <ul>
 <li>The Makefile has been made more robust, especially for ACL2(r).</li>
 <li>To improve the error message when attempting to use non-GNU implementations
 of @('make'), the file @('books/Makefile') has been renamed to
 @('books/GNUmakefile').  A trivial @('Makefile') which simply prints an error
 has been added for non-GNU makes.</li>
 </ul>

 <h5>XDOC Fancy Viewer - documentation web pages</h5>

 <ul>
 <li>Mostly fix back-button issues.</li>
 <li>Fixes for compatibility with Internet Explorer and Safari.</li>
 <li>Broken links now properly lead to the broken-link topic.</li>
 <li>Added \"package box\" to shows what package non-ACL2 topics are from,
     to reduce confusion.</li>
 <li>Added <a href='download/'>download this manual</a> feature.</li>
 <li>Added <a href='javascript:printer_friendly()'>printer friendly</a> feature</li>
 <li>Clarified the scope of LICENSE files in XDOC manuals.</li>
 <li>Other bugfixes and cosmetic tweaks.</li>
 </ul>")
