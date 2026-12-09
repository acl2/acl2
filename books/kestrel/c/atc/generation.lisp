; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
; Copyright (C) 2026 Kestrel Technology LLC (http://kestreltechnology.com)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C")

(include-book "../syntax/abstract-syntax-formal-mapping-inverse")
(include-book "../syntax/printer" :ttags ((:file-io!)))
(include-book "shallow-embedding")
(include-book "table")
(include-book "expression-generation")
(include-book "statement-generation")
(include-book "function-and-loop-generation")
(include-book "tag-generation")

(include-book "symbolic-execution-rules/top")

(include-book "kestrel/event-macros/applicability-conditions" :dir :system)
(include-book "kestrel/event-macros/cw-event" :dir :system)
(include-book "kestrel/event-macros/restore-output" :dir :system)
(include-book "std/system/function-symbolp" :dir :system)
(include-book "std/system/theorem-symbolp" :dir :system)
(include-book "std/strings/strprefixp" :dir :system)
(include-book "tools/trivial-ancestors-check" :dir :system)

(local (include-book "std/system/w" :dir :system))
(local (include-book "std/alists/top" :dir :system))
(local (include-book "std/basic/member-symbol-name" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/typed-lists/atom-listp" :dir :system))
(local (include-book "std/typed-lists/pseudo-term-listp" :dir :system))

(local (include-book "projects/apply/loop" :dir :system))
(local (in-theory (disable acl2::loop-book-theory)))

(local (include-book "kestrel/built-ins/disable" :dir :system))
(local (acl2::disable-most-builtin-logic-defuns))
(local (acl2::disable-builtin-rewrite-rules-for-defaults))
(set-induction-depth-limit 0)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ atc-event-and-code-generation
  :parents (atc-implementation)
  :short "Event generation and code generation performed by @(tsee atc)."
  :long
  (xdoc::topstring
   (xdoc::p
    "We generate C abstract syntax,
     which we pretty-print to files
     and also assign to a named constant.
     To print the files, we map the generated translation units
     with @(tsee c$::ildm-trans-unit),
     we build a translation ensemble from the resulting translation units,
     and we use the "
    (xdoc::seetopic "c$::printer" "pretty-printer for the syntax for tools")
    ".")
   (xdoc::p
    "Given the restrictions on the target functions,
     the translation is relatively straightforward, by design.")
   (xdoc::p
    "Some events are generated in two slightly different variants:
     one that is local to the generated @(tsee encapsulate),
     and one that is exported from the  @(tsee encapsulate).
     Proof hints are in the former but not in the latter,
     thus keeping the ACL2 history ``clean'';
     some proof hints may refer to events
     that are generated only locally to the @(tsee encapsulate).")
   (xdoc::p
    "Some code and event generation functions
     group some of their inputs and some of their outputs
     into @(tsee fty::defprod) values,
     to make the code more readable and more easily extensible,
     at a performance cost that should be unimportant.
     These product fixtypes have names @('...-gin') and @('...-gout'),
     where @('...') is related to the corresponding function name,
     and where the @('g') in @('gin') and @('gout')
     conveys the reference to code and event generation functions.
     Most components follow the naming conventions
     described in @(see atc-implementation).
     Other components common to all these types are:")
   (xdoc::ul
    (xdoc::li
     "@('proofs') is a flag that is threaded through
      and that is used to determine and to indicate
      whether modular proofs are generated or not.
      We are incrementally developing a new approch to proof generation
      that generates compositional and more efficient theorems
      as each ACL2 construct is translated to the corresponding C construct.
      Not all constructs are currently covered:
      as soon as a non-covered construct is encountered,
      we stop generating modular theorems and we set the flag;
      prior to attempting to generate a modular theorem,
      the flag is checked, and modular theorem generation is skipped,
      even if the current construct is covered,
      but the reason is that previous constructs were not covered,
      and thus we cannot reliably generate a modular proof for a construct
      when we don't have modular proofs for the sub-constructs.
      Eventually we will eliminate this flag,
      once modular proof generation covers all the constructs.")
    (xdoc::p
     "@('events') is a list of theorem events generated
      for a construct and its sub-constructs."))
   (xdoc::p
    "Other components are described where the types are defined."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-appconds ((targets symbol-listp) (wrld plist-worldp))
  :returns (mv (appconds evmac-appcond-listp)
               (fn-appconds symbol-symbol-alistp :hyp (symbol-listp targets)))
  :short "Generate the applicability conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "Also return an alist from the recursive target functions
     to the corresponding applicability condition names.")
   (xdoc::p
    "We skip over
     @(tsee defstruct) names,
     @(tsee defobject) names,
     and non-recursive function names."))
  (b* (((when (endp targets)) (mv nil nil))
       (target (car targets))
       ((when (not (function-symbolp target wrld)))
        (atc-gen-appconds (cdr targets) wrld))
       ((when (not (irecursivep+ target wrld)))
        (atc-gen-appconds (cdr targets) wrld))
       (meas (get-measure+ target wrld))
       (name (packn-pos (list 'natp-of-measure-of- target) :keyword))
       (formula `(natp ,meas))
       (appcond (make-evmac-appcond :name name :formula formula))
       ((mv appconds fn-appconds) (atc-gen-appconds (cdr targets) wrld)))
    (mv (cons appcond appconds)
        (acons target name fn-appconds)))
  :prepwork ((local (in-theory (enable packn-pos keywordp pseudo-termp acons))))
  :verify-guards nil ; done below
  ///
  (verify-guards atc-gen-appconds
    :hints
    (("Goal"
      :in-theory (enable acl2::alistp-when-symbol-symbol-alistp-rewrite)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-obj-declon ((name stringp)
                            (info defobject-infop)
                            (prec-objs atc-string-objinfo-alistp)
                            (header booleanp))
  :returns (mv (declon-h obj-declon-optionp)
               (declon-c obj-declonp)
               (updated-prec-objs atc-string-objinfo-alistp))
  :short "Generate a C external object declaration."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the @(':header') input is @('t'), we generate two declarations:
     one for the header file, with @('extern') and without initializer
     (whether the @(tsee defobject) has an initializer or not);
     and one for the @('.c') source file, without @('extern'),
     and with or without the intiializer
     depending of whether the @(tsee defobject) has it or not.
     If instead the @(':header') input is @('nil'),
     we generate one declaration, for the @('.c') source file,
     without @('extern'),
     and with or without the intiializer
     depending of whether the @(tsee defobject) has it or not.
     In other words,
     we always generate a declaration for the @('.c') source file,
     the same regardless of @(':header'),
     and we optionally generate an @('extern') one for the header file,
     always without initializer.
     The @('extern') serves so that the declaration
     does not count like a tentative definition,
     and the only definition (tentative if it has no initializer)
     is in the @('.c') source file."))
  (b* ((id (defobject-info->name-ident info))
       (type (defobject-info->type info))
       (initer? (defobject-info->init info))
       ((mv tyspec declor) (ident+type-to-tyspec+declor id type))
       (declon-h (and header
                      (make-obj-declon :scspec (scspecseq-extern)
                                       :tyspec tyspec
                                       :declor declor
                                       :init? nil)))
       (declon-c (make-obj-declon :scspec (scspecseq-none)
                                  :tyspec tyspec
                                  :declor declor
                                  :init? initer?))
       (info (atc-obj-info info))
       (prec-objs (acons (str-fix name)
                         info
                         (atc-string-objinfo-alist-fix prec-objs))))
    (mv declon-h declon-c prec-objs))
  :prepwork ((local (in-theory (enable acons))))
  ///

  (defret atc-gen-obj-declon-h-iff-header
    (iff declon-h header)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-ext-declon-lists ((targets symbol-listp)
                                  (prec-fns atc-symbol-fninfo-alistp)
                                  (prec-tags atc-string-taginfo-alistp)
                                  (prec-objs atc-string-objinfo-alistp)
                                  (proofs booleanp)
                                  (prog-const symbolp)
                                  (init-fun-env-thm symbolp)
                                  (fn-thms symbol-symbol-alistp)
                                  (fn-appconds symbol-symbol-alistp)
                                  (appcond-thms keyword-symbol-alistp)
                                  (header booleanp)
                                  (print evmac-input-print-p)
                                  (names-to-avoid symbol-listp)
                                  state)
  :returns (mv erp
               (exts-h ext-declon-listp)
               (exts-c ext-declon-listp)
               (events pseudo-event-form-listp)
               (updated-names-to-avoid symbol-listp
                                       :hyp (symbol-listp names-to-avoid)))
  :short "Generate two lists of C external declarations from the targets,
          including generating C loops from recursive ACL2 functions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first list, @('exts-h'), is for the generated header file;
     the second list, @('exts-c'), is for the generated @('.c') source file.
     The flag @('header') controls whether the header file is generated or not:
     if the flag is @('nil'), @('exts-h') is empty,
     i.e. we only generate external declarations for the @('.c') source file.")
   (xdoc::p
    "If the header file is generated,
     all the structs and external objects go there,
     while only declarations for the functions go there;
     furthermore, the external objects have no initializers there.
     The function definitions go into the @('.c') source file,
     together with the external objects that have initializers.
     If the header file is not generated,
     everything goes into the @('.c') source file."))
  (b* (((reterr) nil nil nil nil)
       (wrld (w state))
       ((when (endp targets)) (retok nil nil nil names-to-avoid))
       (target (car targets))
       ((erp exts-h
             exts-c
             prec-fns
             prec-tags
             prec-objs
             events
             names-to-avoid)
        (b* (((reterr) nil nil nil nil nil nil nil)
             ((when (function-symbolp target wrld))
              (b* ((fn target)
                   ((when (eq fn 'quote))
                    (reterr
                     (raise "Internal error: QUOTE target function.")))
                   ((unless (logicp fn wrld))
                    (reterr
                     (raise "Internal error: ~x0 not in logic mode." fn)))
                   ((erp exts-h
                         exts-c
                         prec-fns
                         events
                         names-to-avoid)
                    (if (irecursivep+ fn wrld)
                        (b* (((reterr) nil nil nil nil nil)
                             ((erp events
                                   prec-fns
                                   names-to-avoid)
                              (atc-gen-loop fn prec-fns prec-tags prec-objs
                                            proofs prog-const
                                            fn-thms fn-appconds appcond-thms
                                            print
                                            names-to-avoid state)))
                          (retok nil
                                 nil
                                 prec-fns
                                 events
                                 names-to-avoid))
                      (b* (((reterr) nil nil nil nil nil)
                           ((erp fundef
                                 events
                                 prec-fns
                                 names-to-avoid)
                            (atc-gen-fundef fn prec-fns prec-tags prec-objs
                                            proofs
                                            prog-const
                                            init-fun-env-thm fn-thms
                                            print
                                            names-to-avoid state))
                           (ext (ext-declon-fundef fundef)))
                        (if header
                            (retok (list (ext-declon-fun-declon
                                          (fundef-to-fun-declon fundef)))
                                   (list ext)
                                   prec-fns
                                   events
                                   names-to-avoid)
                          (retok nil
                                 (list ext)
                                 prec-fns
                                 events
                                 names-to-avoid))))))
                (retok exts-h
                       exts-c
                       prec-fns
                       prec-tags
                       prec-objs
                       events
                       names-to-avoid)))
             (name (symbol-name target))
             (info (defstruct-table-lookup name wrld))
             ((when info)
              (b* (((mv tag-declon tag-thms prec-tags names-to-avoid)
                    (atc-gen-tag-declon name info prec-tags proofs
                                        names-to-avoid (w state)))
                   (ext (ext-declon-tag-declon tag-declon)))
                (if header
                    (retok (list ext)
                           nil
                           prec-fns
                           prec-tags
                           prec-objs
                           tag-thms
                           names-to-avoid)
                  (retok nil
                         (list ext)
                         prec-fns
                         prec-tags
                         prec-objs
                         tag-thms
                         names-to-avoid))))
             (info (defobject-table-lookup name (w state)))
             ((when info)
              (b* (((mv obj-declon-h obj-declon-c prec-objs)
                    (atc-gen-obj-declon name info prec-objs header)))
                (if header
                    (retok (list (ext-declon-obj-declon obj-declon-h))
                           (list (ext-declon-obj-declon obj-declon-c))
                           prec-fns
                           prec-tags
                           prec-objs
                           nil
                           names-to-avoid)
                  (retok nil
                         (list (ext-declon-obj-declon obj-declon-c))
                         prec-fns
                         prec-tags
                         prec-objs
                         nil
                         names-to-avoid)))))
          (reterr (raise "Internal error: ~
                          target ~x0 is not ~
                          a function or DEFSTRUCT or DEFOBJECT."
                         target))))
       ((erp more-exts-h
             more-exts-c
             more-events
             names-to-avoid)
        (atc-gen-ext-declon-lists (cdr targets) prec-fns prec-tags prec-objs
                                  proofs prog-const
                                  init-fun-env-thm fn-thms
                                  fn-appconds appcond-thms
                                  header
                                  print
                                  names-to-avoid state)))
    (retok (append exts-h more-exts-h)
           (append exts-c more-exts-c)
           (append events more-events)
           names-to-avoid))

  :prepwork
  ((local
    (in-theory
     ;; to speed up proofs, based on accumulated persistence:
     (disable
      acl2::consp-of-car-when-alistp
      acl2::subsetp-when-atom-right
      acl2::subsetp-car-member
      acl2::alistp-of-cdr
      default-symbol-name
      omap::alistp-when-mapp
      pseudo-event-form-listp
      acl2::alistp-when-hons-duplicity-alist-p
      acl2::pseudo-event-formp-when-member-equal-of-pseudo-event-form-listp
      acl2::subsetp-when-atom-left
      acl2::alistp-when-atom
      acl2::hons-duplicity-alist-p-when-not-consp
      member-equal
      acl2::subsetp-implies-subsetp-cdr
      acl2::pseudo-event-form-listp-of-cdr-when-pseudo-event-form-listp
      omap::mfix-implies-mapp
      mapp-when-scopep
      omap::mapp-when-not-emptyp
      default-cdr))))

  :verify-guards nil ; done below

  ///

  (verify-guards atc-gen-ext-declon-lists
    :hints
    (("Goal"
      :in-theory
      (enable acl2::true-listp-when-pseudo-event-form-listp-rewrite)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-prog-const ((prog-const symbolp)
                            (tunits trans-ensemblep)
                            (print evmac-input-print-p))
  :returns (events pseudo-event-form-listp)
  :short "Generate the named constant for the abstract syntax tree
          of the generated C code (i.e. translation ensemble)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This constant is not generated if @(':proofs') is @('nil')."))
  (b* ((defconst-event `(defconst ,prog-const ',tunits))
       (progress-start?
        (and (evmac-input-print->= print :info)
             `((cw-event "~%Generating the named constant..."))))
       (progress-end? (and (evmac-input-print->= print :info)
                           `((cw-event " done.~%"))))
       (print-result?
        (and (evmac-input-print->= print :result)
             `((cw-event "~%~x0~|" ',defconst-event)))))
    (append progress-start?
            (list defconst-event)
            progress-end?
            print-result?)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-wf-thm ((proofs booleanp)
                        (prog-const symbolp)
                        (wf-thm symbolp)
                        (print evmac-input-print-p))
  :returns (events pseudo-event-form-listp)
  :short "Generate the theorem asserting
          the static well-formedness of the generated C code
          (referenced as the named constant)."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorem asserts that
     running the static semantics (i.e. @(tsee check-trans-ensemble))
     on the C code succeeds.
     We also include an assertion that the C code is a translation ensemble
     (i.e. that it satisfies @(tsee trans-ensemblep));
     this does not directly follow from @(tsee check-trans-ensemble),
     which fixes its argument to be a translation ensemble.")
   (xdoc::p
    "Since this is a ground theorem,
     we expect that it should be easily provable
     using just the executable counterparts
     of @(tsee check-trans-ensemble) and @(tsee trans-ensemblep),
     which are executable functions."))
  (b* (((unless proofs) nil)
       ((mv local-event exported-event)
        (evmac-generate-defthm
         wf-thm
         :formula `(and (trans-ensemblep ,prog-const)
                        (equal (check-trans-ensemble ,prog-const)
                               :wellformed))
         :hints '(("Goal" :in-theory '((:e check-trans-ensemble)
                                       (:e trans-ensemblep))))
         :enable nil))
       (progress-start?
        (and (evmac-input-print->= print :info)
             `((cw-event "~%Generating the well-formedness theorem..."))))
       (progress-end? (and (evmac-input-print->= print :info)
                           `((cw-event " done.~%"))))
       (print-result?
        (and (evmac-input-print->= print :result)
             `((cw-event "~%~x0~|" ',exported-event)))))
    (append progress-start?
            (list local-event exported-event)
            progress-end?
            print-result?)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-init-fun-env-thm ((init-fun-env-thm symbolp)
                                  (proofs booleanp)
                                  (prog-const symbolp)
                                  (tunits trans-ensemblep))
  :returns (local-events pseudo-event-form-listp)
  :short "Generate the theorem asserting that
          applying @(tsee init-fun-env) to the translation unit
          gives the corresponding function environment."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rationale for generating this theorem
     is explained in @(tsee atc-gen-trans-ensemble)."))
  (b* (((unless proofs) nil)
       (tunit (preprocess tunits))
       ((when (reserrp tunit))
        (raise "Internal error: preprocessing of ~x0 fails with error ~x1."
               tunits tunit))
       (fenv (init-fun-env tunit))
       ((when (errorp fenv))
        (raise "Internal error: ~
                function environment initialization of ~x0 ~
                fails with error ~x1."
               tunit fenv))
       (formula `(equal (init-fun-env (preprocess ,prog-const))
                        ',fenv))
       (hints '(("Goal" :in-theory '((:e preprocess)
                                     (:e init-fun-env)))))
       ((mv event &)
        (evmac-generate-defthm init-fun-env-thm
                               :formula formula
                               :hints hints
                               :enable nil)))
    (list event)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-trans-ensemble ((targets symbol-listp)
                                (file-name stringp)
                                (path-wo-ext stringp)
                                (proofs booleanp)
                                (prog-const symbolp)
                                (wf-thm symbolp)
                                (fn-thms symbol-symbol-alistp)
                                (header booleanp)
                                (print evmac-input-print-p)
                                (names-to-avoid symbol-listp)
                                state)
  :returns (mv erp
               (tunits$ c$::trans-ensemblep)
               (events pseudo-event-form-listp)
               (updated-names-to-avoid symbol-listp
                                       :hyp (symbol-listp names-to-avoid)))
  :short "Generate a translation ensemble from the ATC targets,
          and accompanying events."
  :long
  (xdoc::topstring
   (xdoc::p
    "We generate the translation units
     in the abstract syntax of the language formalization.
     We put them into a translation ensemble in that abstract syntax,
     which is used in the generated events.
     We also map the translation units to the abstract syntax for tools,
     with @(tsee c$::ildm-trans-unit),
     and from the resulting translation units we directly build
     a translation ensemble in the abstract syntax for tools,
     which we return so that it can be printed to files.
     The file paths in the latter translation ensemble
     consist of the file name and the extensions,
     and are thus relative to the output directory.
     If the header is generated,
     we pass the file name to the mapping of
     the translation unit for the @('.c') file,
     so that the latter includes the header.")
   (xdoc::p
    "In order to speed up the proofs of
     the generated theorems for the function environment
     for relatively large C programs,
     we generate a theorem to ``cache''
     the result of calling @(tsee init-fun-env)
     on the generated translation unit
     (obtained by preprocessing the generated translation ensemble),
     to avoid recomputing that for every function environment theorem.
     We need to generate the name of this (local) theorem
     before generating the function environment theorems,
     so that those theorems can use the name of this theorem in the hints;
     but we can only generate the theorem
     after generating the translation unit.
     So first we generate the name,
     then we generate the translation unit,
     and then we generate the theorem;
     however, in the generated events,
     we put that theorem before the ones for the functions."))
  (b* (((reterr) (c$::irr-trans-ensemble) nil nil)
       (wrld (w state))
       ((mv appcond-events fn-appconds appcond-thms names-to-avoid)
        (if proofs
            (b* (((mv appconds fn-appconds)
                  (atc-gen-appconds targets (w state)))
                 ((mv appcond-events appcond-thms & names-to-avoid)
                  (evmac-appcond-theorem-list appconds nil names-to-avoid
                                              print 'atc state)))
              (mv appcond-events fn-appconds appcond-thms names-to-avoid))
          (mv nil nil nil nil)))
       (wf-thm-events (atc-gen-wf-thm proofs prog-const wf-thm print))
       (init-fun-env-thm (add-suffix-to-fn prog-const "-FUN-ENV"))
       ((mv init-fun-env-thm names-to-avoid)
        (fresh-logical-name-with-$s-suffix init-fun-env-thm
                                           nil
                                           names-to-avoid
                                           wrld))
       ((erp exts-h
             exts-c
             fn-thm-events
             names-to-avoid)
        (atc-gen-ext-declon-lists targets nil nil nil proofs
                                  prog-const init-fun-env-thm
                                  fn-thms fn-appconds appcond-thms
                                  header print
                                  names-to-avoid state))
       (tunit-h (and header (make-trans-unit :declons exts-h)))
       (tunit-c (make-trans-unit :declons exts-c))
       (tunits (make-trans-ensemble :path-wo-ext path-wo-ext
                                    :dot-h tunit-h
                                    :dot-c tunit-c))
       (tunit-h$ (and header (c$::ildm-trans-unit nil tunit-h)))
       (tunit-c$ (c$::ildm-trans-unit (and header file-name) tunit-c))
       (tunitmap$ (omap::update (c$::filepath (str::cat file-name ".c"))
                                tunit-c$
                                nil))
       (tunitmap$ (if header
                      (omap::update (c$::filepath (str::cat file-name ".h"))
                                    tunit-h$
                                    tunitmap$)
                    tunitmap$))
       (tunits$ (c$::make-trans-ensemble :units tunitmap$
                                         :resolved-includes nil
                                         :info nil))
       (init-fun-env-events (atc-gen-init-fun-env-thm init-fun-env-thm
                                                      proofs
                                                      prog-const
                                                      tunits))
       (const-events (and proofs
                          (atc-gen-prog-const prog-const tunits print)))
       (events (append appcond-events
                       const-events
                       wf-thm-events
                       init-fun-env-events
                       fn-thm-events)))
    (retok tunits$
           events
           names-to-avoid)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-printer-dialect ()
  :returns (dialect dialectp)
  :short "The C dialect used by the pretty-printer."
  (make-dialect :std (standard-c17)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-add-generated-comment-to-trans-unit ((tunit c$::trans-unitp))
  :returns (new-tunit c$::trans-unitp)
  :short "Add ATC's generated-file comment to a translation unit."
  :long
  (xdoc::topstring
   (xdoc::p
    "ATC generates translation units
     using the ASTs in the language formalization,
     which we convert to the ASTs for tools for printing.
     The ASTs for tools include comments,
     so we add the generated-file comment to the translation unit
     after conversion and let the pretty-printer emit it."))
  (c$::change-trans-unit
   tunit
   :items (cons (c$::trans-item-line-comment
                 (acl2::string=>nats "This file is generated by ATC."))
                (c$::trans-unit->items tunit)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define atc-add-generated-comment-to-filepath-trans-unit-map
  ((map c$::filepath-trans-unit-mapp))
  :returns (new-map c$::filepath-trans-unit-mapp
                    :hyp (c$::filepath-trans-unit-mapp map))
  :short "Add ATC's generated-file comment to every translation unit in a map."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee atc-add-generated-comment-to-trans-unit) for rationale."))
  (b* (((when (omap::emptyp (c$::filepath-trans-unit-map-fix map))) nil)
       ((mv path tunit) (omap::head map))
       (new-tunit (atc-add-generated-comment-to-trans-unit tunit))
       (new-map
        (atc-add-generated-comment-to-filepath-trans-unit-map
         (omap::tail map))))
    (omap::update path new-tunit new-map))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define atc-add-generated-comments-to-trans-ensemble
  ((tunits c$::trans-ensemblep))
  :returns (new-tunits c$::trans-ensemblep)
  :short "Add ATC's generated-file comment to a translation ensemble."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee atc-add-generated-comment-to-trans-unit) for rationale."))
  (c$::make-trans-ensemble
   :units (atc-add-generated-comment-to-filepath-trans-unit-map
           (c$::trans-ensemble->units tunits))
   :resolved-includes (c$::trans-ensemble->resolved-includes tunits)
   :info (c$::trans-ensemble->info tunits))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-fileset ((tunits c$::trans-ensemblep)
                         (options c$::prioptp))
  :guard (b* ((new-tunits
               (atc-add-generated-comments-to-trans-ensemble tunits))
              (dialect (atc-printer-dialect)))
           (and (c$::trans-ensemble-unambp new-tunits)
                (c$::trans-ensemble-aidentp new-tunits dialect)))
  :returns (fileset c$::filesetp)
  :short "Generate a file set from a translation unit ensemble."
  :long
  (xdoc::topstring
   (xdoc::p
    "The translation ensemble is in the abstract syntax for tools.
     We add ATC's generated-file comment to each translation unit,
     and print the result to a file set with the C17 dialect option;
     the pretty-printing options are determined from the ones given to ATC."))
  (b* ((new-tunits (atc-add-generated-comments-to-trans-ensemble tunits))
       (dialect (atc-printer-dialect)))
    (c$::print-fileset new-tunits options dialect))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-trans-ensemble-event ((tunits c$::trans-ensemblep)
                                      (output-dir stringp)
                                      (pretty-printing c$::prioptp)
                                      (print evmac-input-print-p))
  :returns (event pseudo-event-formp)
  :short "Event to pretty-print the generated C code to the file system."
  :long
  (xdoc::topstring
   (xdoc::p
    "This serves to generate and write the file set
     after the constant and theorem events have been submitted.
     This function generates an event form
     that is put (by @(tsee atc-gen-everything))
     after the constant and theorem events.
     When the events are submitted to and processed by ACL2,
     we get to this file generation event
     only if the previous events are successful.
     This is a sort of safety/security constraint:
     do not even generate files, unless they are correct.")
   (xdoc::p
    "If @(':print') is @(':info') or @(':all'),
     we also generate events to print progress messages,
     as done with the constant and theorem events.")
   (xdoc::p
    "In order to generate an embedded event form for output file generation,
     we generate a @(tsee make-event) whose argument
     calls @(tsee atc-gen-fileset) to generate the file set
     and @(tsee c$::write-fileset) to write it under @('output-dir').
     The argument must also return an embedded event form,
     so we use @(tsee value-triple) with @(':invisible'),
     so there is no extra screen output.
     This is a ``dummy'' event, which is not supposed to do anything:
     it is the execution of the @(tsee make-event) argument that matters,
     because it writes the translation ensemble to the file system.
     In essence, we use @(tsee make-event) to turn a computation
     (the one that writes the output files)
     into an event.
     Since @(tsee c$::write-fileset) returns an error flag and state,
     we turn any error into an error triple;
     on success, we return the invisible value triple."))
  (b* ((progress-start?
        (and (evmac-input-print->= print :info)
             `((cw-event "~%Generating the file(s)..."))))
       (progress-end? (and (evmac-input-print->= print :info)
                           `((cw-event " done.~%"))))
       (file-gen-event
        `(make-event
          (b* ((fileset (atc-gen-fileset ',tunits ',pretty-printing))
               ((mv erp state)
                (c$::write-fileset fileset ,output-dir state))
               ((when erp) (mv erp nil state)))
            (acl2::value '(value-triple :invisible))))))
    `(progn ,@progress-start?
            ,file-gen-event
            ,@progress-end?)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-thm-assert-events ((wf-thm symbolp)
                                   (fn-thms symbol-symbol-alistp)
                                   (proofs booleanp))
  :returns (events pseudo-event-form-listp
                   :hints (("Goal" :in-theory (enable collect$))))
  :short "Generate assertion events to double-check that
          all the correctness theorems were generated."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is to ensure that we do not accidentally
     miss the generation of some theorems.")
   (xdoc::p
    "We generate these assetions only if the @(':proofs') input is @('t')."))
  (b* (((when (not proofs)) nil)
       (wf-thm-assert `(assert-event (acl2::theorem-symbolp ',wf-thm (w state))))
       (fn-thms-assert
        (loop$ for fn-thm of-type cons
               in fn-thms
               collect `(assert-event
                         (acl2::theorem-symbolp ',(cdr fn-thm) (w state))))))
    (cons wf-thm-assert
          fn-thms-assert))
  :prepwork ((local (in-theory (enable acl2::loop-book-theory)))
             (set-induction-depth-limit 1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atc-gen-everything ((targets symbol-listp)
                            (output-dir stringp)
                            (file-name stringp)
                            (path-wo-ext stringp)
                            (header booleanp)
                            (pretty-printing c$::prioptp)
                            (proofs booleanp)
                            (prog-const symbolp)
                            (wf-thm symbolp)
                            (fn-thms symbol-symbol-alistp)
                            (print evmac-input-print-p)
                            (call pseudo-event-formp)
                            state)
  :returns (mv erp
               (event pseudo-event-formp))
  :short "Generate the file and the events."
  :long
  (xdoc::topstring
   (xdoc::p
    "We locally install the ``trivial ancestor check'' from the library.
     We found at least a case in which ACL2's default heuristic ancestor check
     prevented a valid functional correctness theorem from being proved.
     Since by construction the symbolic execution should always terminate,
     it does not seem like ACL2's heuristic ancestor check
     would ever be helpful (if this turns out to be wrong, we will re-evaluate).
     Thus, we locally install the simpler ancestor check.")
   (xdoc::p
    "We also (locally, implicitly) allow variables to be ignored.
     Ignored variables may arise in the correctness theorems for loop bodies:
     @(tsee atc-loop-body-term-subst) replaces recursive calls,
     which include all the formals of the loop function,
     with just the affected variables, which may be a subset of the formals;
     if the call is the body of a @(tsee let),
     the formals that are not affected then become ignored."))
  (b* (((reterr) '(_))
       (names-to-avoid (list* prog-const wf-thm (strip-cdrs fn-thms)))
       ((erp tunits events &)
        (atc-gen-trans-ensemble targets file-name path-wo-ext proofs
                                prog-const wf-thm fn-thms
                                header print names-to-avoid state))
       (tunits-gen-event (atc-gen-trans-ensemble-event tunits
                                                       output-dir
                                                       pretty-printing
                                                       print))
       (assert-events (atc-gen-thm-assert-events wf-thm fn-thms proofs))
       (encapsulate
         `(encapsulate ()
                       (evmac-prepare-proofs)
                       (local (acl2::use-trivial-ancestors-check))
                       (set-ignore-ok t)
                       ,@events
                       ,@assert-events
                       ,tunits-gen-event))
       (encapsulate+ (restore-output? (eq print :all) encapsulate))
       (info (make-atc-call-info :encapsulate encapsulate))
       (table-event (atc-table-record-event call info)))
    (retok `(progn ,encapsulate+
                   ,table-event
                   (value-triple :invisible))))
  :guard-hints
  (("Goal"
    :in-theory
    (enable acl2::true-listp-when-pseudo-event-form-listp-rewrite))))
