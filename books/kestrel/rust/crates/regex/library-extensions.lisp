; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "projects/abnf/parsing-tools/primitives-defresult" :dir :system)
(include-book "kestrel/utilities/strings/chars-codes" :dir :system)
(include-book "std/lists/prefixp" :dir :system)

(include-book "std/basic/controlled-configuration" :dir :system)
(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Everything in this book is about the ABNF library alone.
; No theorem here names the crate regex, its grammar or its parser,
; and the book includes no other book of this directory,
; so that its theorems can be moved to the ABNF library.

(defxdoc+ regex-library-extensions
  :parents (regex-crate)
  :short "Library extensions for the books of the crate @('regex')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These theorems are used in the books of the crate,
     in the proofs about its parser
     (see @(see regex-parser-input-decomposition),
     @(see regex-parser-grammar-soundness),
     @(see regex-parser-postconditions)
     and @(see regex-parser-side-conditions)),
     but they are more general:
     they are about the ABNF library alone,
     and should be moved there eventually.
     They say nothing of the crate, of its grammar or of its parser,
     and their book includes no other book of the crate.")
   (xdoc::p
    "The lexer of Rust has theorems of two of these kinds,
     in the package @('RUST$')
     (see @(see rust$::parsing-primitive-theorems)
     and @(see rust$::tree-construction-theorems)).
     The theorems that are in both have the same names here,
     and the same statements but for two, which are more general here,
     so that one copy in the ABNF library can serve both.
     Each section says where the two books differ."))
  :order-subtopics (abnf-parsing-primitive-theorems
                    abnf-parsing-primitive-success-theorems
                    abnf-tree-construction-theorems)
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable abnf::not-reserrp-when-treep
                          acl2::nat-listp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection abnf-parsing-primitive-theorems
  :short "Additional theorems about the ABNF parsing primitives."
  :long
  (xdoc::topstring
   (xdoc::p
    "The "
    (xdoc::seetopic "abnf::parsing-primitives-defresult"
                    "parsing primitives")
    " come with linear rules about the length of the remaining input.
     A proof that a parser returns a parse tree of its input
     needs three more theorems of each primitive:
     its input decomposition,
     which is that the string of the tree that it returns,
     followed by the remaining input, is the input;
     that the tree matches the element that the primitive parses;
     and that the tree is terminated.
     They are here for
     @(tsee abnf::parse-direct), @(tsee abnf::parse-range),
     @(tsee abnf::parse-ichars) and @(tsee abnf::parse-schars),
     with the input decomposition of @(tsee abnf::parse-next).")
   (xdoc::p
    "The @('-elem') variants of the tree matching theorems
     have the element as a variable,
     with hypotheses on its kind and on its parts,
     instead of a call of an element constructor in the conclusion.
     They apply where the element is a quoted constant,
     as it is when it comes from a grammar,
     and where it is a term that is not a call of a constructor,
     as in a function that parses the element that it is given.")
   (xdoc::p
    "The lexer of Rust has the theorems of input decomposition,
     and the theorems of tree matching and of terminatedness
     of the last three primitives,
     with the same statements
     (see @(see rust$::parsing-primitive-theorems)).
     It has no theorem of tree matching or of terminatedness
     of @(tsee abnf::parse-direct).
     Its two @('-elem') variants have the hypothesis
     that the element is equal to a call of the constructors,
     with no prefix for a case-insensitive string:
     each follows from the variant here of the same name."))

  ;; input decomposition:

  (defruled input-decomposition-of-parse-next
    (b* (((mv nat? rest-input) (abnf::parse-next input)))
      (implies (not (fty::reserrp nat?))
               (equal (cons nat? rest-input)
                      (nat-list-fix input))))
    :enable abnf::parse-next)

  (defruled input-decomposition-of-parse-direct
    (b* (((mv tree rest-input) (abnf::parse-direct nats input)))
      (implies (not (fty::reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-direct
             abnf::tree->string
             input-decomposition-of-parse-direct-aux)
    :prep-lemmas
    ((defruled input-decomposition-of-parse-direct-aux
       (b* (((mv nats1 rest-input) (abnf::parse-direct-aux nats input)))
         (implies (not (fty::reserrp nats1))
                  (equal (append nats1 rest-input)
                         (nat-list-fix input))))
       :induct t
       :enable (abnf::parse-direct-aux
                abnf::parse-next))))

  (defruled input-decomposition-of-parse-range
    (b* (((mv tree rest-input) (abnf::parse-range min max input)))
      (implies (not (fty::reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-range
             abnf::parse-next
             abnf::tree->string))

  (defruled input-decomposition-of-parse-ichars
    (b* (((mv tree rest-input) (abnf::parse-ichars chars input)))
      (implies (not (fty::reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-ichars
             abnf::tree->string
             input-decomposition-of-parse-ichars-aux)
    :prep-lemmas
    ((defruled input-decomposition-of-parse-ichars-aux
       (b* (((mv nats rest-input) (abnf::parse-ichars-aux chars input)))
         (implies (not (fty::reserrp nats))
                  (equal (append nats rest-input)
                         (nat-list-fix input))))
       :induct t
       :enable (abnf::parse-ichars-aux
                abnf::parse-next))))

  (defruled input-decomposition-of-parse-schars
    (b* (((mv tree rest-input) (abnf::parse-schars chars input)))
      (implies (not (fty::reserrp tree))
               (equal (append (abnf::tree->string tree) rest-input)
                      (nat-list-fix input))))
    :enable (abnf::parse-schars
             abnf::tree->string
             input-decomposition-of-parse-schars-aux)
    :prep-lemmas
    ((defruled input-decomposition-of-parse-schars-aux
       (b* (((mv nats rest-input) (abnf::parse-schars-aux chars input)))
         (implies (not (fty::reserrp nats))
                  (equal (append nats rest-input)
                         (nat-list-fix input))))
       :induct t
       :enable (abnf::parse-schars-aux
                abnf::parse-next))))

  ;; tree matching; the first three theorems are
  ;; of the functions that the primitives call:

  (defruled tree-match-of-parse-direct-aux
    (b* (((mv nats1 &) (abnf::parse-direct-aux nats input)))
      (implies (not (fty::reserrp nats1))
               (equal nats1 (nat-list-fix nats))))
    :induct t
    :enable (abnf::parse-direct-aux
             abnf::parse-next))

  (defruled tree-match-of-parse-ichars-aux
    (b* (((mv nats &) (abnf::parse-ichars-aux chars input)))
      (implies (not (fty::reserrp nats))
               (abnf::nats-match-insensitive-chars-p nats chars)))
    :induct t
    :enable (abnf::parse-ichars-aux
             abnf::nats-match-insensitive-chars-p))

  (defruled tree-match-of-parse-schars-aux
    (b* (((mv nats &) (abnf::parse-schars-aux chars input)))
      (implies (not (fty::reserrp nats))
               (abnf::nats-match-sensitive-chars-p nats chars)))
    :induct t
    :enable (abnf::parse-schars-aux
             abnf::nats-match-sensitive-chars-p))

  (defruled tree-match-of-parse-direct
    (b* (((mv tree &) (abnf::parse-direct nats input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-match-element-p
                tree
                (abnf::element-num-val (abnf::num-val-direct base nats))
                rules)))
    :enable (abnf::parse-direct
             abnf::tree-match-element-p
             abnf::tree-match-num-val-p
             tree-match-of-parse-direct-aux))

  (defruled tree-match-of-parse-range
    (b* (((mv tree &) (abnf::parse-range min max input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-match-element-p
                tree
                (abnf::element-num-val (abnf::num-val-range base min max))
                rules)))
    :enable (abnf::parse-range
             abnf::parse-next
             abnf::tree-match-element-p
             abnf::tree-match-num-val-p))

  (defruled tree-match-of-parse-ichars
    (b* (((mv tree &) (abnf::parse-ichars chars input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-match-element-p
                tree
                (abnf::element-char-val
                 (abnf::char-val-insensitive iprefix chars))
                rules)))
    :enable (abnf::parse-ichars
             abnf::tree-match-element-p
             abnf::tree-match-char-val-p
             tree-match-of-parse-ichars-aux))

  (defruled tree-match-of-parse-schars
    (b* (((mv tree &) (abnf::parse-schars chars input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-match-element-p
                tree
                (abnf::element-char-val (abnf::char-val-sensitive chars))
                rules)))
    :enable (abnf::parse-schars
             abnf::tree-match-element-p
             abnf::tree-match-char-val-p
             tree-match-of-parse-schars-aux))

  ;; The -elem variants have the element as a variable,
  ;; with hypotheses on its kind and on its parts
  ;; that are relieved by evaluation or by rewriting.

  (defruled tree-match-of-parse-direct-elem
    (b* (((mv tree &) (abnf::parse-direct nats input)))
      (implies (and (not (fty::reserrp tree))
                    (equal (abnf::element-kind elem) :num-val)
                    (equal (abnf::num-val-kind
                            (abnf::element-num-val->get elem))
                           :direct)
                    (equal (abnf::num-val-direct->get
                            (abnf::element-num-val->get elem))
                           (nat-list-fix nats)))
               (abnf::tree-match-element-p tree elem rules)))
    :enable (abnf::parse-direct
             abnf::tree-match-element-p
             abnf::tree-match-num-val-p
             tree-match-of-parse-direct-aux))

  (defruled tree-match-of-parse-range-elem
    (b* (((mv tree &) (abnf::parse-range min max input)))
      (implies (and (not (fty::reserrp tree))
                    (equal (abnf::element-kind elem) :num-val)
                    (not (equal (abnf::num-val-kind
                                 (abnf::element-num-val->get elem))
                                :direct))
                    (equal (abnf::num-val-range->min
                            (abnf::element-num-val->get elem))
                           (nfix min))
                    (equal (abnf::num-val-range->max
                            (abnf::element-num-val->get elem))
                           (nfix max)))
               (abnf::tree-match-element-p tree elem rules)))
    :enable (abnf::parse-range
             abnf::parse-next
             abnf::tree-match-element-p
             abnf::tree-match-num-val-p))

  (defruled tree-match-of-parse-ichars-elem
    (b* (((mv tree &) (abnf::parse-ichars chars input)))
      (implies (and (not (fty::reserrp tree))
                    (equal (abnf::element-kind elem) :char-val)
                    (equal (abnf::char-val-kind
                            (abnf::element-char-val->get elem))
                           :insensitive)
                    (equal (abnf::char-val-insensitive->get
                            (abnf::element-char-val->get elem))
                           (acl2::str-fix chars)))
               (abnf::tree-match-element-p tree elem rules)))
    :enable (abnf::parse-ichars
             abnf::tree-match-element-p
             abnf::tree-match-char-val-p
             tree-match-of-parse-ichars-aux))

  (defruled tree-match-of-parse-schars-elem
    (b* (((mv tree &) (abnf::parse-schars chars input)))
      (implies (and (not (fty::reserrp tree))
                    (equal (abnf::element-kind elem) :char-val)
                    (not (equal (abnf::char-val-kind
                                 (abnf::element-char-val->get elem))
                                :insensitive))
                    (equal (abnf::char-val-sensitive->get
                            (abnf::element-char-val->get elem))
                           (acl2::str-fix chars)))
               (abnf::tree-match-element-p tree elem rules)))
    :enable (abnf::parse-schars
             abnf::tree-match-element-p
             abnf::tree-match-char-val-p
             tree-match-of-parse-schars-aux))

  ;; The -elem variants of the lexer of Rust, for the last two primitives,
  ;; have the hypothesis that the element is equal to a call
  ;; of the constructors.  They follow from the variants above,
  ;; which is all that these two local theorems are for.

  (local
   (defruled tree-match-of-parse-ichars-elem-when-equal
     (b* (((mv tree &) (abnf::parse-ichars chars input)))
       (implies (and (equal elem
                            (abnf::element-char-val
                             (abnf::char-val-insensitive nil chars)))
                     (not (fty::reserrp tree)))
                (abnf::tree-match-element-p tree elem rules)))
     :enable tree-match-of-parse-ichars-elem))

  (local
   (defruled tree-match-of-parse-schars-elem-when-equal
     (b* (((mv tree &) (abnf::parse-schars chars input)))
       (implies (and (equal elem
                            (abnf::element-char-val
                             (abnf::char-val-sensitive chars)))
                     (not (fty::reserrp tree)))
                (abnf::tree-match-element-p tree elem rules)))
     :enable tree-match-of-parse-schars-elem))

  ;; terminatedness:

  (defruled tree-terminatedp-of-parse-direct
    (b* (((mv tree &) (abnf::parse-direct nats input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-terminatedp tree)))
    :enable (abnf::parse-direct
             abnf::tree-terminatedp))

  (defruled tree-terminatedp-of-parse-range
    (b* (((mv tree &) (abnf::parse-range min max input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-terminatedp tree)))
    :enable (abnf::parse-range
             abnf::tree-terminatedp))

  (defruled tree-terminatedp-of-parse-ichars
    (b* (((mv tree &) (abnf::parse-ichars chars input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-terminatedp tree)))
    :enable (abnf::parse-ichars
             abnf::tree-terminatedp))

  (defruled tree-terminatedp-of-parse-schars
    (b* (((mv tree &) (abnf::parse-schars chars input)))
      (implies (not (fty::reserrp tree))
               (abnf::tree-terminatedp tree)))
    :enable (abnf::parse-schars
             abnf::tree-terminatedp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection abnf-parsing-primitive-success-theorems
  :short "Theorems about when the ABNF parsing primitives succeed."
  :long
  (xdoc::topstring
   (xdoc::p
    "A proof that the tree of a parser meets conditions
     on what comes after its parts,
     or that a parser returns a given tree,
     needs to know when the "
    (xdoc::seetopic "abnf::parsing-primitives-defresult"
                    "parsing primitives")
    " return a tree and when they return an error.
     There are four groups of theorems here.")
   (xdoc::ul
    (xdoc::li
     "The tree that a primitive returns is a leaf.")
    (xdoc::li
     "A primitive returns a tree if the input starts
      with numbers that match what it parses:
      for @(tsee abnf::parse-direct), the numbers themselves;
      for @(tsee abnf::parse-range), one number in the range;
      for @(tsee abnf::parse-ichars) and @(tsee abnf::parse-schars),
      numbers that match the characters as the "
     (xdoc::seetopic "abnf::semantics" "semantics of ABNF")
     " says.
      That the input starts with the numbers is expressed
      with @(tsee acl2::prefixp).
      The theorem of @(tsee abnf::parse-range) is an equality,
      which also says when the primitive returns an error.")
    (xdoc::li
     "For a string of one character and for a list of one number,
      there are equalities that say when the primitive returns an error,
      what the rest of the input is, and what the string of the tree is.
      They are stated for any such string and list,
      and they rewrite a call on a constant
      to a condition on the first number of the input.")
    (xdoc::li
     "A list of numbers matches characters case-sensitively
      exactly when it is the list of the codes of the characters.
      As a rewrite rule, this turns a match with a constant string
      into an equality with a constant list."))
   (xdoc::p
    "The lexer of Rust has none of these theorems."))

  (local (in-theory (enable acl2::not-reserrp-when-natp
                            acl2::not-reserrp-when-nat-listp
                            acl2::natp-when-result-not-error)))

  ;; the tree is a leaf:

  (defruled tree-kind-of-parse-direct
    (b* (((mv tree &) (abnf::parse-direct nats input)))
      (implies (not (fty::reserrp tree))
               (equal (abnf::tree-kind tree) :leafterm)))
    :enable abnf::parse-direct)

  (defruled tree-kind-of-parse-range
    (b* (((mv tree &) (abnf::parse-range min max input)))
      (implies (not (fty::reserrp tree))
               (equal (abnf::tree-kind tree) :leafterm)))
    :enable abnf::parse-range)

  (defruled tree-kind-of-parse-ichars
    (b* (((mv tree &) (abnf::parse-ichars chars input)))
      (implies (not (fty::reserrp tree))
               (equal (abnf::tree-kind tree) :leafterm)))
    :enable abnf::parse-ichars)

  (defruled tree-kind-of-parse-schars
    (b* (((mv tree &) (abnf::parse-schars chars input)))
      (implies (not (fty::reserrp tree))
               (equal (abnf::tree-kind tree) :leafterm)))
    :enable abnf::parse-schars)

  ;; the primitive returns a tree if the input starts with a match:

  (defruled not-reserrp-of-parse-direct-when-prefixp
    (implies (acl2::prefixp (nat-list-fix nats) (nat-list-fix input))
             (not (fty::reserrp (mv-nth 0 (abnf::parse-direct nats input)))))
    :enable (abnf::parse-direct
             not-reserrp-of-parse-direct-aux-when-prefixp)
    :prep-lemmas
    ((defruled not-reserrp-of-parse-direct-aux-when-prefixp
       (implies (acl2::prefixp (nat-list-fix nats) (nat-list-fix input))
                (not (fty::reserrp
                      (mv-nth 0 (abnf::parse-direct-aux nats input)))))
       :induct t
       :enable (abnf::parse-direct-aux
                abnf::parse-next
                acl2::prefixp
                nat-list-fix))))

  (defruled reserrp-of-parse-range
    (equal (fty::reserrp (mv-nth 0 (abnf::parse-range min max input)))
           (not (and (consp input)
                     (<= (nfix min) (nfix (car input)))
                     (<= (nfix (car input)) (nfix max)))))
    :enable (abnf::parse-range
             abnf::parse-next))

  (local
   (defun chars-nats-input-induction (chars nats input)
     (if (endp chars)
         (list nats input)
       (chars-nats-input-induction (cdr chars) (cdr nats) (cdr input)))))

  (defruled not-reserrp-of-parse-ichars-when-match
    (implies (and (abnf::nats-match-insensitive-chars-p nats
                                                        (str::explode chars))
                  (acl2::prefixp (nat-list-fix nats) (nat-list-fix input)))
             (not (fty::reserrp (mv-nth 0 (abnf::parse-ichars chars input)))))
    :enable (abnf::parse-ichars
             not-reserrp-of-parse-ichars-aux-when-match)
    :prep-lemmas
    ((defruled not-reserrp-of-parse-ichars-aux-when-match
       (implies (and (abnf::nats-match-insensitive-chars-p nats chars)
                     (acl2::prefixp (nat-list-fix nats) (nat-list-fix input)))
                (not (fty::reserrp
                      (mv-nth 0 (abnf::parse-ichars-aux chars input)))))
       :induct (chars-nats-input-induction chars nats input)
       :enable (abnf::parse-ichars-aux
                abnf::parse-next
                abnf::nats-match-insensitive-chars-p
                abnf::nat-match-insensitive-char-p
                acl2::prefixp
                nat-list-fix))))

  (defruled not-reserrp-of-parse-schars-when-match
    (implies (and (abnf::nats-match-sensitive-chars-p nats
                                                      (str::explode chars))
                  (acl2::prefixp (nat-list-fix nats) (nat-list-fix input)))
             (not (fty::reserrp (mv-nth 0 (abnf::parse-schars chars input)))))
    :enable (abnf::parse-schars
             not-reserrp-of-parse-schars-aux-when-match)
    :prep-lemmas
    ((defruled not-reserrp-of-parse-schars-aux-when-match
       (implies (and (abnf::nats-match-sensitive-chars-p nats chars)
                     (acl2::prefixp (nat-list-fix nats) (nat-list-fix input)))
                (not (fty::reserrp
                      (mv-nth 0 (abnf::parse-schars-aux chars input)))))
       :induct (chars-nats-input-induction chars nats input)
       :enable (abnf::parse-schars-aux
                abnf::parse-next
                abnf::nats-match-sensitive-chars-p
                abnf::nat-match-sensitive-char-p
                acl2::prefixp
                nat-list-fix))))

  ;; a string of one character and a list of one number:

  (defruled reserrp-of-parse-ichars-when-one-character
    (implies (and (consp (str::explode chars))
                  (not (consp (cdr (str::explode chars)))))
             (equal (fty::reserrp (mv-nth 0 (abnf::parse-ichars chars input)))
                    (not (and (consp input)
                              (abnf::nat-match-insensitive-char-p
                               (car input)
                               (car (str::explode chars)))))))
    :enable (abnf::parse-ichars
             abnf::parse-next)
    :expand ((abnf::parse-ichars-aux (str::explode chars) input)
             (:free (input) (abnf::parse-ichars-aux nil input))))

  (defruled rest-of-parse-ichars-when-one-character
    (implies (and (consp (str::explode chars))
                  (not (consp (cdr (str::explode chars))))
                  (not (fty::reserrp
                        (mv-nth 0 (abnf::parse-ichars chars input)))))
             (equal (mv-nth 1 (abnf::parse-ichars chars input))
                    (nat-list-fix (cdr input))))
    :enable (abnf::parse-ichars
             abnf::parse-next)
    :expand ((abnf::parse-ichars-aux (str::explode chars) input)
             (:free (input) (abnf::parse-ichars-aux nil input))))

  (defruled tree->string-of-parse-ichars-when-one-character
    (implies (and (consp (str::explode chars))
                  (not (consp (cdr (str::explode chars))))
                  (not (fty::reserrp
                        (mv-nth 0 (abnf::parse-ichars chars input)))))
             (equal (abnf::tree->string
                     (mv-nth 0 (abnf::parse-ichars chars input)))
                    (list (nfix (car input)))))
    :enable (abnf::parse-ichars
             abnf::parse-next
             abnf::tree->string)
    :expand ((abnf::parse-ichars-aux (str::explode chars) input)
             (:free (input) (abnf::parse-ichars-aux nil input))))

  (defruled reserrp-of-parse-direct-when-one-number
    (implies (and (consp nats)
                  (not (consp (cdr nats))))
             (equal (fty::reserrp (mv-nth 0 (abnf::parse-direct nats input)))
                    (not (and (consp input)
                              (equal (nfix (car input))
                                     (nfix (car nats)))))))
    :enable (abnf::parse-direct
             abnf::parse-next)
    :expand ((abnf::parse-direct-aux nats input)
             (:free (input) (abnf::parse-direct-aux (cdr nats) input))))

  (defruled rest-of-parse-direct-when-one-number
    (implies (and (consp nats)
                  (not (consp (cdr nats)))
                  (not (fty::reserrp
                        (mv-nth 0 (abnf::parse-direct nats input)))))
             (equal (mv-nth 1 (abnf::parse-direct nats input))
                    (nat-list-fix (cdr input))))
    :enable (abnf::parse-direct
             abnf::parse-next)
    :expand ((abnf::parse-direct-aux nats input)
             (:free (input) (abnf::parse-direct-aux (cdr nats) input))))

  (defruled tree->string-of-parse-direct-when-one-number
    (implies (and (consp nats)
                  (not (consp (cdr nats)))
                  (not (fty::reserrp
                        (mv-nth 0 (abnf::parse-direct nats input)))))
             (equal (abnf::tree->string
                     (mv-nth 0 (abnf::parse-direct nats input)))
                    (list (nfix (car input)))))
    :enable (abnf::parse-direct
             abnf::parse-next
             abnf::tree->string)
    :expand ((abnf::parse-direct-aux nats input)
             (:free (input) (abnf::parse-direct-aux (cdr nats) input))))

  ;; a case-sensitive match is an equality:

  (defruled nats-match-sensitive-chars-p-to-equal
    (equal (abnf::nats-match-sensitive-chars-p nats chars)
           (equal (nat-list-fix nats)
                  (acl2::chars=>nats chars)))
    :induct (abnf::nats-match-sensitive-chars-p nats chars)
    :enable (abnf::nats-match-sensitive-chars-p
             abnf::nat-match-sensitive-char-p
             acl2::chars=>nats
             nat-list-fix)
    :expand (acl2::chars=>nats chars)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection abnf-tree-construction-theorems
  :short "Theorems for building trees that match the elements
          of an ABNF grammar."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems that @(tsee abnf::deftreeops) generates
     go from a tree that matches a rule
     to properties of the trees inside it.
     A proof that a parser returns a tree of its grammar
     needs the other direction:
     a tree with the name of a rule matches the rule
     if its branches match the alternation of the rule,
     and the same for a group and for an option.
     This is the definition of @(tsee abnf::tree-match-element-p),
     in the form of rules for the three kinds of element.
     With them are the rules for the terminatedness
     of a tree that is built:
     a leaf of terminals is terminated,
     and a tree is terminated if its branches are.")
   (xdoc::p
    "The @('-elem') variants have the element as a variable,
     with hypotheses on it,
     instead of a call of an element constructor in the conclusion:
     in a proof about a parser,
     the element is a quoted constant of the grammar,
     which does not unify with a call of a constructor;
     the hypotheses are computed.")
   (xdoc::p
    "The lexer of Rust has the six theorems of matching
     for its own grammar
     (see @(see rust$::tree-construction-theorems));
     here the list of rules is a variable.
     It has no rules for terminatedness:
     its proofs enable the definitions."))

  ;; a tree of a rule:

  (defruled tree-match-of-make-tree-nonleaf
    (implies (and (abnf::rulenamep rulename)
                  (abnf::tree-list-list-match-alternation-p
                   branches
                   (abnf::lookup-rulename rulename rules)
                   rules))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? rulename
                                       :branches branches)
              (abnf::element-rulename rulename)
              rules))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf rulename branches)
              (abnf::element-rulename rulename)
              rules)))

  (defruled tree-match-of-make-tree-nonleaf-elem
    (implies (and (abnf::rulenamep rulename)
                  (equal elem (abnf::element-rulename rulename))
                  (abnf::tree-list-list-match-alternation-p
                   branches
                   (abnf::lookup-rulename rulename rules)
                   rules))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? rulename
                                       :branches branches)
              elem
              rules))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf (abnf::element-rulename->get elem)
                                  branches)
              elem
              rules)))

  ;; a tree of a group:

  (defruled tree-match-of-make-tree-nonleaf-group
    (implies (abnf::tree-list-list-match-alternation-p branches alt rules)
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              (abnf::element-group alt)
              rules))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf nil branches)
              (abnf::element-group alt)
              rules)))

  (defruled tree-match-of-make-tree-nonleaf-group-elem
    (implies (and (equal (abnf::element-kind elem) :group)
                  (abnf::tree-list-list-match-alternation-p
                   branches
                   (abnf::element-group->get elem)
                   rules))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              elem
              rules))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf nil branches)
              elem
              rules)))

  ;; a tree of an option:

  (defruled tree-match-of-make-tree-nonleaf-option
    (implies (or (abnf::tree-list-list-match-alternation-p branches alt rules)
                 (equal branches nil))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              (abnf::element-option alt)
              rules))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf nil branches)
              (abnf::element-option alt)
              rules)
             (abnf::tree-match-element-p
              '(:nonleaf nil nil)
              (abnf::element-option alt)
              rules)))

  (defruled tree-match-of-make-tree-nonleaf-option-elem
    (implies (and (equal (abnf::element-kind elem) :option)
                  (or (abnf::tree-list-list-match-alternation-p
                       branches
                       (abnf::element-option->get elem)
                       rules)
                      (equal branches nil)))
             (abnf::tree-match-element-p
              (abnf::make-tree-nonleaf :rulename? nil
                                       :branches branches)
              elem
              rules))
    :expand ((abnf::tree-match-element-p
              (abnf::tree-nonleaf nil branches)
              elem
              rules)
             (abnf::tree-match-element-p
              '(:nonleaf nil nil)
              elem
              rules)))

  ;; terminatedness:

  (defruled tree-terminatedp-of-tree-leafterm
    (abnf::tree-terminatedp (abnf::tree-leafterm nats))
    :expand (abnf::tree-terminatedp (abnf::tree-leafterm nats)))

  (defruled tree-terminatedp-of-tree-nonleaf
    (equal (abnf::tree-terminatedp (abnf::tree-nonleaf rulename? branches))
           (abnf::tree-list-list-terminatedp branches))
    :expand (abnf::tree-terminatedp (abnf::tree-nonleaf rulename? branches)))

  (defruled tree-list-terminatedp-of-cons
    (equal (abnf::tree-list-terminatedp (cons tree trees))
           (and (abnf::tree-terminatedp tree)
                (abnf::tree-list-terminatedp trees)))
    :expand (abnf::tree-list-terminatedp (cons tree trees)))

  (defruled tree-list-list-terminatedp-of-cons
    (equal (abnf::tree-list-list-terminatedp (cons trees treess))
           (and (abnf::tree-list-terminatedp trees)
                (abnf::tree-list-list-terminatedp treess)))
    :expand (abnf::tree-list-list-terminatedp (cons trees treess))))
