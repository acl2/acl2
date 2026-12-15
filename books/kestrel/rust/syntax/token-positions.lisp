; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "source-units")

; The proofs that fty::defalist makes about its type need induction,
; which the controlled configuration below turns off.

(fty::defalist token+span-offset-alist
  :parents (token-positions)
  :short "Fixtype of alists from offsets to tokens with spans."
  :key-type nat
  :val-type token+span
  :true-listp t
  :pred token+span-offset-alistp)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ token-positions
  :parents (syntax-for-tools)
  :short "The positions of the tokens of a source unit."
  :long
  (xdoc::topstring
   (xdoc::p
    "The abstract syntax records the span of each node
     (see @(see node-information)),
     not the span of each token that a node writes.
     Those are in the lexemes of the source unit
     (see @(see source-units)), beside the tree.
     The span of a node goes from the start of its first token
     after its outer attributes to the end of its last token,
     so the tokens of a node are found from its span:
     the token that starts where the node starts,
     the token that ends where it ends,
     and the tokens next to these,
     with whitespace and comments between them left aside.")
   (xdoc::p
    "Here the tokens of a source unit are indexed by their positions,
     in four tables, each a fast alist from an offset
     to a token with its span:
     the token that starts at the offset,
     the token that ends at the offset,
     the token after the one that ends at the offset,
     and the token before the one that starts at the offset.
     A query is a lookup,
     and building the tables is one pass over the tokens.
     The tables are to be freed with @(tsee token-positions-free)
     when they are no longer used.")
   (xdoc::p
    "An offset inside a token is in no table.
     The parser splits some tokens,
     such as the @('>>') that closes two lists of generic arguments,
     and a node can end inside such a token."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defoption token+span-option
  token+span
  :short "Fixtype of optional tokens with spans."
  :pred token+span-optionp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod token-position-tables
  :short "Fixtype of the tables of the positions of the tokens
          of a source unit."
  ((at-start token+span-offset-alist)
   (at-end token+span-offset-alist)
   (after-end token+span-offset-alist)
   (before-start token+span-offset-alist))
  :pred token-position-tablesp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define token-positions-add ((tokens token+span-listp)
                             (prev token+span-optionp)
                             (tp token-position-tablesp))
  :returns (new-tp token-position-tablesp)
  :short "Add tokens to the tables, after a token or none."
  (b* (((when (endp tokens)) (token-position-tables-fix tp))
       (token (token+span-fix (car tokens)))
       (span (token+span->span token))
       ((token-position-tables tp) tp)
       (at-start (hons-acons (span->start span) token tp.at-start))
       (at-end (hons-acons (span->end span) token tp.at-end))
       ((mv after-end before-start)
        (token+span-option-case
         prev
         :some (mv (hons-acons (span->end (token+span->span prev.val))
                               token
                               tp.after-end)
                   (hons-acons (span->start span) prev.val tp.before-start))
         :none (mv tp.after-end tp.before-start))))
    (token-positions-add (cdr tokens)
                         (token+span-option-some token)
                         (make-token-position-tables
                          :at-start at-start
                          :at-end at-end
                          :after-end after-end
                          :before-start before-start))))

;;;;;;;;;;;;;;;;;;;;

(define source-unit-token-positions ((unit source-unitp))
  :returns (tp token-position-tablesp)
  :short "The tables of the positions of the tokens of a source unit."
  (token-positions-add (source-unit-tokens unit)
                       (token+span-option-none)
                       (make-token-position-tables :at-start nil
                                                   :at-end nil
                                                   :after-end nil
                                                   :before-start nil)))

;;;;;;;;;;;;;;;;;;;;

(define token-positions-free ((tp token-position-tablesp))
  :returns (same-tp token-position-tablesp)
  :short "Free the fast alists of the tables."
  (b* (((token-position-tables tp) tp))
    (progn$ (fast-alist-free tp.at-start)
            (fast-alist-free tp.at-end)
            (fast-alist-free tp.after-end)
            (fast-alist-free tp.before-start)
            (token-position-tables-fix tp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define token-positions-lookup ((offset natp)
                                (table token+span-offset-alistp))
  :returns (token token+span-optionp)
  :short "The token at an offset in a table, if any."
  (b* ((pair (hons-get (lnfix offset)
                       (token+span-offset-alist-fix table))))
    (if pair
        (token+span-option-some (cdr pair))
      (token+span-option-none))))

;;;;;;;;;;;;;;;;;;;;

(define token-starting-at ((offset natp) (tp token-position-tablesp))
  :returns (token token+span-optionp)
  :short "The token that starts at an offset, if any."
  (token-positions-lookup offset (token-position-tables->at-start tp)))

(define token-ending-at ((offset natp) (tp token-position-tablesp))
  :returns (token token+span-optionp)
  :short "The token that ends at an offset, if any."
  (token-positions-lookup offset (token-position-tables->at-end tp)))

(define token-after ((offset natp) (tp token-position-tablesp))
  :returns (token token+span-optionp)
  :short "The first token that starts at an offset or after it,
          where the offset is the start or the end of a token."
  (b* ((token (token-starting-at offset tp)))
    (token+span-option-case
     token
     :some token
     :none (token-positions-lookup offset
                                   (token-position-tables->after-end tp)))))

(define token-before ((offset natp) (tp token-position-tablesp))
  :returns (token token+span-optionp)
  :short "The last token that ends at an offset or before it,
          where the offset is the start or the end of a token."
  (b* ((token (token-ending-at offset tp)))
    (token+span-option-case
     token
     :some token
     :none (token-positions-lookup offset
                                   (token-position-tables->before-start tp)))))
