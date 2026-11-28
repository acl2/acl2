; Copyright 2026 Google LLC
; Use of this source code is governed by a BSD-style license that can be
; found in the LICENSE file.
;
; Acknowledgement: This documentation was written with the assistance of Gemini.

(in-package "ACL2")

(include-book "xdoc/top" :dir :system)

(defxdoc defthm-prune
  :parents (proof-automation theories macro-libraries)
  :short "Heuristic theory pruning via computed hints (and @('defthm-prune') macros)"
  :long "<p>The zero-dependency community book @('tools/defthm-prune') provides
 a lightweight heuristic theory pruner implemented as a computed hint,
 @('(prune-theory-hint ...)'), together with thin drop-in convenience macros
 @('defthm-prune') and @('defthmd-prune').  It restricts a proof's initial
 @('\"Goal\"') theory to runes reachable from the symbols in the initial clause
 and its hints.  It introduces no @(see defttag)s, no axioms, and no
 @('include-book') dependencies, and works from any ACL2 package.</p>

 <h3>Usage</h3>

 @({
 (local (include-book \"tools/defthm-prune\" :dir :system))

 ;; Computed-hint form (primary interface -- usable in defthm, defthmd,
 ;; define :returns, defret, defrule, verify-guards, defun, etc.):
 (defthm my-thm
   (equal (foo (append x y)) ...)
   :hints ((prune-theory-hint :induct (foo x))))

 (defthm my-simple-thm
   ...
   :hints ((prune-theory-hint)))

 (defthm my-2hop-thm
   ...
   :hints ((prune-theory-hint :hops 2 :keep (helper1) :disable (bad-rule))))

 ;; Drop-in macro wrappers (expand directly to defthm/defthmd with
 ;; prune-theory-hint -- no make-event unless :prune-fallback t is passed):
 (defthm-prune my-other-thm
   (equal (foo (append x y)) ...)
   :hints ((\"Goal\" :induct (foo x))))

 (defthmd-prune my-disabled-thm
   ...)
 })

 <h3>Options for @('prune-theory-hint')</h3>

 @({
 (prune-theory-hint &rest opts)
 })

 <p>Fires at @('*initial-clause-id*') and returns an @(':in-theory') hint
 computed from the function symbols in the initial clause and hints, merged
 with any other standard @('\"Goal\"') hint keywords supplied in @('opts')
 (such as @(':induct'), @(':use'), @(':by'), @(':expand'), @(':cases'),
 @(':do-not'), @(':do-not-induct'), or @(':in-theory')
 @('enable')/@('disable')/@('e/d') deltas).</p>

 <ul>
 <li>@(':hops') (default @('1')): number of expansion hops from the seed
 function symbols through enabled definitions and covered non-primitive
 rewrite-rule right-hand sides.</li>
 <li>@(':keep') (default @('nil')): list of extra runic designators (or
 ruleset names) to keep enabled and seed from.</li>
 <li>@(':disable') (default @('nil')): list of runic designators (or ruleset
 names) to disable in the pruned theory.</li>
 </ul>

 <h3>Options for @('defthm-prune') / @('defthmd-prune')</h3>

 <p>@('defthm-prune') and @('defthmd-prune') are thin macros that rewrite any
 @('\"Goal\"') hint into a @('(prune-theory-hint ...)') computed hint while
 passing all other @(tsee defthm) options and subgoal hints through unchanged.
 Four additional optional keywords control pruning:</p>

 <ul>
 <li>@(':prune-hops') (default @('1')): forwarded as @(':hops').</li>
 <li>@(':prune-keep-rules') (default @('nil')): forwarded as @(':keep').</li>
 <li>@(':prune-fallback') (default @('nil')): when @('nil'), expands directly
 to @(tsee defthm)/@(tsee defthmd) with @('(prune-theory-hint ...)') and no
 @(tsee make-event) or step limit.  When @('t'), emits
 @('(make-event '(:or <pruned> <original>))') so that if the pruned attempt
 fails or exceeds @(':prune-step-limit'), ACL2 falls back transparently to the
 unpruned event.</li>
 <li>@(':prune-step-limit') (default @('50000')): prover step limit applied to
 the pruned attempt when @(':prune-fallback t'); may be @('nil') for no
 limit.  Unused when @(':prune-fallback nil').</li>
 </ul>

 <h3>How it works</h3>

 <ol>
 <li>Collects seed function symbols from the translated initial clause
 together with any @(':use'), @(':by'), @(':cases'), @(':expand'),
 @(':induct'), @(':in-theory') @('enable')/@('enable*'), and @(':keep')
 items.</li>
 <li>Expands the reachable symbol set by @(':hops') hops through enabled
 definition bodies and covered rewrite-rule right-hand sides, plus a one-step
 RHS-auxiliary closure on core arithmetic operators (preserving
 @('arithmetic-5') cleanup rules such as @('BUBBLE-DOWN') without pulling in
 unrelated domain definitions).</li>
 <li>Constructs a @('\"Goal\"') theory containing @(tsee minimal-theory),
 primitive @(':definition') runes, cheap structural rune classes
 (@(':compound-recognizer'), @(':equivalence'), @(':congruence'),
 @(':refinement'), @(':elim'), @(':tau-system'), @(':built-in-clause'), and
 @(':fake-rune-*')), and only those enabled @(':definition'),
 @(':executable-counterpart'), @(':induction'), @(':type-prescription'),
 @(':rewrite'), @(':linear'), @(':forward-chaining'), and @(':meta') runes
 whose trigger/LHS and hypotheses are covered by the reachable symbol set.</li>
 <li>Applies any @(':in-theory') @('enable')/@('disable')/@('e/d') (and
 @('tools/rulesets') @('*') variants) using ACL2's runic-designator
 semantics.</li>
 </ol>

 <p>The pure core function @(tsee prune-theory-for-fns) is also exported for
 programmatic inspection or custom computed hints.</p>")

(defpointer defthmd-prune defthm-prune)
(defpointer prune-theory-hint defthm-prune)
(defpointer prune-theory-for-fns defthm-prune)
