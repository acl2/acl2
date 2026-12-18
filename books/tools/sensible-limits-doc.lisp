; Copyright (C) 2026, Google LLC
; License: A 3-clause BSD license.  See the LICENSE file distributed with ACL2.
;
; books/tools/sensible-limits-doc.lisp
;
; Acknowledgement: written with the help of Gemini.
;
; Documentation for sensible-limits.lisp.  The documentation lives in a
; separate book so that sensible-limits.lisp itself keeps no include-book
; dependencies.  This book includes sensible-limits.lisp, so including this
; book gives you both the macros and their documentation.

(in-package "ACL2")

(include-book "sensible-limits")
(include-book "xdoc/top" :dir :system)

(defxdoc sensible-limits
  :parents (macro-libraries)
  :short "Macros that set finite prover limits, local to the current book or
  form."
  :long "<p>The book @('tools/sensible-limits') provides a few macros for
  bounding the work the prover may do, so that a failing proof attempt fails
  quickly instead of running for a long time.  The book contains only macros:
  it defines no tables, includes no other books, and requires no trust
  tags.</p>

  @({
  (include-book \"tools/sensible-limits\" :dir :system)
  })

  <p>Including the book does not change any limits or hints by itself.  The
  limits take effect only when you use one of the macros below.  The settings
  they make are @(see local) to the enclosing book or @(tsee encapsulate)
  form (they are @(see acl2-defaults-table) settings and @(tsee
  add-default-hints) events), so a book that uses these macros does not impose
  its limits on books that include it.</p>

  <h3>Macros</h3>

  <ul>
  <li>@(tsee set-sensible-limits): set modest limits for the rest of the
  current book or @(tsee encapsulate).</li>
  <li>@(tsee set-large-limits): set larger, but still finite, limits for the
  rest of the current book or @(tsee encapsulate).</li>
  <li>@(tsee with-sensible-limits): run some events under the sensible
  limits.</li>
  <li>@(tsee with-large-limits): run some events under the large limits.</li>
  </ul>

  <h3>The limits</h3>

  <table>
  <tr><th>Setting</th><th>Sensible</th><th>Large</th></tr>
  <tr><td>@(tsee set-prover-step-limit)</td>
      <td>@('500000')</td><td>@('5000000')</td></tr>
  <tr><td>@(tsee set-backchain-limit)</td>
      <td>@('(50 100)')</td><td>@('(500 1000)')</td></tr>
  <tr><td>@(tsee set-induction-depth-limit)</td>
      <td>@('1')</td><td>@('3')</td></tr>
  <tr><td>@(tsee set-rewrite-stack-limit)</td>
      <td>@('500')</td><td>@('2000')</td></tr>
  <tr><td>@(tsee set-subgoal-loop-limits)</td>
      <td>@('(50 . 2)')</td><td>@('(500 . 2)')</td></tr>
  <tr><td>Maximum dots in a subgoal name</td>
      <td>@('4')</td><td>@('5')</td></tr>
  </table>

  <p>The subgoal depth limit is a @(see default-hints) entry.  It counts the
  case numbers in the @(see clause-identifier) of each goal, and stops the
  proof with an error once a goal has more than the allowed number of dots.
  With the sensible limits, @('Subgoal 1.2.3.4.5') (four dots) is allowed but
  @('Subgoal 1.2.3.4.5.6') (five dots) is not.  With the large limits, up to five
  dots are allowed.</p>

  <p>The macros remove each other's subgoal depth hint before they add their
  own, so you can switch between @('set-sensible-limits') and
  @('set-large-limits') in a single book.  The most recent call wins.</p>

  <h3>Example</h3>

  @({
  (in-package \"ACL2\")
  (include-book \"tools/sensible-limits\" :dir :system)

  (set-sensible-limits)

  (defthm easy-lemma ...)   ; proved under the sensible limits

  (with-large-limits
    (defthm harder-lemma ...)) ; proved under the large limits

  (defthm another-easy-lemma ...) ; sensible limits again
  })")

(defxdoc set-sensible-limits
  :parents (sensible-limits)
  :short "Set modest prover limits for the rest of the current book or
  @(tsee encapsulate)."
  :long "<p>General Form:</p>

  @({
  (set-sensible-limits)
  })

  <p>This macro expands to a @(tsee progn) of the following events, with the
  event summaries turned off:</p>

  @({
  (set-prover-step-limit 500000)
  (set-backchain-limit '(50 100))
  (set-induction-depth-limit 1)
  (set-rewrite-stack-limit 500)
  (set-subgoal-loop-limits '(50 . 2))
  })

  <p>It also installs a @(see default-hints) entry that stops a proof with an
  error when a subgoal name has more than four dots, for example @('Subgoal
  1.2.3.4.5.6').  Any subgoal depth hint installed earlier by @(tsee
  set-large-limits) is removed first.</p>

  <p>All of these settings are @(see local) to the enclosing book or @(tsee
  encapsulate).  Books that include the current book are not affected.</p>

  <p>See @(see sensible-limits) for an overview, and @(tsee
  with-sensible-limits) for a version that applies only to a few events.</p>")

(defxdoc set-large-limits
  :parents (sensible-limits)
  :short "Set larger, but still finite, prover limits for the rest of the
  current book or @(tsee encapsulate)."
  :long "<p>General Form:</p>

  @({
  (set-large-limits)
  })

  <p>This macro expands to a @(tsee progn) of the following events, with the
  event summaries turned off:</p>

  @({
  (set-prover-step-limit 5000000)
  (set-backchain-limit '(500 1000))
  (set-induction-depth-limit 3)
  (set-rewrite-stack-limit 2000)
  (set-subgoal-loop-limits '(500 . 2))
  })

  <p>It also installs a @(see default-hints) entry that stops a proof with an
  error when a subgoal name has more than five dots.  Any subgoal depth hint
  installed earlier by @(tsee set-sensible-limits) is removed first.</p>

  <p>All of these settings are @(see local) to the enclosing book or @(tsee
  encapsulate).  Books that include the current book are not affected.</p>

  <p>See @(see sensible-limits) for an overview, and @(tsee with-large-limits)
  for a version that applies only to a few events.</p>")

(defxdoc with-sensible-limits
  :parents (sensible-limits)
  :short "Run events under the limits of @(tsee set-sensible-limits)."
  :long "<p>General Form:</p>

  @({
  (with-sensible-limits event1 ... eventn)
  })

  <p>This macro runs @('event1') through @('eventn') inside an @(tsee
  encapsulate) with empty signature, after calling @(tsee
  set-sensible-limits).  The limits apply only to these events.  When the
  @('encapsulate') ends, the limits that were in effect before are restored.</p>

  <p>Each event gets its own prover step budget of 500000 steps (see @(tsee
  with-prover-step-limit)), so the events do not share one budget.  The
  @('encapsulate') as a whole is not step-limited, so an outer step limit does
  not cut the group short.</p>

  <p>Example:</p>

  @({
  (with-sensible-limits
    (defthm lemma-1 ...)
    (defthm lemma-2 ...))
  })

  <p>Note that the events are inside an @(tsee encapsulate), so @(see local)
  events among them are not exported.</p>")

(defxdoc with-large-limits
  :parents (sensible-limits)
  :short "Run events under the limits of @(tsee set-large-limits)."
  :long "<p>General Form:</p>

  @({
  (with-large-limits event1 ... eventn)
  })

  <p>This macro is like @(tsee with-sensible-limits), but uses the limits of
  @(tsee set-large-limits).  Each event gets its own prover step budget of
  5000000 steps.  When the enclosing @(tsee encapsulate) ends, the limits that
  were in effect before are restored.</p>

  <p>Example:</p>

  @({
  (set-sensible-limits)

  (with-large-limits
    (defthm hard-lemma ...))

  ; Sensible limits are in effect again here.
  })")
