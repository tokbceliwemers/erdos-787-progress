# Private Erdős #787 progress dashboard

Design approved in chat on 2026-12-04 (Asia/Tomsk). The website is a separate
view of the research; it does not resume the paused mathematics goal or change
its objective.

## Purpose and audience

Give the owner a private, single-page answer to three questions: what is
established, what is still being proved, and what should happen next. Deploy
through Sites with the owner-private audience; do not publish to an open or
shared audience. Start from a new Site; do not edit an existing portfolio or
research site.

## Content and layout

- **Overview:** State that the unrestricted asymptotic problem is open. Show
  the date of the latest content update, the separate lower/upper scales, and
  the current proof milestone. Do not turn this into an estimated completion
  percentage.
- **Asymptotic proof track:** Clearly separate established reference bounds,
  Lean-checked graph-counting or arithmetic components with stated scope, and
  the unproved 1/13 candidate. Show the precise next gap and longer-range
  target. An interrupted attempt or green component check does not establish
  the candidate bound.
- **Finite results:** Show exact g(n) through 59 from the checked thresholds,
  and a separate k=7 card with n_max(7) at least 59, not equality. Label the
  mathematical prefilter's 3,724 exclusions out of 10,990 original cases as
  preprocessing coverage. Retain checked cases and timeouts as different
  outcome types; do not count either as progress on the asymptotic scale.
- **Dated update log and evidence:** Each milestone identifies its status,
  narrow scope, date, and evidence. Use public source URLs only for material
  known to be published. Describe local-only evidence by theorem or report
  name without uploading unreviewed notes, traces, credentials, or raw logs.
  Label draft or unverified claims consistently.
- Use a readable research-dashboard layout, with the progress summary first,
  then separate asymptotic and finite sections and the log. Stack content and
  allow formulas to wrap on phones; do not depend on color to convey status.

## Site implementation and maintenance

Luna will build a standalone buildless HTML/CSS/JS site in a new Site source
directory. The visible progress records, dates, status labels, and evidence
references live in one validated progress data file. HTML and style are
separate from those records. Use local assets and no account integration,
external script, live filesystem scan, database, or scheduled monitor.

When a material research result is verified in this chat, update the
corresponding record and append a dated log entry, check the evidence and
scope, then deploy a new revision of the same private Site so its link stays
the same. Keep the checked sources for each revision. A broken data load
must not show an invented value or stale claim as current.

## Review and launch criteria

After Luna completes the first build, send Luna a **separate** QA follow-up
before launch. Verify the data and evidence links, interactions and keyboard
navigation, light/dark contrast if both modes are offered, and visual
readability and absence of overflow at desktop and narrow-mobile widths.
Fix observed issues and repeat the affected checks. Parent owns registration,
Site source packaging and private deployment. Launch only the reviewed
revision, verify the deployment result, open the Site when supported, and
return the deployed link.

Keep the math proof files and frozen benchmark unchanged. Site deployment
does not include those files.
