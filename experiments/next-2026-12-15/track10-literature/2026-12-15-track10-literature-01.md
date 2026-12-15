# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-track10-literature-01 /
  2026-12-15 / subagent (Track 10 of 10) / literature synthesis
- **Exact claim, quantifiers and hypotheses:** Literature-verification claim:
  as of the search date **15 Dec 2026**, the strongest verified bounds for
  Erdős #787 ($g(n)$ = min over $n$-element hosts of max distinct-pair
  sum-free subset; $x+x$ allowed) are lower $(\log n)^{1+c}$ for every fixed
  $c<1/68$ (Beker, refereed IMRN 2026) resp. $c<1/36$ (Zhi, unrefereed claim),
  repo Lean $(\log n)^{14/13}/(\log\log n)^{22/13}$; upper
  $\exp(O(\sqrt{\log n}))$ for all $n$ (Ruzsa 2005, $\forall c>\sqrt{8\log2}$).
  No prior 14/13 claim and no primary $\exp(\Theta(\sqrt{\log n}))$ lower
  conjecture found (search-limited). Hypotheses distinguished: arbitrary
  hosts ($\mathbb Z$, hence $\mathbb R$ via Choi) vs interval/odd-order
  inputs in configuration theorems.
- **Method and reason for testing:** Re-verify prior REVIEW §10/§12 claims
  against primary sources (arXiv abs/HTML v1-vs-v2, journal/Crossref pages,
  FC statement file, zbMATH review); search for 2025–26 successors and any
  14/13 / square-root-conjecture statements; classify internal tower notes.
- **Reproduce:** working directory
  `experiments/next-2026-12-15/track10-literature/`; web fetches of
  arxiv.org/abs+html (1804.03356, 2501.10203v1/v2, 2610.03750v1,
  2603.27045), export.arxiv.org API (`ti:"k-configurations"`,
  `all:"Erdos-Moser"…`), api.crossref.org (10.1093/imrn/rnag235),
  raw FC 787.lean (main), erdosproblems.com/787, Cambridge Sanders page;
  shell Invoke-WebRequest + regex extraction for reference tails.
  No Lean builds. Search strings logged in LITERATURE.md §5.
- **Verdict:** proved on paper (literature statements verified against
  primaries; priority conclusion **search-limited / inconclusive as proof
  of priority**, absence-of-evidence caveat retained). Citation corrections
  E1–E8 recorded (LITERATURE.md §7).
- **Evidence:** `LITERATURE.md` (this folder; verified bibliography §6,
  primary quotes with theorem numbers throughout, gap map §4, priority
  wording §5, errors §7). SHA-256 (LITERATURE.md):
  `05887213050F1FA4A1D21DDEA181902924624861ECE9C98B5B05ADC03E38603A`.
- **What failed, and why:** Ruzsa PDF paywalled (Springer) — p.77 theorem
  verified via zbMATH verbatim review quote + page-image transcription,
  cross-checked vs Sanders Thm 1.1 / Beker §1 (residual risk: low).
  arXiv `all:` API search misses diacritic titles — supplemented with
  `ti:"k-configurations"` API query. No other failures.
- **Retention:** `LITERATURE.md` + this note are the unique evidence
  (search logs summarised in §5/§8); regenerate by re-running the fetches
  above. Deterministic except live web pages (FC main, erdosproblems.com).
- **Next experiment or stopping reason:** Paper §§1/3/16 must adopt §5
  wording + §7 corrections (IMRN publication, $-o(1)$ sign, Sanders base-3
  note, Zhi v1-numbering note). Re-run priority searches at submission.
