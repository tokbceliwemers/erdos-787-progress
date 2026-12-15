# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-track9-transfer-01 / 2026-12-15 /
  Track 9 subagent (endpoint transfer analysis) /
  `experiments/next-2026-12-15/track9-transfer/`
- **Exact claim, quantifiers and hypotheses:** Analysis of the *conditional* Lean
  reduction `Sub437Scaled435.endpoint` (canonical tree
  `proofs/analytic/Erdos787Analytic/Sub437Scaled435.lean:529-577`): given
  `Config C k` for some fixed `C>0`, all large `k` (arbitrary positive integer
  hosts, then arbitrary real hosts via `Sub206RationalProj`), it derives
  `M(A) ≥ c·(log|A|)^{14/13}(log log|A|)^{-22/13}`. Claims made here:
  (1) [Paper proof] exponent genealogy `14/13=1+1/13`, `-22/13=-(1+9/13)` with
  Lean lemma attribution per step; (2) [Paper proof, conditional on shape axioms
  S1–S3/S2′ in `TRANSFER.md` §3.1] barrier: no transfer of this shape (outer `K`,
  block `k=K/q`, prefix stages from nested upward-closed families inside `A`,
  Config trigger `Φ_{C'}(k)≤e^x`) exceeds main exponent `14/13`;
  (3) paper §14 (release candidate) vs Lean constants cross-check: no material
  mismatch. No claim about `g(n)` beyond the Lean-checked conditional reduction;
  hosts are arbitrary (not intervals) exactly as in Lean.
- **Method and reason for testing:** Read Lean ground truth first (full
  `Sub437Scaled435`, plus `Sub203HostPrefix`, `Sub206RationalProj`, `Sub205Gdef`,
  `OneThirteenthScale`, and cited `TuranConflict`/`Sub233`/`Sub262` parts), then
  paper §12/§14/§15 arithmetic. Reason: determine whether endpoint-transfer
  losses (`q`, floors, `1/800`, `D63` constant, sign transfer) are exponent-level
  and could be reduced to beat `14/13` without touching the upstream Config
  threshold exponent 13. No Lean build run (per task; at most reading).
- **Reproduce:** Working directory
  `C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track9-transfer`.
  Command: `python scripts\exponent_check.py` (Python 3, stdlib only, no seed —
  deterministic arithmetic; runtime <1s, no disk beyond `results/run_log.txt`).
  Lean sources are the canonical tree at the lines cited in `TRANSFER.md`;
  paper source (read-only)
  `C:\Users\skaya\Desktop\math\erdos-787-1-13-release-candidate\paper\paper.tex`.
- **Verdict:** proved on paper (barrier §3.2 of `TRANSFER.md`, under explicitly
  named shape axioms) + source-verified genealogy/audit/cross-check
  (Lean lines read, not recompiled); numerical evidence only for the script's
  constant/asymptotic-coefficient checks. **Headline: exponent forced at 14/13
  by transfer shape (yes); concrete improvements are constant-level only**
  (`b→(1024C')^{1/13}`, `logQ` 100→43/13, `α→1/14`, etc.); main-exponent
  improvement requires upstream threshold exponent `E<13`.
- **Evidence:** `TRANSFER.md` (genealogy table §1, bottleneck verdicts (a)–(f) §2,
  barrier + quantified proposals §3, paper cross-check §4);
  `scripts/exponent_check.py`; `results/run_log.txt`.
  SHA-256: `TRANSFER.md` `D6B5AFA247E3D934380881D2BF20748E48B965BFA5F675BC1160205198B7FCB7`;
  `scripts/exponent_check.py` `FD59110756ECCC5B444CC6A65D14B97B4E56AEFB401CB18135D1DC01C92BC190`;
  `results/run_log.txt` `6608656205A734A0C4E8FA4FE1179E2DC0EBA382FDDEE1E94EF7AB2130EF14FD`.
  Independent check: none (single-agent source reading + script); assumptions are
  the shape axioms S1–S3/S2′ stated in `TRANSFER.md` §3.1 — Tier-1 barrier needs
  only S1–S3, Tier-2 (loglog exponent) additionally S2′ (Lean’s A2 bound).
- **What failed, and why:** Improvement routes refuted *within the shape*:
  variable/growing `q` (worse or constant-only, §3.3); `D63` constant change
  (cancellation `k_max∝(C')^{-1/13}` independent of `C₀`, §2d/§3.3);
  increasing/random prefixes (break `sumFreeWrt_union_of_stage` safety,
  `TuranConflict:13333-13376`; upward-closed nested families are uniquely
  top-sets, §2e); stage-dependent `Q_i` and two-level blocks (log-budget
  `ΣlogQ_i≤x`, optimum single-level at `k_max`, §3.4). Precise obstruction in
  each case is in `TRANSFER.md`. Not a timeout/refutation of `g(n)` bounds by
  other methods.
- **Retention:** `TRANSFER.md` and this record are the unique evidence (paper
  proof); `scripts/exponent_check.py` is retained source;
  `results/run_log.txt` is deterministic generated output, regenerable by the
  command above (SHA should reproduce byte-for-byte).
- **Next experiment or stopping reason:** Stopping for this track. Suggested
  follow-ups (other tracks): (i) constant-level Lean simplifications
  (`b_min` in `compare`, sharper `logQ63≤(43/13+o(1))logx`) if explicit `c`
  ever wanted; (ii) upstream: threshold exponent `E<13` via 569 seed/radius
  accounting. INDEX registration deferred to coordinator (this track was
  scoped to its own folder only).
