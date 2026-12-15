# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-track8-beker-audit-01 /
  2026-12-15 / Track 8 subagent / `experiments/next-2026-12-15/track8-beker-audit/`
- **Exact claim, quantifiers and hypotheses:** Audit of AUD-04 Eq. (4):
  for integer $t\ge9216$, $H_t=1+\log(2t)$,
  $\Phi(t)=\exp(10^{110}t^{13}H_t^9)$, finite $X,Y$ (real, reduced to
  integers in Step 0), $n=|X|$, $m=|Y|$, $d=|X\setminus Y|$,
  $a=\alpha(G(X,Y))$: $a<t$, $m\le2n$, $n\ge4t^{44}\Phi(t)$
  $\Rightarrow d<n/t^{43}$, *conditional on the paper proof of Eq. (3)*
  $B\le2^{23}a^6(m/d)^4$ (AUD-01 premise). Restricted one-step local
  implication for arbitrary hosts' layers; not a completed-chain claim,
  no terminal-cost accounting, no improvement to the unrestricted 1/13
  theorem claimed.
- **Method and reason for testing:** Paper re-derivation of the Eq. (4)
  chain with a generalised drop exponent $E$; verbatim reading of frozen
  Lean (`TuranConflict.lean:361,8266,8507,9802,9821,19648-19944`,
  `Sub437Scaled435.Config`, `OneThirteenthScale:40`, `Sub481Ledger`,
  `Sub565Weighteddef.log_Dd_le181_498`, frozen `Audit787.fixed_config`);
  log-scale numeric verification in Python. Reason: locate where the
  $t^{178}/t^{181}/t^{13}$ losses sit, whether the frozen difference
  Plünnecke wrapper closes the draft's sketch gap, and whether the
  $181$ (Dd upper-vs-lower direction) is a real loss.
- **Reproduce:** working directory
  `experiments/next-2026-12-15/track8-beker-audit/`;
  `python verify_beker.py` (stdlib only, Python 3.11-class; no seeds —
  deterministic arithmetic). No Lean builds run (per instructions).
  Runtime <1 s.
- **Verdict:** proved on paper (Eq. (4) implication re-derived
  step-by-step, conditional on Eq. (3) as in AUD-01) / numerical
  verification (density margins, $\Phi$ vacuity, counterfactual reaches)
  / Lean-frozen statements read verbatim (not re-run). Key findings:
  $43=\lfloor(181-6)/4\rfloor$ is the density ceiling; Dd direction in
  audit is correct (lower bound used; upper bound
  `log_Dd_le181_498` is the frozen endpoint's opposite-direction tool;
  both $\asymp t^{181}$); frozen wrapper at `TuranConflict:361` closes
  the Plünnecke summing/squaring gap with no exponent change; binding
  reach loss is the threshold exponent $s=13$ (Beker route: $68$),
  not $181$ (leaner Dd $\Rightarrow E=1$, reach unchanged).
- **Evidence:** `BEKER-AUDIT.md` (exponent ledger, wrapper analysis,
  loss ranking, present/missing Lean inventory);
  `verify_beker.py` + `verify_beker_output.txt` (ALL PASS).
  SHA-256 recorded in `SHA256SUMS.txt`. Beker Thm 3.1/Lemma 4.3 quoted
  only via audit STATUS §B — flagged unverified here.
- **What failed, and why:** No Lean formalisation attempted (by scope).
  Eq. (3)-as-stated is absent from frozen Lean (grep evidence in
  BEKER-AUDIT §5); DRC/popular-difference components exist with
  different normalisations and an un-discharged `hpop` hypothesis.
  Counterfactual "leaner Dd improves Eq. (4)" refuted by direction
  analysis: smaller Dd raises the Config floor above the embedded
  density.
- **Retention:** `BEKER-AUDIT.md`, `EXPERIMENT.md`,
  `verify_beker.py` are the unique records; `verify_beker_output.txt`
  is deterministic regenerated output (`python verify_beker.py`).
  No byte-identical retained copy elsewhere. INDEX.md registration left
  to coordinator (track-folder-only scope).
- **Next experiment or stopping reason:** Stopping. Follow-ups named in
  BEKER-AUDIT §5: formalise Eq. (3) only if independently motivated;
  reach improvement requires beating the threshold exponent $s=13$
  (i.e. improving beyond 1/13), not Dd bookkeeping.
