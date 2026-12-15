# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round7-coverage-01 /
  subagent R7-B / `experiments/next-2026-12-15/round7-coverage/`.
- **Exact claim, quantifiers and hypotheses:** M′′$_{d\ge\alpha k}$
  for fixed $\alpha>\alpha^*=2/(2-\ln2)\approx1.5304$: for all $k$,
  all $d\ge\alpha k$, all finite nonempty $X_i$, all per-edge
  kernels $F_{ij}\in[0,B]$ passing Row$_d$/C2$_d$/G2k at
  $(k,d,p,B)$ with $((4B)^k)^3\le2^p$, all $A$, $j_0=\max$ outside
  $A$ with $Z_A>0$: $Z_{A\cup j_0}/Z_A=E_{\mu_A}H\ge e^{-C|A|}$
  (weak) / $\ge e^{-C(|A|/d+|A|/k+1)}$ (sharp). Arbitrary hosts
  (not kernel455-restricted). Subcases tested: $B\le1$;
  internal$\equiv1$; column/soft-cover, scaled-quotient,
  concentrate-then-kill, soft-quotient, $\mathfrak B/0\times$partition
  families.
- **Method and reason for testing:** transfer-of-coverage attack
  (union bound on $\{C_i<\delta\}$, clamped Jensen, ANOVA/Gram)
  as the missing step after R6 refuted $d\le D_k$; exact
  small-model scans $k=4..64$ (Fractions) to search for
  $\alpha>\alpha^*$ counterexamples beyond templates.
- **Reproduce:** working directory
  `experiments/next-2026-12-15/round7-coverage/`; command
  `python scripts/coverage_scan.py` (Python 3.11+, stdlib only,
  deterministic, no seeds; runtime <1 min). Output
  `results/run_log.txt` (exit 0). §S3 $U$-values are float
  logsumexp (labelled Numerical); §S1/S4/S5/S5b/S6 exact Fractions.
- **Verdict:** **open** at compensated transfer-of-coverage
  (TC1+TC2, COVERAGE.md §4). Proved on paper: $B\le1$ subcase;
  uniform-$\mu_A$ sharp form ($k\ge K_0(\alpha)$). Refuted on
  paper: naive transfers ($\sum q_i^A\le1-\eta$,
  $\sum E(1-C_i)_+\le2$, Gram-diagonal centred/uncentred,
  fixed-order ANOVA, per-threshold product coverage). No
  counterexample at $d\ge\alpha k$ found. Conditional downstream
  $E=2a+9$, infimum $2\alpha^*+9\approx12.06$; unconditional $E=13$.
- **Evidence:** `COVERAGE.md` (statement, proofs, computations,
  consequence); `scripts/coverage_scan.py`
  SHA-256 `F124573671D0019976E546EB9E5BCD9D37B8C4DE9CA6B6E142F3FC04646EA1BF`;
  `results/run_log.txt`
  SHA-256 `B186BA123E0E534833EB2FCDA1DF32409C370253EFB26AA1B66F979D99BAA91C`;
  `COVERAGE.md`
  SHA-256 `029EED9755C1F00A13A1EA4681D7775402057E9D27A7CE7BFC5220C3CB53B1D4`
  (at filing; regenerate by rerunning script and rehashing).
  Independent check: script asserts $R=\sum_tS_t$ (ANOVA, §S6),
  $Z$ DP vs $1-m/d$ (§S4), exact test equivalences (§S1/§S5).
- **What failed, and why:** precise steps in COVERAGE.md §6:
  union bound ($\mathfrak B/0$ compensation), Gram-diagonal
  (deterministic mixed family, $\|d_i\|_2^2=2$), ANOVA truncation
  ($S_3$ dominates pair tail), $\|d_i\|_2$/hypercontractivity,
  concentrate-then-kill LP barrier.
- **Retention:** `COVERAGE.md`, this file, script and log are the
  unique record; log is deterministic generated output,
  regenerable by the command above. No Lean built/modified.
- **Next experiment or stopping reason:** prove TC1+TC2 for
  marginal-based caps under $\mu_A$ at $d\ge\alpha k$ via a
  centred row-profile leaf inequality (COVERAGE.md §3.5, §4),
  or find a passing $\alpha>\alpha^*$ family violating
  compensated coverage beyond two-type mechanisms (§2.3 barrier
  covers two-type concentrate-then-kill only).
