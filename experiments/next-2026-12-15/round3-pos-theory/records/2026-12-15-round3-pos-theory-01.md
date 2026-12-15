# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round3-pos-theory-01 /
  2026-12-15 / Round 3 Track R3-E (subagent) /
  `experiments/next-2026-12-15/round3-pos-theory/`
- **Exact claim, quantifiers and hypotheses:** Positive hosts `A⊆{1,2,…}`,
  `M(A)=α(G_A)`, `x~y iff x+y∈A`, distinct pairs only. Claims: (i) [PROVED]
  single-endpoint family `A(c,t)` (interval core + consecutive evens +
  endpoint `L=f+E`) has `M=⌈t/2⌉+3` under `(c−1)/2≤t≤c−1` (c odd), hence
  staircase `M≈n/6` at optimal tuning; (ii) [PROVED] dyadic `J`-level hosts
  (`c` divisible by 4) satisfy `c/4+J+2≤M≤c/4+2J+1`, `n=c(1+J/2)+1`, hence
  `M_pos(n)=O(√n)` for all large n via padding lemma; (iii) [EXACT-finite]
  exact `M` values for named hosts at n=48..400 (CP-SAT OPTIMAL / lb=ub /
  clique certificates), incl. dyadic beats baseline (15<20 at n=100,
  20<36 at n=200, 30<70 at n=400, 12<14 at n=64 unrestricted width);
  (iv) [PROVED obstruction, complete dyadic levels only] step ratio must
  divide 2 / `E_{j+1}≥2E_j` for residue-class cliquifying; `ρ<2` dyadic
  variant refuted by mod-4 obstruction + computation. No claim of general
  positive lower bound `Ω(√n)` (conjecture labelled as such), no POS128
  restricted optimum.
- **Method and reason for testing:** Paper analysis of Round-2 POS128
  staircase hosts `[1..c]∪evens∪{L}` (clique partition + witness);
  generalisation to dyadic levels suggested by the matching/clique
  structure; exact CP-SAT (OR-Tools) and greedy-LB/colouring-UB screening
  (copied Round-2 `core.py`/`alpha_fast.py`, unmodified) for finite hosts;
  structured family search (multi-endpoint, dyadic-2/3, AP-mod,
  two-interval, recursive core, shifted core, huge endpoints) and
  LB-scored swap annealing (heuristic label) at n=64,100,200,400.
- **Reproduce:** workdir = this folder; Python 3.11.9, OR-Tools 9.15.6755;
  commands listed in POS-THEORY.md §6 (baseline_theory, sweep_ct,
  l_sweep_large, families_search, dyadicJ, dyadic_general, dyadic_small,
  dyadic_witness, dyadic_rho, anneal_search, verify3, make_instances).
  Seeds: families/anneal/structure seeds fixed in scripts (20261215 etc.);
  sweep deterministic. Runtimes: most scripts seconds–minutes; CP-SAT
  spot checks <1s each on structured hosts (verify3 total <1s).
- **Verdict:** proved on paper (Theorems 1–2, padding lemma, ρ-obstruction
  for complete levels) + exact-finite computations (verify3 ALL_PASS);
  heuristic searches numerical only; general `Θ(√n)` optimality and exact
  dyadic formula `c/4+J+2` for all parameters are conjectures, labelled.
- **Evidence:** `POS-THEORY.md` (proofs + tables); `results/*.json`
  (baseline, sweep_ct_n*, l_sweep_large, families, dyadicJ,
  dyadic_general, dyadic_small, dyadic_witness, dyadic_rho (negative),
  anneal, verification3); `instances/*.json` (named hosts with A, M/bounds,
  witness, label); independent check `scripts/verify3.py` (fresh CP-SAT
  model from definition, does not import poslib/core for that check):
  ALL_PASS=true for baseline n48/n64, dyadic n64/n100/n200/n400.
  SHA-256 in `SHA256SUMS.txt` of this folder.
- **What failed, and why:** `ρ<2` dyadic levels (clique certificates fail:
  core odd mod-4 classes have pair sums ≡2 mod 4 in `(E1,2c]` not covered
  by multiples-of-4 level; greedy LB ≈c/4) — precise step in POS-THEORY §4.
  Multi-endpoint/AP-mod/two-interval/recursive/huge-endpoint families and
  annealing did not beat dyadic hosts at n≤400 (numerical, not proofs).
  No CEGIS run in this track; Round-2 CEGIS timeouts for POS128 restricted
  optima remain open and are not claimed.
- **Retention:** `POS-THEORY.md`, `instances/*.json`, and `results/*.json`
  are the retained evidence; all are regenerable by the commands above
  (anneal/families results are seed-fixed but wall-clock-independent in
  their exactified finalists). Scripts `core.py`/`alpha_fast.py` are
  byte-copies from Round 2 (attribution in those files).
- **Next experiment or stopping reason:** (1) prove dyadic exact formula
  (close `J−1` gap) or find a counterexample clean case; (2) attempt
  general lower bound `n=O(M²)` for positive hosts via band recursion, or
  search for a non-level polylog positive construction; (3) CEGIS for
  POS128 n=25..64 restricted optima with symmetry breaking.
