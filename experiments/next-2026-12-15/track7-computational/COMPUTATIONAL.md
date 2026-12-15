# Track 7 — Computational discovery at small n (Erdős #787)

Date: 15 December 2026. Track: `experiments/next-2026-12-15/track7-computational/`.
Labels (repo AGENTS.md): **[PROVED]** = proved in cited repo work / elementary;
**[VERIFIED]** = finite computation checked by an independent method here;
**[NUMERICAL]** = heuristic finite evidence; **inconclusive** = solver timeout
(never a refutation). No Lean work in this track. Frozen releases untouched.

## Verdict (TL;DR)

- **SYM32** (signed hosts A⊆[−32,32]): for every n=8..24 we found a host with
  M(A) = 3 (n=8–13), 4 (n=14–21), 5 (n=22–24) — exactly the repo's
  **[PROVED]** unrestricted values g(n) on this range
  (`data/n100_bound_table.md`: n_max(3)=13, n_max(4)=21, witnesses to 31).
  Since a SYM32 host is a real host and the repo lower bound applies to all
  real hosts, these SYM32 values are therefore **globally optimal for
  n=8..24 [PROVED modulo the repo's Lean proofs]**, with our hosts'
  M(A) values independently **[VERIFIED]** here (CP-SAT OPTIMAL 34/34 and
  brute-force subset enumeration, §7).
- **POS64** (literal prompt universe A⊆[1,64]): best M found is strictly
  worse: 4 (n=8–10), 5 (11–15), 6 (16–21), 7 (22–24). The bounded-positive
  restriction changes the small-n optimum — sign/zero and range matter at
  this scale. Optimality *within POS64* is claimed only where an exact
  decision below proves it (§6); otherwise these are upper bounds on the
  POS64-restricted minimum.
- **Structure:** every best host found (both universes) is an interval core
  of length ≥ n/2 (34/34) plus few outer points: SYM = near-symmetric core
  around 0 with 0–2 outer points/chopped ends (≤3 integer runs for 16/17; the anneal-found n=20 host has 4);
  POS = core [1..c] plus either one far endpoint or an even shell plus a far
  endpoint L (≈3c) whose pair representations create matching conflicts.
  All are strongly anti-Sidon (pair-sum collision fraction 0.47–0.80).
  Fourier spectrum in ℤ₁₂₇ is interval-like, **not** large (D₀.₂₅ = 9–25,
  at/below interval baselines, well below random-host medians) — no
  large-spectrum mechanism at these sizes.
- **Chains (§1 midpoint model):** per-step-greedy chains from the best hosts
  give K = Σaᵢ + terminal (§5, exact α per chosen Y; per-step optimality
  proved where labelled). Interval starting hosts beat extremal-sum hosts
  as midpoint-chain starts at n=13 (K=9 vs 10) — tiny-n mechanism only.
- **New construction family?** No family beyond the SYM core+shell pattern
  (essentially the repo's A21/A31/A43 pattern, rediscovered by parametric
  sweep) and its POS analogue. The POS analogue is stated precisely in §8
  as a testable family at larger n. Nothing here refutes or supports any
  asymptotic scale: at n≤24, (log n)^{14/13} ∈ [2.2, 3.5] with unspecified
  constant/log-log factors — comparison is meaningless and made only
  numerically in the tables.

## 1. Model audit (definitions followed exactly)

**Sum form (Tasks 1–2).** For finite A⊂ℤ, M(A) = max{|B| : B⊆A, ∀ distinct
x,y∈B: x+y∉A}. Conflict graph G_A: vertices A, edge x≠y iff x+y∈A;
M(A)=α(G_A). (Repo `proofs/WitnessesStandalone.lean` `IsSumAvoiding`;
`data/n100_bound_table.md` defines g(n)=min_{|A|=n} M(A).) Distinct pairs
only — x+x∈A never creates a conflict (this matters: e.g. 0∈A does not
conflict with itself).

**Midpoint/chain form (Task 3, construction STATUS §1).** For X,Y⊂ℝ,
G(X,Y) joins distinct x,x'∈X iff (x+x')/2∈Y; a(X,Y)=α(G(X,Y)). Chain
F₀,…,F_{L−1},F_L=∅, F_{i+1}⊆ distinct-pair midpoints of F_i,
a_i=a(F_i,F_{i+1}), K=Σ_{i<L}a_i, with compulsory terminal
a_{L−1}=|F_{L−1}|. ⚠ α in midpoint form with Y=A is a *different* graph
from M(A) (it is M(2A)-type: (x+y)/2∈A ⟺ x+y∈2A). Tasks 1–2 use sum form;
Task 3 uses midpoint form; numbers are never mixed.

**Scaling invariance.** For d≠0, M(dA)=M(A) (pair sums scale). Tables give
the *primitive* representative A/gcd(A) (verified same α); as-found scaled
replicas are in instances/*.json. Translation does **not** preserve M
(shifted symmetric hosts collapse to M≈n — checked in explore.py).

**Universes.** The prompt's A⊆[N] is ambiguous for signed optima (repo
witnesses use negatives/0, e.g. A7=[−3..3], A21⊆[−15,15]). We therefore
run **two** bounded universes and never merge their claims:
POS64 = [1,64] (literal), SYM32 = [−32,32] (width 64, signed analogue).
Findings in [−32,32] use max|A|≤32; repo witnesses for n≤24 fit after
descaling (n=16 witness is 8× a [−9,9] host). Unrestricted g(n) needs
neither bound — POS64/SYM32 optima are restricted minima.

**Known external values (not claimed as ours).** **[PROVED in repo]**
g(n)=3 on 8–13, 4 on 14–21, 5 on 22–31 (n_max(3)=13, n_max(4)=21,
n_max(5)=31, Lean/SAT/Farkas; `data/n100_bound_table.md`,
`data/verified_1_100.txt`). Our SYM32 search independently reaches these
values; known hosts are used in §4 only as a comparison set.

## 2. Methods

Exact α (for a given host): (i) branch-and-bound max-independent-set with
colouring bound (`core.py: exact_alpha_bb`, Tomita-style on complement);
(ii) CP-SAT MIS (`cpsat_alpha`, 8 workers, 30s cap — all 34 best hosts
OPTIMAL in <0.5s); (iii) brute force in `verify.py` (exhibit independent
k-set + enumerate ALL (k+1)-subsets). Search used (i) only for speed;
(ii)+(iii) are the certificates.

Search per (universe,n), seeds fixed (run_search.py; total 345.9s):
(A) deterministic structured sweep — all intervals in-universe; SYM:
core [−c,c] + step-s shells + endpoint pair/single (±L), ±d holes;
POS: core [1..c] + step-s outer + endpoint L (coarse grid), two-block
hosts, scaled cores (SYM 7,557 / POS 9,354 candidates);
(B) simulated annealing, scalarised score α·1000−edges, swap moves,
seeds 1000+n random (4s), 2000+n structured-seed (4s), 3000+n interval-seed (2s);
(C) exhaustive 1-swap polish of the incumbent.
Then (D) fine sweep (fine_sweep.py): ALL endpoints L (the coarse grid
missed POS n=21's L=42), SYM holes/endpoints — 22,924 evals, 2.6s,
improved POS n=15,19,20 (α) and n=13,22 (edges);
(E) POS phase 3: two-endpoint sweep (167,175 evals) + 12s×2 anneals for
n∈{11,12,16,22,23,24} — **no improvement** (results/pos_phase3.json).

Exact bounded-universe decisions (§6): all-clause CP-SAT (a clause per
(k+1)-subset B of U: ¬a_B ∨ a_{sums}) and CEGIS-lazy variants. Naive
CEGIS as a *finder* failed (SYM32 n=13,k=3: 350 iters/60s, α stuck 5–9);
kept for transparency, used only for decisions.

Software: Python 3.11.9, NumPy 2.4.6, OR-Tools 9.15.6755 (`ortools` import
verified). No Lean builds.

## 3. Task 1 — extremal hosts at n=8..24

### SYM32 best hosts

| n | M (exact) | primitive A | edges | method | CP-SAT alpha | verify-combos | (log n)^{14/13} |
|---|---|---|---|---|---|---|---|
| 8 | 3 | [-4, -3, -2, -1, 0, 1, 2, 3] | 22 | structured | 3 OPTIMAL | PASS (70) | 2.20 |
| 9 | 3 | [-4, -3, -2, -1, 0, 1, 2, 3, 4] | 28 | structured | 3 OPTIMAL | PASS (126) | 2.33 |
| 10 | 3 | [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4] | 35 | structured | 3 OPTIMAL | PASS (210) | 2.46 |
| 11 | 3 | [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] | 43 | structured | 3 OPTIMAL | PASS (330) | 2.56 |
| 12 | 3 | [-7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] | 50 | structured | 3 OPTIMAL | PASS (495) | 2.67 |
| 13 | 3 | [-7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7] | 58 | structured | 3 OPTIMAL | PASS (715) | 2.76 |
| 14 | 4 | [-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] | 70 | structured | 4 OPTIMAL | PASS (2002) | 2.84 |
| 15 | 4 | [-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] | 81 | structured | 4 OPTIMAL | PASS (3003) | 2.92 |
| 16 | 4 | [-9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] | 91 | structured | 4 OPTIMAL | PASS (4368) | 3.00 |
| 17 | 4 | [-9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9] | 102 | structured | 4 OPTIMAL | PASS (6188) | 3.07 |
| 18 | 4 | [-9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 11] | 113 | anneal-random | 4 OPTIMAL | PASS (8568) | 3.14 |
| 19 | 4 | [-11, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 11] | 125 | structured | 4 OPTIMAL | PASS (11628) | 3.20 |
| 20 | 4 | [-15, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 12] | 130 | anneal-structured-seed | 4 OPTIMAL | PASS (15504) | 3.26 |
| 21 | 4 | [-15, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15] | 146 | structured | 4 OPTIMAL | PASS (20349) | 3.32 |
| 22 | 5 | [-13, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11] | 172 | anneal-random | 5 OPTIMAL | PASS (74613) | 3.37 |
| 23 | 5 | [-13, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13] | 187 | structured | 5 OPTIMAL | PASS (100947) | 3.42 |
| 24 | 5 | [-15, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13] | 203 | polish-1swap-best | 5 OPTIMAL | PASS (134596) | 3.47 |

### POS64 best hosts

| n | M (exact) | primitive A | edges | method | CP-SAT alpha | verify-combos | (log n)^{14/13} |
|---|---|---|---|---|---|---|---|
| 8 | 4 | [1, 2, 3, 4, 5, 6, 7, 9] | 12 | structured | 4 OPTIMAL | PASS (56) | 2.20 |
| 9 | 4 | [1, 2, 3, 4, 5, 6, 7, 8, 11] | 15 | structured | 4 OPTIMAL | PASS (126) | 2.33 |
| 10 | 4 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 15] | 18 | anneal-structured-seed | 4 OPTIMAL | PASS (252) | 2.46 |
| 11 | 5 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13] | 24 | structured | 5 OPTIMAL | PASS (462) | 2.56 |
| 12 | 5 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15] | 29 | structured | 5 OPTIMAL | PASS (924) | 2.67 |
| 13 | 5 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19] | 33 | fine-sweep-core+outer+endpoint | 5 OPTIMAL | PASS (1716) | 2.76 |
| 14 | 5 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21] | 39 | structured | 5 OPTIMAL | PASS (3003) | 2.84 |
| 15 | 5 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 30] | 38 | fine-sweep-core+outer+endpoint | 5 OPTIMAL | PASS (5005) | 2.92 |
| 16 | 6 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23] | 53 | polish-1swap-best | 6 OPTIMAL | PASS (11440) | 3.00 |
| 17 | 6 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25] | 60 | structured | 6 OPTIMAL | PASS (19448) | 3.07 |
| 18 | 6 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 27] | 68 | structured | 6 OPTIMAL | PASS (31824) | 3.14 |
| 19 | 6 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 38] | 63 | fine-sweep-core+outer+endpoint | 6 OPTIMAL | PASS (50388) | 3.20 |
| 20 | 6 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 38] | 75 | fine-sweep-core+outer+endpoint | 6 OPTIMAL | PASS (77520) | 3.26 |
| 21 | 6 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42] | 81 | anneal-structured-seed | 6 OPTIMAL | PASS (116280) | 3.32 |
| 22 | 7 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 33] | 105 | fine-sweep-core+outer+endpoint | 7 OPTIMAL | PASS (319770) | 3.37 |
| 23 | 7 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 38] | 103 | anneal-structured-seed | 7 OPTIMAL | PASS (490314) | 3.42 |
| 24 | 7 | [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 46] | 109 | anneal-structured-seed | 7 OPTIMAL | PASS (735471) | 3.47 |

Reading: SYM32 minima = repo g(n) (globally optimal, §1). POS64 minima are
strictly larger at every n (gap over SYM is +1 or +2 throughout: +1 at
n=8,9,10,14,15; +2 elsewhere). Thresholds: SYM jumps at n=14,22; POS-found
jumps at n=11,16,22. Against (log n)^{14/13} (2.20 at n=8 → 3.47 at n=24):
SYM M exceeds the bare scale by ≈1–1.5 and POS by more — at these n the
scale (with its hidden constant and (loglog)^{−22/13} factor in the repo's
1/13 lower bound) says nothing; we record the numbers only.

Baselines (exact α, explore.py): positive interval [1..n] M=5,7,9,11,13
(n=8,13,16,21,24); symmetric interval M=3,4,6 (n=9,13,21); random hosts in
universe: median M≈9–14. Best hosts beat intervals by −3..−6 (POS far
endpoint / SYM outer points+holes are doing real work).

## 4. Task 2 — structure mining

Metrics on primitive best hosts (`analyze.py` → structure_analysis.json;
Fourier = indicator in ℤ₁₂₇, M=127 prime >65-wide range; digit-product =
base-2..5 digit-Cartesian test). Hypothesis tallies over the 34 best hosts:

| hypothesis | SYM | POS | verdict |
|---|---|---|---|
| H1 runs ≤3 (few integer intervals) | 16/17 | 11/17 | supported for *found* hosts; NOT necessary — repo known hosts with same M have up to 19 runs (n=23) |
| H2 symmetric (A=−A) | 8/17 (≥0.9 sym-frac: 12/17) | 0/17 (by def.) | SYM optima are near-symmetric, often exactly; asymmetry in even-n hosts is one-sided truncation/endpoint |
| H3 interval core ≥ n/2 | 17/17 | 17/17 | **holds for all found hosts** |
| H4 few APs (diff-2 runs ≤4) | 16/17 | 17/17 | holds (core = AP diff1; POS outer = AP diff2) |
| H5 Sidon-like (collision <0.1) | 0/17 | 0/17 | **refuted**: collision 0.47–0.80, energy/n³≈0.13–0.18 — optima are anti-Sidon |
| H6 large Fourier spectrum D₀.₂₅≥20 | 3/17 | 7/17 | **refuted as mechanism**: best-host D₀.₂₅=9–25 ≈ interval baselines (9–15), ≪ random medians (15–53); top-5 frequencies carry 44–55% of power |
| H7 digit-product/grid | 4/17* | 0/17 | *only trivial interval cases ([−4,4] base3 etc.); no genuine product structure in non-interval hosts |

Patterns (primitive forms in §3 tables):
- **SYM:** centred interval core [−c,c′] (c≈5–10) with (i) pure intervals
  for n=9,11,14,15; (ii) ±hole just outside core + ±endpoint (n=13:
  [−7,−5..5,7]; n=17,19,23 analogous); (iii) one-sided far point
  (n=18: +11; n=22: −13,+11; n=24: −15,+13; n=20 anneal-found asymmetric).
  0∈A always. This is the repo A21/A31 core+shells pattern at small scale,
  rediscovered by sweep (n=21 primitive = exactly A21).
- **POS:** [1..c] core, then either a single far endpoint
  (n=8–14,16–18,22: L≈n+1…1.6n) or evens c+2,c+4,… plus far endpoint
  L≈38–46 (n=19–21,23,24; n=15: evens to 18 + L=30). The endpoint is not
  decorative: L has many pair representations in A (e.g. POS n=21,
  L=42=16+26=18+24=20+22), forming a matching of conflicts among outer
  elements. Fine-sweep lesson: endpoint value must be tuned exactly —
  coarse grids (…,40,44,48,…) miss the optimum by 1.
- **Bias caveat:** search families were core-based, so "few runs / long
  core" is partly by construction. Counterweight: unseeded annealing
  independently reached M=g(n) (SYM) at n=13,24 and M=5 at n=21, and its
  hosts are of the same core+outer shape; repo known hosts at the same M
  include many-run examples, so few-runs is sufficient, not necessary.

## 5. Task 3 — midpoint chains (construction §1)

Protocol: F₀ = primitive best host (n=13,21,24, both universes) + interval
baselines [1..13], [−6..6]; |F_{i+1}|=ceil(|F_i|/3); F_{i+1} chosen per step
by best-of-baselines + CP-SAT improvement attempts (all-clause ≤260k
clauses else CEGIS-lazy, incumbent hints); a_i = exact α(G(F_i,F_{i+1}))
for the chosen Y; terminal |F_last| included in K. Per-step optimality
status recorded per step (OPTIMAL_PER_STEP vs UNKNOWN_OPTIMALITY_…);
chains are per-step-greedy, **not** globally optimal. Baselines per step:
top-multiplicity Y and 20 seeded uniform Y (exact α each) in chains.json.

| chain (F₀) | a₀ (m, pool) | a₁ | a₂ | terminal | K | log²(2D) proxy* |
|---|---|---|---|---|---|---|
| SYM32 n=13 | 5 (5, 25) ✓ | 3 ✓ | 1 ✓ | 1 | **10** | 11.1 |
| SYM32 n=21 | 6 (7, 49) ✓ | 3 ✓ | 2 ✓ | 1 | **12** | 16.8 |
| SYM32 n=24 | 9 (8, 50) ? | 4 ✓ | 2 ✓ | 1 | **16** | 16.2 |
| POS64 n=13 | 5 (5, 29) ✓ | 3 ✓ | 1 ✓ | 1 | **10** | 12.8 |
| POS64 n=21 | 7 (7, 59) ✓ | 4 ✓ | 2 ✓ | 1 | **14** | 19.4 |
| POS64 n=24 | 10 (8, 67) ? | 4 ✓ | 2 ✓ | 1 | **17** | 20.3 |
| interval [1..13] | 4 (5, 23) ✓ | 3 ✓ | 1 ✓ | 1 | **9** | 10.1 |
| interval [−6..6] | 4 (5, 23) ✓ | 3 ✓ | 1 ✓ | 1 | **9** | 10.1 |

✓ = OPTIMAL_PER_STEP (CP-SAT INFEASIBLE at aᵢ−1, see chains.json
`decisions`). ? = UNKNOWN_OPTIMALITY_HEURISTIC_Y (n=24 first steps: best
baseline Y, α exact for that Y; CP-SAT CEGIS neither improved nor proved
optimality in 45s). *D = diameter of F₀; proxy only.

Baselines at step 0 show per-step optimisation matters: top-multiplicity
Y gives a₀=6,9,10 (SYM13/21/24) and 6,14,16 (POS13/21/24); uniform-random
Y (20 trials) medians 6,10,10 / 7,11,12 — both strictly worse than the
chosen Y in every chain. At n=13, intervals (a₀=4, K=9) beat both
sum-extremal hosts (a₀=5, K=10): the host minimising M(·) (sum form) is
not the host minimising midpoint-chain cost — different graphs (§1).

Honest limits: |F₀|≤24, chain length ≤4 non-terminal steps. K vs log²
proxies are printed in results/tables.md and are **meaningless
asymptotically** (labelled sanity/mechanism only, per instructions).
Mechanism notes: (i) a₀ dominates K (first midpoint layer from a dense
host is already expensive: choosing only ⌈n/3⌉ midpoints leaves large
independent sets); (ii) at n=13 the plain intervals chain *cheaper*
(K=9) than the sum-extremal hosts (K=10) — sum-extremal and
midpoint-chain-extremal starting sets are different objects.

## 6. Exact bounded-universe decisions

All-clause CP-SAT (one clause per (k+1)-subset of U) and CEGIS-lazy,
8 workers, seed 1 (`exact_decisions.py`, results/exact_decisions.json):

| universe U | n | k | status | host (α verified) | time |
|---|---|---|---|---|---|
| SYM16 [−16,16] | 13 | 3 | OPTIMAL (SAT) | [−9,−5..5,7,8] (3) | 1.1s, 40,920 clauses |
| SYM16 [−16,16] | 13 | 2 | **INFEASIBLE** | — | 0.1s, 5,456 clauses |
| SYM16 [−16,16] | 21 | 4 | OPTIMAL (SAT) | [−15,−9..9,15] = A21 (4) | 7.8s, 237,336 clauses |
| SYM16 [−16,16] | 21 | 3 | **INFEASIBLE** | — | 1.4s, 40,920 clauses |
| POS32 [1,32] | 13 | 4 | **INFEASIBLE** | — | 9.7s, 201,376 clauses |
| POS32 [1,32] | 13 | 5 | OPTIMAL (SAT) | [1,2,3,5,6,7,8,9,10,11,14,15,25] (5) | 24.5s, 906,192 clauses |
| POS64 [1,64] CEGIS | 13 | 4 | TIMEOUT_TOTAL (60s) | — inconclusive | — |
| POS64 [1,64] CEGIS | 21 | 6 | SAT | incumbent POS host rediscovered (6) — no new info | — |
| POS64 [1,64] CEGIS | 24 | 6 | TIMEOUT_TOTAL (90s) | — inconclusive | — |
| POS64 [1,64] CEGIS (supplementary, hinted) | 21 | 5 | TIMEOUT_TOTAL (120s, 140 iters, 26,603 clauses; best candidate α=6) | — inconclusive | 120.5s |

Conclusions (bounded universes only): min M over [−16,16] is exactly 3
(n=13) and exactly 4 (n=21); min M over [1,32] at n=13 is exactly 5.
For POS64, optimality of our best values (5 at n=13, 7 at n=24) is
**not** proved — CEGIS timed out at k=M−1, which is inconclusive, not a
refutation. POS64 minima could be one less than found.

All-clause/CEGIS INFEASIBLE results are proofs **within the stated bounded
universe only**. NOT_SOLVED = inconclusive.

## 7. Verification & reproducibility

- CP-SAT α for all 34 best hosts: **OPTIMAL and agreeing with B&B, 34/34**
  (results/cpsat_alpha_check.json).
- Brute force (`verify.py`): for each host, witness B (size M, pairwise
  checked) + enumeration of ALL (M+1)-subsets confirming a conflicting
  pair in each (n≤20 hosts included; counts/timings in
  results/verification.json). Chain steps re-verified the same way in
  G(F_i,F_{i+1}) with F_{i+1}⊆pool checked.
- Reproduce: commands in records/2026-12-15-track7-computational-01.md.
  Annealing is wall-clock-budgeted (eval counts vary); hosts/α are the
  claim and are certificate-verified without re-running search.
- Instances: instances/best_{SYM32,POS64}_n*.json (A as found, primitive_A,
  witness, edges, per-file SHA-256); SHA256SUMS.txt regenerated last.

## 8. Does anything suggest a new construction family?

No new family. Two precise families are worth testing at larger n
(future work, not attempted here):

- **SYM(c,t,L)** (signed core+shells): A = [−c,c] ∪ {±(c+2j): 1≤j≤t} ∪ {±L},
  variants with ±hole at c+1 and one-sided truncations for even n.
  Known at (c,t,L)=(9,0,15),(10,4,30) from repo; our n≤24 primitives fit
  c≈5–10, t≤1 mostly. Test: exact/heuristic M(A) for c=12..60 (n up to
  ≈150), L tuned per c — does M grow like the repo g(n) corridor?
- **POS(c,E,L)** (positive analogue, this track's only semi-new object):
  A = [1..c] ∪ {even e: c<e≤E} ∪ {L}, L∈[E+1,64+] maximising pair
  representations (fine endpoint tuning essential). At n≤24 it gives
  M=5–7 where SYM gives 4–5. Test at larger n/c: does POS M(A) stay
  within O(1) of SYM, or diverge (positive-restriction penalty)?
  A divergence would make the bounded-positive small-n gap structural,
  not a search artefact; convergence would suggest POS64 search simply
  hasn't found the right endpoints/scales yet.
- **Asymmetric SYM truncations** (n=18,20,22,24 best hosts): centred core
  [−c,c′] with c≠c′ plus 1–2 one-sided far points. Test whether balanced
  vs truncated cores differ systematically at n=30–60.

Explicitly not claimed: any refutation/support of (log n)^{14/13} scale,
any asymptotic family, any POS64 optimality beyond §6 proofs.

## 9. Limits, failures, stopping reasons

- Bounded universes only; SYM32 optimality inherits repo proofs, POS64
  optimality mostly open (§6). Larger ranges (SYM64/POS256) unexplored —
  POS fine sweep already shows endpoint/range tuning matters at n≤24.
- Search bias toward core families (§4 caveat); CEGIS-as-finder failed
  (recorded, scripts/cegis.py). Annealing eval counts are timing-dependent.
- Fourier diagnostic depends on embedding ℤ₁₂₇; digit-product test is
  limited to bases 2–5 (trivial interval positives only).
- Chains: per-step greedy, UNKNOWN-optimality steps where CP-SAT timed
  out; K is exact for the chosen chain only.
- INDEX.md registration left to coordinator (scope: this directory only).

## Files

Scripts: core.py, heuristic.py, run_search.py, fine_sweep.py,
pos_phase3.py, normalize_instances.py, cpsat_check.py, analyze.py,
chains.py, cegis.py, exact_decisions.py, verify.py, make_tables.py,
make_hashes.py, explore.py, test_heuristic.py (exploratory, kept).
Results: search_results.json, fine_sweep.json, pos_phase3.json,
cpsat_alpha_check.json, structure_analysis.json, chains.json,
exact_decisions.json, verification.json, tables.md, run_search.log.
Experiments: records/2026-12-15-track7-computational-01.md, -02.md.
