# Round 2 Track R2-E — computational discovery at n = 25..64 (scale-up beyond Track 7)

Date: 2026-12-15. Working folder: `experiments/next-2026-12-15/round2-computational/`
only (Track 7 files were copied, never edited). No Lean builds. All runs
time-boxed; timings logged per stage below (≈37 min total solver/search time).

Labels: **[EXACT-finite]** = exact α/M for the specific finite host(s) named
(independently rechecked, §6); **[NUMERICAL]** = heuristic search result
(best-found upper bound on a restricted minimum — *not* a proof that no better
host exists in that universe, except where a CEGIS INFEASIBLE is recorded —
none occurred); **[KNOWN]** = value taken from the repo file
`data/verified_1_100.txt` (host achievement re-verified here for n≤64;
minimality is that file's claim and was not re-proved here).

## 0. Definitions (exact, never conflated)

- **Sum form (Tasks 1–2, 4).** For finite `A ⊂ ℤ`, `M(A) = α(G_A)` where `G_A`
  has vertices `A` and an edge between *distinct* `x,y ∈ A` iff `x+y ∈ A`.
  `g(n) = min_A M(A)` over all hosts `A` with `|A|=n`. Universes:
  `POS_N = [1..N]`, `SYM_S = [-S..S]` (width `2S+1`), for
  `N ∈ {32,48,64,96,128}`, `S ∈ {16,24,32,48,64}`; plus `UNRESTRICTED`
  (repo verified hosts as-is, any range). Restricted values below are
  best-found in that universe. (`M` is invariant under dilation `A→cA`, `c≠0`,
  but not under translation.)
- **Midpoint/chain form (Task 3, construction STATUS §1).**
  `G(X,Y)` joins distinct `x,x'∈X` iff `(x+x')/2 ∈ Y`; `a(X,Y)=α(G(X,Y))`.
  Chain `F_0,…,F_{L-1},F_L=∅`, `F_{i+1}` ⊆ distinct-pair midpoints of `F_i`,
  `K = Σ_{i<L} a_i` including the compulsory terminal cost `a_{L-1}=|F_{L-1}|`.
  This is a *different graph* from `G_A` above (related by `A→2A` scaling);
  the two are never identified in this report.

## 1. Headline verdict

**No new family beating the known `g(n)` values was found, and no host family
with a demonstrated chain-scaling advantage was found.** What the scale-up
does establish (finite, exact for the named hosts):

1. **[EXACT-finite]** The unrestricted thresholds `g = 5 (n=25–31), 6 (32–43),
   7 (44–59), 8 (60–64)` **[KNOWN]** are achieved by explicit hosts re-evaluated
   exactly here (instances in `instances/best_UNRESTRICTED_*`), extending
   Track 7's `3/4/5` pattern at `n≤24` by two more thresholds in the same
   core+shells+endpoint shape.
2. **[NUMERICAL]** In *symmetric width* `2S+1 ≳ 2n`, best-found hosts track the
   unrestricted values (SYM64 matches `g` for 35/40 values of n=25..64;
   SYM48 for 25/40), then diverge when the endpoint `L≈2n–5n` no longer fits.
   In *positive* universes hosts never track `g`: POS128 best-found follows
   the exact staircase `M ≈ 2.87 + n/6` (max deviation 0.44 over n=25..64;
   increments every 6 values of n). Positivity, not width, is the binding
   restriction at these sizes.
3. **[EXACT-finite / NUMERICAL]** Extremal hosts are **low-D, few-block**:
   `D_unif ≈ 1.57–1.92` (SYM64) vs interval `1.499` and random-in-universe
   `≈3.0–5.5`; Fourier large spectrum `D_{0.25} ≤ 17` (SYM64/POS128).
   They are unions of a solid interval core (≥ n/2 points in 37/40 SYM64
   cases) plus an even/step shell and a far endpoint pair — *not* intermediate-D
   or Sidon-like sets (pair-sum collision fraction ≥ 0.1 in all cases).
4. **[EXACT-finite]** For midpoint chains, the min-`M` hosts above do **not**
   beat interval hosts of the same size (e.g. n=64: greedy-hitting
   `K=37` (SYM64 best) vs `K=39/38` (SYM interval greedy/uniform); n=48:
   `K=30` vs interval `K=29`). Greedy hitting improves `K` by 15–25% over
   single uniform samples at the *same* `F_0` (exact α_i) — a constant-factor
   finite effect of the same size construction STATUS §4.6 reported, worth
   at most ~1 step. Random hosts are worse (`K≈39–45` at n=48 uniform).
   **No cheap-step family is claimed**; every `a_i` quoted is exact for the
   explicit finite chain (CP-SAT/B&B certificates rechecked in §6), and
   per-step-optimal references at small steps are within 1–2 of greedy.

Theory-attention candidate (precise, finite): the **endpoint mechanism at
width ≈ 2n** — SYM64 loses one threshold only at n=56–59 and 64, and the
6 targeted CEGIS attempts to close the remaining gaps all timed out
(inconclusive). The open finite questions worth a theory/CP-SAT follow-up are
exactly those six decision problems (§5), not a new asymptotic family.

## 2. Task 1 — larger extremal search (n = 25..64)

Method per (universe, n), in order:
**(A) Structured sweep** (`scripts/run_search2.py`, deterministic):
intervals (all placements), APs step 2,3,4, core+shells+endpoint(s)
(POS: `[1..c] ∪ {c+si} ∪ {L}` (+`L+2`); SYM: `[-c..c]` ± shells, endpoint
pair `±L`/single `±L`, `±d` holes), two-block hosts, and affine images
(scale 1,2,3 and all fitting shifts) of repo verified hosts. Candidate totals
per universe 23k–117k.
**(B) Screened-exact evaluation** (`scripts/alpha_fast.py`): greedy MIS lower
bound `lb` + complement-colouring upper bound `ub` for every candidate;
`lb=ub` is exact; candidates with `lb >` current best are discarded (valid:
`α ≥ lb`); the rest get capped exact B&B (independent implementation),
CP-SAT fallback on cap-exceed. **Unresolved sweep candidates: 0 in all
universes.** (Discarding is exact-safe for the *minimum α*; tie-breaking by
edges is exact among evaluated candidates.)
**(C) Greedy deletion descent + 1-deletion closure**
(`scripts/descent_closure.py`): from sweep-best maxima and repo hosts
(n=65, 70, 100, and verified hosts fitting SYM32/48/64), repeatedly delete the
element minimising exact `(α, −edges)`; then closure over all 1-deletions of
the pool {best + top-5 + descent hosts} until no improvement (4 passes,
230 improvement records). This fixed the sweep's non-monotonicity (families
not closed under deletion) — after closure all series are non-decreasing in n,
as restricted optima must be (deletion argument).
**(D) Annealing + exhaustive 1-swap polish** (`scripts/anneal2.py`, 19 targeted
cases, seeds fixed): improved only SYM64 n=64 (12→10) and SYM48 n=64 (12→10),
plus two tie-by-edges improvements. All other cases: no improvement
(approx. 5k–50k exact-scored evaluations per case).
**(E) CEGIS v3 decisions** (`scripts/cegis3.py`, `cegis_cases.py`): see §5 —
all six targeted attempts timed out inconclusively.

Sweep wall-times (generation+evaluation, logged): POS32 0.3s, POS48 7.3s,
SYM16+SYM24+SYM48 49.2s, SYM32 12.3s, POS64 29.6s, POS96 64.1s, SYM64 71.5s,
POS128 90.2s. Descent+closure 642s (of which descent from the n=100 repo host
260s). Annealing 503s. CEGIS cases 636s.

### Table A — best-found M(A) per n (exact α of the host; see `results/tables.md` Table A2 for full host / method / time per cell, and `instances/` for host files)

| n | g [KNOWN] | UNRESTRICTED | SYM64 | SYM48 | SYM32 | POS128 | POS96 | POS64 |
|---|---|---|---|---|---|---|---|---|
| 25–27 | 5 | 5 | 5 | 5 | 5 | 7 | 7 | 7 |
| 28–31 | 5 | 5 | 5 | 5 | 5 | 8 | 8 | 8 |
| 32 | 6 | 6 | 6 | 6 | 6 | 8 | 8 | 8 |
| 33 | 6 | 6 | 6 | 6 | 6 | 8 | 8 | 9 |
| 34–37 | 6 | 6 | 6 | 6 | 6 | 9 | 9 | 10–11 |
| 38–39 | 6 | 6 | 6 | 6 | 7 | 9 | 9 | 11–12 |
| 40–43 | 6 | 6 | 6 | 6 | 7 | 10 | 10 | 12–13 |
| 44–45 | 7 | 7 | 7 | 7 | 8 | 10 | 10 | 14 |
| 46–49 | 7 | 7 | 7 | 7 | 9 | 11 | 11–12 | 15–18 |
| 50–51 | 7 | 7 | 7 | 8 | 10 | 11 | 12–13 | 19–20 |
| 52–55 | 7 | 7 | 7 | 8 | 11–12 | 12 | 14–15 | 21–24 |
| 56–57 | 7 | 7 | 8 | 9 | 13 | 12 | 15 | 25–26 |
| 58–59 | 7 | 7 | 8 | 9 | 14 | 13 | 16 | 27–28 |
| 60–61 | 8 | 8 | 8 | 9 | 15 | 13 | 17 | 29–30 |
| 62–63 | 8 | 8 | 8 | 10 | 16 | 13 | 17–18 | 31–32 |
| 64 | 8 | 8 | 10 | 10 | 17 | 14 | 18 | 33 |

(Ranges compressed; the full per-n table is in `results/tables.md` Table A.
SYM24/SYM16/POS48/POS32 series are likewise in Table A2: first divergence from
`g` at n=30 (SYM24), 26 (SYM16), and from n=25 for every POS universe.)

### Representative exact host definitions [EXACT-finite, rechecked §6]

- `UNRESTRICTED n=32, M=6` (repo `glued_sh_31+7_M5`):
  `[-30,-18,-16,-14,-12,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,18,30]`
  — even shell `±{10,12,14,16,18}`, core `[-12..12]`, endpoints `±30`.
- `UNRESTRICTED n=44, M=7` (repo `glued_sh_43+7_M7`):
  `[-42,-26,-24,-22,-20,-18,-16,-14,-13,…,-1,0,1,…,13,14,15,16,18,20,22,24,26,42]`
  — core `[-16..16]`, even shell to `±26`, endpoints `±42` (full list in instance file).
- `SYM64 n=44, M=7`: `[-33,-21,-20,…,-11,-9,…,-1,0,1,…,11,12,…,21,33]`
  (core `[-21..21]` with `±10` hole, endpoint pair `±33`; fits in `[-64,64]`).
- `POS128 n=48, M=11` (the staircase family):
  `[1..31] ∪ {34,36,…,62} ∪ {94}` — core interval, even tail, single endpoint
  `94 = 32+62` (representable-sum endpoint creating core edges).
  General POS128 best-found shape: `[1..c] ∪ {evens} ∪ {L}`, `L` a pair-sum of
  core/tail elements; `M = ⌊(n−25)/6⌋` steps of width 6 in n (7 at 25–27, 8 at
  28–33, 9 at 34–39, 10 at 40–45, 11 at 46–51, 12 at 52–57, 13 at 58–63, 14 at 64).

### Pattern analysis vs `(log n)^{14/13}` — honest limits

`[KNOWN]` thresholds (first n with given g): `3@8, 4@14, 5@22, 6@32, 7@44,
8@60, 9@78, 10@98`. Gaps between thresholds grow: 6, 8, 10, 12, 16, 18, 20;
ratios `n_{k+1}/n_k` fall: 1.75, 1.57, 1.45, 1.38, 1.36, 1.30, 1.26.
Local exponents `p_k = ln(g2/g1)/ln(ln n2/ln n1)` *rise* over this range:
1.21, 1.41, 1.59, 1.75, 1.70, 1.90, 2.06; overall fits `g3→g8: p=1.45`,
`g4→g10: p=1.66`. Equivalently `g/(ln n)^{14/13}` drifts upward
1.36 (n=8) → 1.94 (n=98).

**Interpretation (deliberately weak):** at `ln n ∈ [2, 4.6]` a pure
`(log n)^p` fit is dominated by constants and discreteness; the rising local
exponent neither confirms nor refutes the asymptotic `(log n)^{14/13}`
lower-bound shape (which carries unknown constants and `(loglog)` factors),
and the bounded-universe series (POS128 linear; SYM-width divergence) show
that *ambient restrictions*, not the unrestricted growth, dominate at these
sizes. The only defensible pattern statement is: thresholds continue the
Track-7 spacing widening, with no sign of the spacing collapsing (which would
be needed for growth slower than any fixed power of log n to show up here) —
and no basis for extrapolating an exponent. `scripts/analysis2.py`,
`results/pattern_analysis.json`.

Bounded-width divergence (first n where best-found exceeds `[KNOWN]` g):
SYM16 (width 33) n=26; SYM24 (49) n=30; SYM32 (65) n=38; SYM48 (97) n=50;
SYM64 (129) n=56 (re-matching at 60–63, diverging again at 64: 10 vs 8).
Width/n at divergence grows (1.27 → 2.30), i.e. the needed endpoint range
grows superlinearly in n at these sizes — consistent with repo hosts whose
diameter/n ratio grows (n=64 repo host diameter 336).

## 3. Task 2 — structure mining at larger n

(`scripts/structure2.py`, `results/structure2.json`, `results/tables.md` Table C.)

- **Blocks.** SYM64 bests: runs ≤3 in 10/40 cases, ≤5 in 12/40; but the
  even-shell hosts have many integer runs (e.g. 30 runs at n=30, all singletons
  — an even AP) while having `ap_runs_d2 ≤ 4` in 33/40 cases. So the right
  decomposition is **few APs (d=1 core + d=2 shell), not few intervals**:
  longest interval core ≥ n/2 in 37/40 SYM64 cases; POS128: core `[1..c]`
  (≥n/2 in 40/40) + d=2 tail (`ap_runs_d2 ≤ 4` in 40/40, runs ≤5 in 0/40).
  Unrestricted (repo/descent) hosts: symmetric fraction ≥0.9 in 35/40,
  `ap_runs_d2 ≤ 4` only 13/40 (multi-scale glued patterns have steps 2–3 shells).
- **Fourier.** On `Z_M` (M prime > 2·diameter+11, no wraparound):
  SYM64/POS128 bests have `D_{0.25} ≤ 17` and `D_{0.25} ≥ 20` in 0/40 (SYM64)
  resp. 2/40 (POS128) cases — *small* large-spectrum, like intervals
  (`D_{0.25}=5–9` at matched n), unlike random hosts at small n
  (`D_{0.25}` median 79 at n=25 in SYM64, falling to 9 at n=64 as density
  grows). Unrestricted scaled patterns have larger spectra (≥20 in 17/40) —
  an artefact of dilation/multi-scale shells, not of the SYM64 bounded hosts.
- **D and W.** With `D_unif = (Σ_{unif} p²)/E(unif) = n³/Σ_s r(s)²` exact:
  intervals `D_unif = 1.499` (n=25..64); SYM64 bests `1.575–1.921`;
  POS128 bests `1.878–2.053`; unrestricted `1.628–2.678`; random medians
  `3.0–5.5`. **Extremal hosts have D close to the interval value — low-D, not
  intermediate-D.** Optimised-p values are larger (`D_opt` float: 2.6–6.5;
  heuristic label per phase2). Bracketed `W` (SLSQP candidate + exact rational
  dual bracket, width <0.4% in all selected cases): e.g. UNRESTRICTED n=64
  `W∈[262.6,263.6]` (`W/n≈4.1`, `|F+F|=313`); SYM64 n=64 `W∈[151.7,152.0]`;
  POS128 n=64 `W∈[165.3,165.6]`; interval n=64 `W∈[110.5,110.6]`.
  So `W` tracks `|F+F|` (all these hosts have `|F+F| ≈ 3–5n`), and `D` does not
  discriminate the extremal hosts from intervals — the discriminating feature
  is the *endpoint + parity-shell* edge structure, not energy/spectrum.

## 4. Task 3 — midpoint chains to completion

(`scripts/chains2.py`, `results/chains2.json`, `results/tables.md` Table B.
Protocol: `m=ceil(|F|/3)`; strategies uniform / uniform-best-of-20 (selection
labelled) / top-multiplicity / greedy-hitting; α_i exact by
greedy+colouring / capped B&B / CP-SAT as labelled per step; terminal cost
included. 40 of 41 chains are fully exact; the exception is the
different-size reference `F0=[1..337]` whose first steps are feasible-lb
(`K_lb=130`, labelled).)

Selected exact results (steps = `(a_0,a_1,…,terminal)`):

| F₀ | strategy | K | steps |
|---|---|---|---|
| SYM64 best n=64 | greedy | **37** | 20,10,4,2,+1 |
| SYM64 best n=64 | uniform | 45 | 22,14,6,2,+1 |
| SYM-interval n=64 | greedy / uniform | 39 / 38 | 24,8,4,2,+1 / 17,13,5,2,+1 |
| UNRESTRICTED best n=64 | greedy | 38 | 22,9,4,2,+1 |
| SYM64 best n=48 | greedy | 30 | 17,7,4,1,+1 |
| SYM-interval n=48 | greedy | 29 | 18,6,3,1,+1 |
| POS128 best n=48 | greedy | 29 | 16,7,4,1,+1 |
| POS128 best n=48 | topm | 45 | **32**,7,4,1,+1 (slab failure at step 0) |
| SYM64 best n=32 | greedy | 23 | 12,6,3,1,+1 |
| POS-interval n=32 | greedy | 23 | 13,5,3,1,+1 |
| random SYM64 n=48 (5 trials) | uniform | 39–45 (median 42) | — |
| random POS128 n=48 (5 trials) | uniform | 39–41 (median 40) | — |

Reading: (i) min-`M` hosts give **no** chain advantage over intervals at the
same `|F_0|` (differences ≤2 in K, both directions); (ii) greedy hitting beats
single uniform samples by 15–25% in K at fixed F₀ — finite constant-factor,
consistent with construction STATUS §4.6 ("worth ≤≈1 step"), and per-step
optimal-Y references at small steps (`|F|≤21`, decision CNF) are within 1–2
of greedy's α_i (e.g. SYM64-n48 chain step 1: greedy 7 vs optimal 5, topm 8);
(iii) top-multiplicity selection reproduces the proved slab failure
(POS128 n=48 step 0: α=32 vs uniform 17). **No family here demonstrates
`K` beating the random-thinning baseline in scaling** — at n≤64 there is no
scaling to measure, and the honest finite statement is (i)–(iii). Any future
"cheap step" claim for a *family* would need an α upper-bound proof (hitting
argument) uniform in the family; the finite exact α_i above are certificates
for the named chains only.

## 5. Solver gaps (honest)

CEGIS v3 targeted decisions (`results/cegis_cases.json`): **all TIMEOUT,
inconclusive** — timeout is not a refutation and no INFEASIBLE (bounded-universe
minimality proof) was obtained:

| universe | n | k | sym-restricted | status | best α seen | iters/clauses | time |
|---|---|---|---|---|---|---|---|
| SYM64 | 64 | 9 | no | TIMEOUT | 10 | 216 / 16779 | 151s |
| SYM48 | 64 | 9 | no | TIMEOUT | 11 | 179 / 23475 | 121s |
| SYM48 | 60 | 8 | yes | TIMEOUT | 10 | 155 / 18534 | 90s |
| POS128 | 25 | 6 | no | TIMEOUT | 8 | 93 / 25704 | 91s |
| SYM32 | 44 | 7 | no | TIMEOUT | 8 | 316 / 11146 | 90s |
| SYM64 | 60 | 7 | yes | TIMEOUT | 8 | 133 / 22687 | 92s |

Other gaps: restricted-universe "best" values are upper bounds on restricted
optima (sweep families + descent + annealing may miss hosts; CEGIS did not
close any gap). The sweep's screened-exact discard rule is valid for finding
the minimum α *within the swept families*, with 0 unresolved candidates, but
the families themselves are heuristic. Descent from the n=100 repo host
(260s) was the single most expensive descent and produced no value below the
repo thresholds. One implementation caution inherited from Track 7: its
`core.exact_alpha_bb` was **not** used for headline values here (screened
alpha_fast + CP-SAT instead); it was used only in the early benchmark
(`scripts/bench_alpha.py`), where it agreed with CP-SAT on all tested hosts.

## 6. Task 4 — independent verification

`scripts/verify2.py` (imports only stdlib + OR-Tools; does not import
`core.py`/`alpha_fast.py`) re-derives the conflict graph from the definition
and checks, for **all 346 best hosts** (every universe × n with a best):
(1) witness field valid (size k, ⊆A, pairwise sums avoid A);
(2) fresh CP-SAT optimisation: **OPTIMAL and equal to claimed M in all 346**;
(3) fresh CP-SAT decision "∃ independent set of size ≥k+1": **INFEASIBLE in all 346**;
(4) plain backtracking exhaustion for n≤40: **161/161 proven** (0 capped).
All 41 chains rechecked step-by-step (Y ⊆ pool recomputed; α_i by fresh
CP-SAT; recorded witnesses valid): **all PASS** (`results/verification2.json`,
`ALL_PASS=true`). This verifies every M(A)/K number quoted above as exact
finite facts about the named hosts/chains. It does not verify minimality in
any universe (that would need the CEGIS INFEASIBLE outcomes of §5).

## 7. Reproducibility (workdir = this folder; Python 3.11.9, OR-Tools 9.15.6755)

```text
python scripts\run_search2.py --universes pos64,sym32,pos128,sym64,pos32,pos48,pos96,sym16,sym24,sym48
python scripts\descent_closure.py
python scripts\anneal2.py
python scripts\cegis_cases.py
python scripts\chains2.py
python scripts\structure2.py
python scripts\verify2.py
python scripts\analysis2.py
python scripts\make_tables2.py
```
Stages append/skip-if-done via partial-result files; `descent_closure.py`
overwrites `results/search_results2.json` bests + `instances/` (run order
matters: sweep → descent → anneal → CEGIS → verify). Seeds: sweep
deterministic (greedy screening seeded by crc32 of host); anneal seeds in
`anneal2.py:CASES`; CEGIS seeds in `cegis_cases.py:CASES`; chain RNG seeds in
`chains2.py:main`; structure random baselines seed 20261215.

## 8. Files

- `COMPUTATIONAL2.md` (this report); `results/tables.md` (full per-(U,n) tables
  with hosts, methods, times; chain/structure/CEGIS tables);
  `results/search_results2.json` (all sweep/descent/anneal bests + top-5s +
  per-n timings/unresolved counts); `results/descent_closure.json`,
  `results/anneal_results.json`, `results/cegis_cases.json`,
  `results/chains2.json`, `results/structure2.json`,
  `results/pattern_analysis.json`, `results/verification2.json`;
  logs `results/*.log`.
- `instances/best_<U>_n<NN>.json` (346 hosts; each: universe bounds, A, M,
  witness B, edges, method, SHA-256 of the record).
- `scripts/`: `core.py` (copied from Track 7, unmodified), `capacity.py`
  (copied from overnight phase2, unmodified), `alpha_fast.py`,
  `run_search2.py`, `descent_closure.py`, `anneal2.py`, `cegis2.py` (v1,
  superseded), `cegis3.py`, `cegis_cases.py`, `chains2.py`, `structure2.py`,
  `verify2.py`, `analysis2.py`, `make_tables2.py`, `bench_alpha.py`,
  `test_chains2.py`. `records/2026-12-15-round2-computational-01.md` is the
  template experiment record. `SHA256SUMS.txt` lists file hashes
  (regenerate with `scripts/make_hashes2.py` after any change; hashes in the
  shipped file are post-final).

## 9. What this does not show

No lower bound on `g(n)` was proved (except via the repo file's claim);
no restricted-universe optimum was proved except the finite exactness of the
named hosts; no asymptotic growth exponent is estimated from n≤64 (the
`(log n)^p` fits in §2 are diagnostics of the threshold sequence, labelled
as such); no chain-scaling advantage is claimed (§4). The six CEGIS timeouts
are the precise open finite problems bequeathed to a follow-up with longer
budgets or symmetry-exploiting formulations.
