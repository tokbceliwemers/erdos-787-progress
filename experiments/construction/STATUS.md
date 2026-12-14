# Construction track for Erdős #787 — status report

Date: 14 December 2026. Independent construction track (`CONSTRUCTION-TRACK.txt`).
Working folder: `787-asymptotic-next/construction/`. The frozen 1/13 release
was not modified. Nothing was pushed, published, or sent. No Lean work was
done in this track (per instructions: stop at a meaningful milestone).

Labels used throughout: **[PROVED]** = elementary proof in this file;
**[VERIFIED]** = finite computation checked by an independent method in the
code (pair enumeration, certificate re-verification, or CP-SAT optimality);
**[NUMERICAL]** = heuristic finite evidence (lower bounds on α from search,
fits, extrapolations). Nothing below is a proof about the growth of `g` in
general, and no asymptotic claim rests on finite runs alone.

## Verdict (TL;DR)

**No tested correlated family met either milestone.**

- *First milestone* (unbounded partial chains, factors in [1/4, 1/2],
  `a_i ≤ C log³(2N)`, length growing faster than `log log N`): not met by any
  family below. Every “correlated” rule tried is either worse than fresh
  uniform thinning at matched size/density, or better only by a constant
  factor ≤ ~2 at some steps (solver-greedy, weighted), worth at most about
  one extra step at fixed `p`. The scaling fit for the control (§5) predicts
  crossing of any `C log³` budget after `O(log log N)` steps.
- *Main milestone* (completed family with `log N / log²(2K) → ∞`, `K = Σ a_i`
  including the terminal cost): not met. For the uniform control the ratio
  computed from recorded lower bounds *decreases* with `N` (§5).

The failures are quantitative and mostly explicit: in each failing family we
exhibit a large independent set (a certificate, re-verified in §7), or prove
a lower bound for that family (gap/slab, residue, slice, subcube, Turán).
This does **not** prove that correlated chains cannot beat `log log N` in
general; it rules out / strongly disfavours the mechanisms tested here.

Best empirical performers, for the record:

- Fresh uniform thinning on `[N]` (the control) is the strongest simple rule.
  Stratified (low-discrepancy) sampling is indistinguishable from it.
- Solver-greedy (adaptive hitting of found independent sets) improves
  `α_lb` by ~1.5–2× at steps 2–3 on interval sources, 3× at a single Cantor
  step, but the improvement is a constant factor at fixed density `p`
  (worth ≤ ~1 step in the §5 fit, where α grows as `p^−0.57`); it also
  suffers false successes from its internal heuristic (§4.6).
- Popularity weighting (`γ=1,2`) is worse at step 0 (edge slabs) and only
  modestly better in later-step lower bounds, which a CP-SAT calibration
  warns may be heuristic underestimates (§3).

## 1. Model audit (definitions as tested)

For `X, Y ⊂ ℝ` finite, `G(X,Y)` joins distinct `x,x' ∈ X` iff
`(x+x')/2 ∈ Y`; `a(X,Y) = α(G(X,Y))`. A chain is
`F_0, …, F_{L-1}, F_L = ∅` with each `F_{i+1}` a subset of the
*distinct-pair* midpoints of `F_i`. Costs: `a_i = a(F_i, F_{i+1})`,
`K = Σ_{i<L} a_i`. The last term is compulsory:
`a_{L-1} = |F_{L-1}|` (target empty). We never treated an unfinished
terminal layer as free: every run continues until `|F_i| < 10`, and the
`K` figures in §5 sum the recorded `a_i` lower bounds over *all* recorded
steps (remaining tiny steps only add non-negative cost). [Model per
`MIDPOINT-RESEARCH-NOTE.md` §1; realization of a chain by hosts
`(2^i, 2^i x)` is quoted there and was not re-proved here.]

Code representation (exact, no floats for sets): at step `i`, `F_i` is stored
as scaled integers `X = {x·2^i}`. Pair midpoints at the next level are
exactly the distinct pair sums `X+X'` (`x≠x'`), stored with denominator
`2^{i+1}`. “Integer pool” = sums divisible by `2^{i+1}` (midpoint an integer
in original units); “full pool” = all pair sums. Every `Y` selected was
checked to be a subset of the actual distinct-pair pool
(`verify_instances.py`, §7). Multiplicities `rep(z)` = number of unordered
distinct pairs with midpoint `z`, computed by FFT convolution and
cross-checked against pair enumeration (`verify_instances.py`:
`fft_matches_pairs = true` on the two largest checked instances; small-case
tests in-session).

## 2. How α was measured — and its limits

`α_lb` = size of the largest independent set *found* by:

- randomized greedy maximal independent sets (20–30 trials), and
- targeted greedy restricted to windows (contiguous blocks in sorted order),
  residue classes modulo `s ∈ {2,…,32}`, and (product case) slices, parity
  classes/transversals, slabs, random sub-boxes.

A found set is an exact **[VERIFIED]** certificate that `α ≥ α_lb`
(re-checked pairwise). `α_lb` is only a lower bound.

Two rigorous upper-bound tools were also used, with opposite fortunes:

- *Clique cover* (partition into cliques of `G`; `α ≤` #parts): rigorous but
  loose. E.g. uniform `N=2000` step 0: `α_lb = 30`, cover bound `351`
  (`E_cover_uniform_N2000`); top rule step 0: `664 ≤ α ≤ 668` (tight because
  α is genuinely huge). So small `α_lb` alone never proves `a_i ≤ C log³`.
- *CP-SAT exact α* (OR-Tools; `exact_alpha.py`, needs `pip install ortools`)
  on small instances (§6 table). Optimal where stated **[VERIFIED]**;
  otherwise feasible value + bound after 180 s.

Calibration conclusion **[VERIFIED on those instances]**: heuristic `α_lb`
underestimates exact α by roughly 15–35% (17→20, 19→24, 42→51, 28→36,
124→133). All “apparent improvements later in a chain” must be read with
that bias in mind; all *failures* (large found independent sets) are
conservative — true α is larger.

## 3. Control reproduction (fresh uniform thinning)

Implementation: `F_0 = [N]`, each step `F_{i+1}` = uniform random subset of
the actual integer-midpoint pool of `F_i`, `|F_{i+1}| = round(|F_i|/3)`
(factor in [1/4,1/2]). This is the finite analogue of
`RANDOM-THINNING.md` §B (Bernoulli there, fixed-size here; same mechanism).
Full table: `results/summary_tables.md` §A. Key rows (`λ = log(2N₀)`,
natural log; `p` = density in `[N₀]`):

| N₀ | λ | step : (n, α_lb, d̄) |
|---|---|---|
| 8000 | 9.68 | 0:(8000,42,1337) 1:(2667,87,155) 2:(889,157,17) 3:(296,160,2.2) 4:(99,73,0.9) |
| 32000 | 11.07 | 0:(32000,48,5359) 1:(10667,113,599) 2:(3556,228,67) 3:(1185,334,8.3) 4:(395,248,1.4) |
| 128000 | 12.45 | 0:(128000,54,21361) 1:(42667,139,2366) 2:(14222,302,267) 3:(4741,550,30) 4:(1580,684,3.6) |

Mechanism reproduced: average degree collapses by ~`p` per step
(empirically `d̄ ≈ np/6`, the factor 1/2 being parity for integer midpoints),
and `α_lb` climbs (then saturates at `n` when the graph empties). This is
exactly the obstruction of `RANDOM-THINNING.md` §C: for a random source of
density `p`, every midpoint has multiplicity ≈ `Np²`, so
`α ≥ n/(d̄+1) ≳ 1/p`, which exceeds `Cλ³` once `p ≪ λ⁻³`. Ratio 0.49 instead
of 1/3 (`B_uniform_r49_N8000`: α = 26,51,80,121,141,…) only reparametrises
steps at fixed `p`; it does not change the `p`-scaling.

Caveat on regime: our largest run has `λ ≤ 12.45`, and
`λ⁶ ≈ 3.7·10⁶ > N₀ = 128000`. So we never reach the asymptotic regime
`p ~ λ⁻³` with `n = Np ≫ λ³` (that needs `N ≫ λ⁶`). The verdict for the
control therefore rests on the measured `α(λ,p)` scaling (§5) plus the
proved `RANDOM-THINNING.md` §C mechanism, not on observing the crossing
directly. [NUMERICAL + quoted proof-mechanism]

## 4. Families tested

All 1-D runs: `N₀ = 8000`, seed 11, ratio 1/3, integer pool unless stated;
`λ² = 93.7`, `λ³ = 907` at this size. `α_lb` steps 0–3
(full tables in `results/summary_tables.md` §B):

| rule | step0 | step1 | step2 | step3 |
|---|---|---|---|---|
| uniform (control) | 42 | 87 | 157 | 160 |
| weighted `rep¹` | 127 | 148 | 114 | 96 |
| weighted `rep²` | 336 | 226 | 124 | 63 |
| top-m reps | 2668 | 887 | 295 | 100 |
| block B=8 / 32 / 128 | 86 / 250 / 797 | 181 / 482 / 1142 | 301 / 538 / 528 | 191 / 206 / 238 |
| periodic S=16 / 64 / 256 / 1024 | 240 / 411 / 277 / 104 | 1810 / 859 / 631 / 246 | 249 / 308 / 585 / 323 | 153 / 174 / 132 / 216 |
| periodic S=63 / 125 (odd) | 825 / 548 | 1111 / 921 | 635 / 348 | 206 / 182 |
| nested thresholds | 39 | 99 | 159 | 186 |
| stratified B=16 / 64 | 39 / 40 | 89 / 93 | 162 / 164 | 161 / 160 |
| full-pool uniform | 44 | 164 | 351 | 221 |

### 4.1 Popular-top — [PROVED failure by slab]

`[PROVED]` Gap/slab lemma: if an interval `J` contains no point of `Y`, then
`X ∩ J` is independent in `G(X,Y)` (pair midpoints stay in `J`). Hence
`|X ∩ J| ≤ α`, and at most `α` points of `X` lie above `max Y` or below
`min Y`. For `X = [N]` the top-`m` multiplicities are the central interval
(triangular reps), so the slab above `max Y` is itself independent, of size
≈ `(N−m)/2`. Finite confirmation **[VERIFIED]**: `N=500`, top rule,
CP-SAT optimum `α = 168` (slab bound 166); `N=8000`, `α_lb = 2668`
(saved certificate, §7). Iterating, the source becomes a central interval
and the next slab is again ~1/3 of it (`α_lb = 887/2667`). Increasing
average degree (here `d̄ = 2222` at step 0, the largest of any rule) does
not help: the uncovered slab is untouched by central edges. **First large
independent set:** the top slab itself, listed in
`instances/B_top_N8000__lam3_x1.json`.

### 4.2 Popularity-weighted — worse at step 0, inconclusive later [NUMERICAL]

Weighting by `rep^γ` biases `Y` to the centre and starves edge intervals:
at step 0 `α_lb` is 127 (`γ=1`) / 336 (`γ=2`) vs 42 uniform. Later steps
show smaller *lower bounds* (96 / 63 at step 3), but the source sets are
then different (centre-biased), the search is the same heuristic that the
CP-SAT calibration shows underestimates by ~25%+, and at the one exactly
solved comparable instance (`N=500` step 0) weighted α = 36 (optimal)
against uniform α ∈ [31,59] — no separation. Verdict: no demonstrated
scaling advantage; the step-0 edge-slab effect is real and adverse.

### 4.3 Block-correlated (whole blocks, then nothing) — [PROVED mechanism, NUMERICAL sizes]

Selecting whole value-blocks of length `B` creates gaps (runs of unselected
blocks) with no `Y` points. By the gap lemma every `X`-point in a gap
interval is independent, so `α ≥` (largest gap run length) for interval
`X`. Empirically larger blocks are monotonically worse
(86 < 250 < 797 at step 0 for `B = 8 < 32 < 128`), as the lemma predicts.
Small `B` approaches uniform but never beats it (86 vs 42 at `B=8`).

### 4.4 Periodic / residue — [PROVED failure for odd period]

`[PROVED]` Residue lemma: let `X,Y ⊂ ℤ`, `s` odd, and suppose no point of
`Y` is `≡ r (mod s)`. Then `X_r = {x∈X : x≡r}` is independent: an integral
midpoint of two such points is `≡ r (mod s)` (2 is invertible mod `s`),
and a half-integral midpoint is not in `Y ⊂ ℤ` at all. For periodic `Y`
with period `S`, density 1/3, ~`2S/3` residue classes are missing, each
contributing an independent class; unions of missing classes with
`Y`-avoiding quotient midpoints do even better (quotient problem on
`ℤ_S`). **[VERIFIED]** `S=63`: `α_lb = 825` at step 0 (`N=8000`);
`S=125`: 548. Even periods are not exempt (only the modulus-`S/2` version
of the argument survives, since `2m ≡ 2r (mod S)` allows `m ≡ r + S/2`):
`S=16` gives `α_lb = 1810` at step 1. Saved certificates §7.

### 4.5 Nested (shared thresholds across layers) — no gain, then faster decay [NUMERICAL]

`F_{i+1} = {z ∈ pool : u_z < 3^{-(i+1)}}` with one threshold `u_z` per
integer reused at every layer: steps 0–2 track the control
(39, 99, 159 vs 42, 87, 157), but by step 3 the size ratio leaves
[1/4,1/2] (299 → 58): the nested target must also lie in the shrinking
actual pool, so correlation *accelerates* decay once the pool stops being
full. Sharing randomness across layers does not create reusable
multiplicities.

### 4.6 Solver-greedy (adaptive hitting) — modest gains, false successes [NUMERICAL]

Rule: repeatedly find a heuristic large independent set `U` in the current
graph, add to `Y` pool midpoints of pairs inside `U` (highest multiplicity
first, in batches), until `|Y| = m` (filled with top reps if the target is
met early, so comparisons are at fixed `|Y|`).

- Interval `N=2000`, target 30: α_lb (32, 54, 54, 31) vs uniform
  (33, 73, 84, 53). Interval `N=8000`, target 45: (60, 90, 108, 77) vs
  (42, 87, 157, 160) — *worse at step 0*, better at steps 2–3.
- Cantor `k=11`: 212 vs 626 uniform at step 0 (see §4.7 for why this does
  not renew). Random-density `p=0.01` source: 536 vs 863, against a
  proved any-`Y` bound `α ≥ 159` for that source (§6) — the solver is far
  from that bound. That bound scales like `1/top-frac ~ O(1/p)` for
  random-like sources, so once successive steps drive `p` down (`p ~ 3^{−i}`),
  it crosses any fixed `Cλ³` after `O(log log N)` steps *for every* `Y`,
  solver-chosen or not; heavy-tailed sources (interval, Cantor) escape this
  particular bound and are stopped by the §4.1/§4.7 structures instead.
- Failure mode exhibited: with target 45 at `N=8000` the internal search
  (6 trials/round) declared success, the fuller final search found
  `α_lb = 60`. Tailored selection inherits the searcher's blind spots.

At matched `p`, a factor ≤2 in α is worth ≤1 step (α roughly multiplies by
~1.9 per step in the control fit). No scaling advantage is demonstrated —
there is only one `λ` value for the large solver runs, so no `λ`-exponent
is estimable. A stronger solver (exact α feedback via CP-SAT at each round,
larger `N`) is the obvious follow-up, but see the obstructions in §6 that
bound what any `Y` can do on random-like sources.

### 4.7 Starting-set structure `F₀` (uniform selection) — interval is best [NUMERICAL + §6 proofs]

Step-0 summary (`n₀≈2000` except Cantor `k=8`):

| F₀ | density in span | α_lb | α/n | top-frac of pairs |
|---|---|---|---|---|
| interval [2000] | 1 | 33 | .017 | .278 |
| periodic blocks 24×8 / 96×32 | .334 | 60 / 62 | .030 | .213 / .215 |
| clusters 40×50, gap 50 | .506 | 64 | .032 | .215 |
| clusters 100×10, gap 90 | .101 | 52 | .052 | .213 |
| random density 0.1 (span 20000) | .098 | 217 | .111 | .035 |
| random density 0.01 (span 200000) | .010 | 863 | .430 | .006 |
| Cantor base-5 {0,2}¹¹ | .00008 | 626 | .306 | .060 |

Reading: the max-multiplicity obstruction of
`RANDOM-THINNING.md` §C is escaped only by tuning top-frac far above the
random-at-same-density value `(2/3)p`: Cantor does this by ~1000×
(0.060 vs ~0.00005) and periodic-block sources barely at all
(0.213 vs `(2/3)p = 0.223` at `p=0.334`); cluster sources are even below
the random-at-density value. But Cantor then fails by subcubes (below)
and by low average degree under any spread `Y` (`d̄ = 6.9` uniform).
Interval sources have top-frac .278 *and* no sparse substructures; every
structured alternative trades one obstruction for another.

Cantor subcube bound **[PROVED for the top rule]**: a midpoint pattern with
`w ≥ 1` digits equal to 1 has `rep = 2^{w-1}`. For `k=11`, `m=683`, the
top-`m` patterns are all patterns with `w ≥ 9` (243 of them) plus 440 of
the 1320 with `w = 8`. A subcube obtained by fixing 4 digits and varying 7
(128 points of `F₀`) has all pair-midpoint patterns with `w ≤ 7`, hence
disjoint from top-`Y`: **α ≥ 128 for top-selection on this `F₀`**, for
every tie-breaking. Uniform selection does better than top here (626 found
is an upper bound on nothing — it is a lower bound on α; exact α at
`k=7,8` is 71/128 and 133/256, §6) but still fails badly because subcubes
of dimension ~6 have midpoint sets of size only `3⁶` in a pool of
`3¹¹·(683/175099)` density.

### 4.8 Several coordinates (product chains) — [PROVED slice/parity failures]

Points in `ℤ^d` (scaled as in §1), integer pool unless stated. Full table:
`results/summary_tables.md` product section. Step-0 `α_lb` (greedy+targeted,
certificates verified):

| config_grid | n | global uniform | prod-rotate | verified slice cert |
|---|---|---|---|---|
| 50×50 | 2500 | 58 | 457 | 50 |
| 13³ | 2197 | 96 | 555 | 169 |
| 7⁴ | 2401 | 172 | 727 | 343 |
| 100×10×2 | 2000 | 97 | 241 | 20 (step0), 119 (step2) |
| 3⁶ (int / full) | 729 | 246 / 169 | — | — |
| {0,1}¹⁰ (int / full) | 1024 | empty pool / 359 | — | — |

`[PROVED]` Slice lemma (product-`Y`): if `Y = Y_j × ∏_{k≠j} S_k` and
`s₀ ∈ S_j ∖ Y_j`, then `S_j`-slice `{x∈X : x_j = s₀}` (all other
coordinates full) is independent, of size `n/K_j`. Rotation to coordinate
`j` therefore needs `K_j ≥ n/α` at that step; since `∏K_k = n`, only a
dominant coordinate can be rotated while `n` is large — rotating a small
coordinate later costs a slice of size `n_current/K_small`, exhibited
above (119 at step 2 of the unbalanced run). `[PROVED]` Parity: with
integral `Y`, points from distinct parity patterns (per non-rotated
coordinate) are pairwise non-adjacent, giving a transversal independent
set; for `{0,1}^d` the integral pool is *empty* (distinct points always
differ in some coordinate parity), verified in code (`P_global_d10_binary_int`).
Global (non-product) `Y` avoids slices but destroys the product structure
for the next layer, and α worsens with `d` (58 → 96 → 172 at step 0 for
`d = 2,3,4` at matched `n≈2400`; `d=6` already 246/729). Weighted-global
in 2-D shows smaller later-step lower bounds (66, 76, 59, 38) — the only
product result not immediately damned, but it is a single-`λ`, heuristic
lower-bound comparison and was not scaled. Rotating coordinates via a
product `Y` is ruled out as tested; rotating via global `Y` is just
`d`-dimensional thinning with a worse density exponent.

### 4.9 Full dyadic pool vs integer pool — integer pool wins [NUMERICAL]

Allowing half-integer (then quarter-, …) midpoints dilutes `Y` over a pool
that doubles each step: `α_lb` (44, 164, 351, 221) vs integer pool
(42, 87, 157, 160). Restricting to integral midpoints (paying the parity
factor 1/2 in degree) is strictly better in every run here.

## 5. Scaling fit and the two milestones [NUMERICAL extrapolation]

Pooled fit over the uniform control (`N₀ ∈ {500,…,128000}`, 17 points with
`n ≥ 100`, `α_lb < n/2`):

```
log α_lb  ≈  −0.236 + 1.771·log λ + 0.570·(−log p),     RMS log-resid 0.156
i.e.  α_lb ≈ 0.79 · λ^1.77 · p^−0.57.
```

(Fit produced by `analysis.py` → `results/summary_tables.md`.)
Setting `α = λ³` gives `p* ~ λ^{−(3−1.77)/0.57} ≈ λ^{−2.16}`, reached after
`i* = log_3(1/p*) ≈ 2.16·log_3 λ + O(1) = O(log log N)` steps, at which
point `n = Np*` is still enormous for large `N`. So the fit predicts the
control — and, by the comparisons in §4, every tested correlated variant
(all within a small constant factor of the control at matched `(λ,p)`, or
worse) — crosses any fixed `Cλ³` budget after `O(log log N)` steps. That is
the opposite of the first milestone's required
`length / log log N → ∞`. This is an extrapolation from `λ ≤ 12.45`,
`p ≥ 1/81` in the non-saturated regime; it is not a proof, and a family
whose `α(λ,p)` has a genuinely smaller `p`-exponent would evade it. No
tested family exhibited a smaller exponent (single-`λ` runs for
solver/weighted/product cannot estimate one).

Completed-chain check (lower bounds on `K`, terminal cost included in the
sense of §1 — recorded steps only, remaining cost ≥ 0):

| chain | Σ α_lb (recorded) | log N₀ / log²(2Σα_lb) |
|---|---|---|
| uniform N=500 | 126 | 0.203 |
| uniform N=2000 | 262 | 0.194 |
| uniform N=8000 | 554 | 0.183 |
| uniform N=32000 | 1116 | 0.174 |
| uniform N=128000 | 2294 | 0.165 |
| solver N=8000 | 407 | 0.200 |

True `K` is larger (α ≥ α_lb, plus terminal steps), so true ratios are
smaller and decreasing. No evidence of `log N / log²(2K) → ∞`.

## 6. Proved finite-instance bounds and exact α

`[PROVED]` Turán necessary condition: with `d̄` the average degree of
`G(X,Y)`, `α ≥ n/(d̄+1)`. Hence `α ≤ A` forces
`Σ_{y∈Y} rep(y) ≥ n(n/A − 1)/2`; in particular the top-`|Y|` multiplicities
must capture that much. Two **[VERIFIED]** instances (reps by pair
enumeration, FFT cross-checked; `results/verification.json`):

- Random-density source `p=0.01`, `n=2008`, `m=669`: top-frac `= 11679 / 2015028 = 0.00580`,
  best possible `d̄_max = 11.63`, so **every** `Y` of that size has
  `α ≥ 2008/12.63 ≈ 159`. (Uniform found 863, solver 536.)
- Cantor `k=11`, `n=2048`, `m=683`: top-frac `= 124928/2096128 = 0.0596`,
  `d̄_max = 122`, so every `Y` has `α ≥ 17` — weak as a bound, but the
  subcube/gap structure (§4) is what actually blocks Cantor, with exact
  values below.

Exact α (CP-SAT, `results/exact_alpha.json`; “OPTIMAL” = proved optimum,
chosen sets re-verified independent):

| instance | n | heuristic lb | exact α / bound |
|---|---|---|---|
| interval uniform N=120 step0 | 120 | 17 | **20 optimal** |
| interval uniform N=200 step0 | 200 | 19 | **24 optimal** |
| interval uniform N=500 step0 | 500 | 24 | 31 feasible, ≤59 (180 s) |
| interval uniform N=800 step0 | 800 | 30 | 36 feasible, ≤118 (180 s) |
| interval top N=500 step0 | 500 | 168 | **168 optimal** |
| interval weighted N=500 step0 | 500 | 28 | **36 optimal** |
| interval uniform N=500 step1 | 167 | 42 | **51 optimal** |
| Cantor k=7 / k=8 uniform step0 | 128 / 256 | 66 / 124 | **71 / 133 optimal** |
| randdens 5000, p=.1 step0 | 478 | 144 | 177 feasible, ≤183 |
| clusters 20×25 step0 | 500 | 47 | 61 feasible, ≤113 |

Note step-1 uniform α = 51 at `n=167` (31% of vertices): the second step is
already expensive at small sizes.

## 7. Certificates and files

- `instances/` — 8 standalone failure instances extracted from run outputs,
  each with exact `X` (scaled), `Y` (scaled), the independent set `U`
  (positions + values), denominator exponents, and the threshold crossed.
  All 8 re-verified (`verify_instances.py` → `results/verification.json`):
  `U` independent **and** `Y ⊆` distinct-pair pool, for
  `B_top_N8000` (|U|=2668), `B_block128_N8000` (1142, step 1),
  `B_periodic16_N8000` (1810, step 1), `B_periodic63_N8000` (1111, step 1),
  `B_periodic125_N8000` (921, step 1), `C_cantor_k11` (626),
  `C_randdens_N200000p001` (863), `E_cover_top_N2000` (664).
  Product slice/parity certificates are inside the `P_*` result JSONs
  (`certs` fields, each verified at generation).
- Code: `experiments.py` (1-D pools, families, heuristic α, clique cover),
  `product_experiments.py` (multi-coordinate), `exact_alpha.py` (CP-SAT;
  needs `pip install ortools`), `exact_z3.py` (Z3 attempt — timed out on
  the calibration instances, superseded by CP-SAT; kept for transparency),
  `run_suite.py`, `run_extra.py`, `analysis.py`, `verify_instances.py`.
  Dependencies otherwise: numpy, scipy.
- Data: `results/*.json` (one per run; histories with `n, m, pool, reps
  stats, d̄, α_lb, kind`, plus failure instances), `results/summary_tables.md`
  (generated tables quoted above), `results/exact_alpha.json`,
  `results/verification.json`.
- Two bugs were found and fixed during the runs, and affected runs were
  re-run: (i) block selection used shuffled block boundaries incorrectly
  (produced a contiguous segment; first block numbers were void — corrected
  block results are those quoted); (ii) product code sorted points
  column-wise once (scrambled tuples; corrected by row-wise lexicographic
  sort, product suite then (re)run). Both fixes are in the saved code.

## 8. What this does not show, and possible follow-ups

- No impossibility result: a family with `α(λ,p)` growing slower in `1/p`
  (e.g. polylog at `p` polynomially small in `λ` with `n ≫ λ³`) would evade
  every obstruction here. The gap + Turán + Freiman-type tension (§4) is
  empirical across the families tried, not a theorem.
- Solver-greedy with exact-α feedback (CP-SAT in the loop) and at
  `N = 32000–128000` remains untested; §6 bounds cap what it could achieve
  on random-like sources, but on interval sources step 0–1 it has not been
  excluded that tailored `Y` beats uniform by more than the factor ~1.5
  seen here. Any such claim would need exact α (or clique-cover-tight upper
  bounds) at ≥2 values of `λ` to estimate exponents.
- Multi-coordinate chains with full dyadic pools and *rotating expansion*
  (only one coordinate allowed half-integers at a time), and
  slab-union `Y` (union over coordinates of single-coordinate conditions),
  were designed on paper (§4.8 discussion) but not run; the slice lemma
  bounds any *product* `Y`, not slab-unions.
- Ratios other than 1/3 (tested: 0.49), Bernoulli vs fixed-size sampling,
  and interval trimming as in `RANDOM-THINNING.md` §B (edge trim `B`) were
  not varied systematically; they affect constants, not the fitted
  `p`-exponent, as far as spot checks show.

## Sources and attribution

Model, control, and obstruction statements being tested are from
`MIDPOINT-RESEARCH-NOTE.md` (§§1, 5) and `RANDOM-THINNING.md` in this
folder. Background sources carried from the frozen release, preserved as
instructed: Uyar (PR #67851, Apache-2.0), Beker (arXiv:2501.10203),
Sanders, and Zhi (arXiv:2610.03750). No code from those sources was used
here; the experiments are original to this folder.
