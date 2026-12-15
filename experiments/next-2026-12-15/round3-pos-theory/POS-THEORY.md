# Round 3 Track R3-E — theory of the POS staircase, and dyadic levels beyond it

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round3-pos-theory/` only.
No Lean builds. **[PROVED]** = proved on paper in §2–§5 of this note (finite
instances additionally machine-checked). **[EXACT-finite]** = exact `M(A)`
for the named finite host(s) by CP-SAT OPTIMAL / `lb=ub` / clique certificate,
independently re-verified (`scripts/verify3.py`). **[NUMERICAL]** = heuristic
search (screening lower bounds are *not* exact `M` values). **[KNOWN]** =
Round-2/repo values cited, not re-proved here.

## 0. Verdict

1. **The `n/6` staircase is explained, exactly, for the family that produced
   it.** For `A(c,t) = [1..c] ∪ {evens in (c,E]} ∪ {L}`, `L=f+E`
   (`f`=first shell even, `E`=last), tuned at `t≈c/2`, we prove
   `M(A)=⌈t/2⌉+3` (§2). Optimising the tunings at fixed `n=c+t+1` forces
   `t≥(n−2)/3`, i.e. `M≈n/6+3`, and `M` increments by 1 exactly when `n`
   increments by 6. The mechanism is a clique partition: core evens and core
   odds are cliques (their even pair sums `≤E` are covered by the shell),
   shell elements are paired by the endpoint `L` into a matching, and `L`
   itself is isolated.
2. **The staircase is beatable, and was partly a width-cap artefact.**
   Iterating the same mechanism in dyadic levels `S_j` = multiples of `2^j`
   in `(2^{j-1}c, 2^j c]`, with a *single* matching endpoint on the top level
   only, gives (proved, §3) hosts with
   `n=c(1+J/2)+1`, `c/4+J+2 ≤ M ≤ c/4+2J+1` (`c` divisible by 4).
   Optimising `J≈√(n/2)` gives `M=Θ(√n)` on a sequence, and `M=O(√n)` for
   all large `n` by a padding lemma (§3.3). Exact finite values:
   `n=100: M=15` (baseline 20), `n=200: M=20` (baseline 36),
   `n=400: M=30` (baseline 70), `n=64: M=12` (POS128 best-found 14;
   the dyadic host has max 188 > 128, so POS128 excluded it).
   At `n=40,41` the dyadic-2 hosts have width `116,124≤128` and
   `M=9<10`, beating Round-2's POS128 *best-found* values inside
   POS128 itself. At larger `n` the gain needs width
   `≈3·2^{J-1}/(1+J/2)·n`; the POS128 staircase is essentially the
   `J=1` member of the dyadic hierarchy seen through a width cap.
3. **Positivity does not force linear `M`, and the constant `+1/+2` POS
   penalty at `n≤24` does not persist.** Dyadic POS hosts have
   `M=O(√n)=o(n)`; at `n=400` the POS penalty over unrestricted `g` is
   `30` vs `[KNOWN] g(100)=10` at `n=100` (POS dyadic 15, penalty 5) —
   growing in absolute terms, roughly `√n` vs polylog, but sublinear.
   Whether `Θ(√n)` is optimal for positive hosts is **open** (§5):
   no searched family (multi-endpoint, AP-mod, two-interval, recursive
   core, huge endpoints, unstructured annealing) beats dyadic levels,
   and a `ρ<2` dyadic variant that would give `O(log n)` is refuted by a
   mod-4 obstruction (§4). We conjecture `M_pos(n)=Θ(√n)` but prove no
   general positive lower bound beyond `M ≥ g(n)` (unrestricted) and
   bounds internal to the level-blocked class.

## 1. Definitions (exact, following Round 2 / Track 7)

For finite `A⊂ℤ`, `M(A)=α(G_A)`, `G_A` on vertex set `A` with edge
`x≠y` iff `x+y∈A`. `g(n)=min_{|A|=n}M(A)`, `g_pos(n)` the same minimum
over `A⊆{1,2,…}`. A **clique partition** of `A` (partition into cliques of
`G_A`) proves `M(A)≤#blocks`; an **independent witness** `B⊆A` proves
`M(A)≥|B|`. Two facts used throughout:

- **[PROVED] Top-band bound.** If `Λ=max A` and `A⊆{1,…}`, then
  `T=A∩(Λ/2,Λ]` is independent (pair sums `>Λ`), so `M(A)≥|T|`. The
  maximum `Λ` itself is always isolated (all elements positive).
- **[PROVED] Deletion/padding caveat.** `M` is *not* monotone under
  deleting host elements (deleting the endpoint `L` below destroys the
  shell matching and can raise `M`). All monotonicity statements below
  are proved by explicit constructions, not by deletion.

## 2. Q1 — why `n/6`: the single-endpoint family

Let `c` be odd, `f=c+1`, `E=f+2(t−1)`, `L=f+E`,
`A=[1..c] ∪ {f,f+2,…,E} ∪ {L}`, so `n=c+t+1`.

**Theorem 1 [PROVED].** If `(c−1)/2 ≤ t ≤ c−1`, then
`M(A)=⌈t/2⌉+3`.

*Proof.* Partition: core evens form a clique (distinct even pair sums are
even, `≤2c−4≤E` since `E=c+2t−1≥2c−2`; even numbers `≤E` lie in the core
(`≤c`) or shell (`(c,E]`)). Core odds likewise (largest pair sum
`c+(c−2)=2c−2≤E`). The shell is perfectly paired by `x↔L−x` (both in
`[f,E]` iff `x∈[f,E]`), each pair an edge via `L`, plus a singleton
`L/2` if `t` is odd; `{L}` is a block. Hence
`M≤2+⌈t/2⌉+1`.
Witness: `B={c−1,c}∪{x∈shell:x≥L/2}∪{L}`, `|B|=⌈t/2⌉+3`. Independence:
two upper shell elements sum `>L` (distinct, both `≥L/2`);
odd core + shell even is odd `>c`, unequal to (even) `L`;
even core `c−1` + upper shell `x`: sum is even, exceeds `E`
(`x≥L/2=(c+1+E)/2`, using `t≤c−1` i.e. `E≤3c−3`), and is not `L`
(the only candidate `x=L−(c−1)=E+2∉shell`);
`c−1+c=2c−1` odd `>c`; anything `+L>L=max A`. ∎

*Staircase.* Feasibility at fixed `n` needs `t≥(c−1)/2` with
`c=n−t−1`, i.e. `3t≥n−2`. The cheapest `t` therefore grows by 2 per
6 increment of `n`, and `M=⌈t/2⌉+3` by 1: `M≈2.87+n/6` on
`n=25..64` is exactly this, with the Round-2 hosts
(`c=31,t=16,n=48,M=11`; `c=16` even variant at `n=25`) as instances.
The even-`c` variants used by Round 2 are covered by the same
certificate (machine-checked in `scripts/baseline_theory.py`:
clique partition + witness, `proved_exact=True` for
`(c,t)=(16,8),(31,16),(63,32),(79,40),(199,100),(265,133)`, …).

*Why `t≈c/2` is the balance.* If `t<c/2` then `E<2c` and same-parity
core pairs with sum in `(E,2c]` are non-edges: the top core segment
becomes a large independent set (the usual interval top-half, split by
parity). If `t≫c/2`, the shell itself (scaled interval of evens with
`L`-matching and small-pair edges) carries `≈t/2` except for reductions
from small shell pairs — at `n=48`, `(c,t)=(27,20)` also gives `M=11`
below the `⌈t/2⌉+3=13` partition bound, showing the plateau.
Finite exact sweeps (all candidates `lb=ub`, hence **exact within the
swept subfamily**): at `n=48,64` *all* `(c,t,L)`, `L≤4n`, optimum
`11,14` = Round-2 values (`results/baseline.json`);
at `n=96,120,144,192,240,300`, all `c` with `L=f+E`, optimum at
`c≈2t` (`19,23,27,35,43,53`; `results/sweep_ct_n*.json`, every screened
candidate has `lb=ub`);
`L`-sweep at `n=96,144,200` near the optimum: optimal `L` lies within
`±8` of `f+E`, and no `L≤4n` improves on it
(`results/l_sweep_large.json`; proved optimum within the swept
`(c,L)` ranges, *not* a proof over all positive hosts in `[1,4n]`).

## 3. Dyadic levels: iterating the endpoint mechanism

### 3.1 Construction and proved bounds

Let `c` be divisible by 4, `J≥2`, `E_j=2^j c`, and
`S_j={x∈(E_{j-1},E_j]:2^j|x}` (`E_0=c`), `|S_j|=c/2`.
Let `L_J=min S_J+max S_J` and
`A=[1..c]∪S_1∪…∪S_J∪{L_J}`. Then `n=c(1+J/2)+1` and `S_J` is perfectly
paired by `L_J` (`|S_J|=c/2` even, `L_J/2∉S_J` as computed in §3.2).

**Theorem 2 [PROVED].** `c/4+J+2 ≤ M(A) ≤ c/4+2J+1`.

*Upper bound (clique partition).* For `j<J`, level `j` (level 0 = core)
splits into the two residue classes mod `2^{j+1}` present among its
elements. Two distinct elements in one class have sum divisible by
`2^{j+1}` and `≤2E_j−2^{j+1}<E_{j+1}=2E_j`. If the sum `≤E_j` it lies in
the core or in `S_k`, `k≤j`, at its value range (it is a multiple of
`2^k`); if `E_j<sum≤E_{j+1}` it lies in `S_{j+1}`. Hence each class is
a clique. With `2J` such blocks, `⌈|S_J|/2⌉=c/4` complementary pairs,
and `{L_J}`, `M≤2J+c/4+1`.

*Lower bound (witness).* Let `B_0={x∈S_J:x>L_J/2}` (`|B_0|=c/4`),
`y_j=E_j−2^j∈S_j` for `1≤j≤J−2`, `y_0=c−1`, and
`z_0=E_{J−1}−2^{J−1}`, `z_1=E_{J−1}` in `S_{J−1}`. We claim
`B=B_0∪{L_J}∪{y_0,…,y_{J−2},z_0,z_1}` (size `c/4+J+2`) is independent.
Key points (full case check is routine modular arithmetic, verified
for `c∈{8,…,256},J≤9` in `scripts/dyadic_witness.py`):
(i) `B_0` internal sums and sums with `L_J` exceed `L_J=max A`;
(ii) for lower-level `a∈S_i`, `b∈S_j`, `i<j≤J−2`, `a+b≡2^i≢0
(mod 2^{i+1})`, so `a+b` is in no level `≥i+1` (multiples of higher
powers of 2) and exceeds `E_{j−1}`, excluding lower levels;
(iii) lower `a` with `z_0,z_1`: `a+z` exceeds `E_{J−2}`, is not a
multiple of `2^{J−1}` (level `J−1`) nor of `2^J` (level `J`), and is
`<L_J=3E_{J−1}+2^J`; `z_0+z_1≡2^{J−1}≢0 (mod 2^J)`;
(iv) lower `a` with `x∈B_0`: if `a+x≤E_J` it would need to be a multiple
of `2^J`, excluded since `a` is not divisible by `2^{i+1}` (for
`a=z_0,z_1` instead `a+x>E_J` directly); `a+x=L_J` would force
`x>L_J−E_{J−1}>E_J`, impossible. ∎

For `J=1` this is Theorem 1 (even-`c` form). **[EXACT-finite]** In
every tested clean case the exact value equals the lower bound
`c/4+J+2` (CP-SAT/`lb=ub`; e.g. `c=64`: `J=5,M=23`; `c=256,J=9`:
bounds `[75,83]` proved, exact not run). We **conjecture** (do not
claim proved) `M=c/4+J+2` for all clean parameters; the proved gap is
`J−1`.

### 3.2 Optimisation: `Θ(√n)`

Take `c=4t`, `J=t`: `n=2t²+4t+1`, `2t+2≤M≤3t+1`, i.e. `M=Θ(√n)`
along this sequence. **[PROVED] Padding lemma:** adjoining `r`
superincreasing elements `Y_1<…<Y_r` (`Y_1>2max A`,
`Y_{i+1}>Y_i+max(previous)`) adds isolated vertices only and raises
`M` by exactly `r` (old pair sums `≤2max A<Y_1`; new+old sums lie
strictly between consecutive new elements). Applying this to fill
`n` between successive sequence values (gap `4t+6=O(√n)`) gives
`M_pos(n)=O(√n)` **for all large `n`** [PROVED]. Width of the dyadic
host is `L_J≈3·2^{J−1}c`, i.e. `width/n≈3·2^{J−1}/(1+J/2)`:
`J=1:2`, `J=2:3`, `J=3:4.8`, `J=8:76.8`.

### 3.3 Exact finite values vs the staircase and vs `g`

| n | baseline `J=1` [EXACT] | dyadic best [EXACT] | `g(n)` [KNOWN] |
|---|---|---|---|
| 64 | 14 | **12** (`J=2,c=31`, width 188) | 8 |
| 100 | 20 | **15** (`J=3,c=39`) | 10 |
| 200 | 36 | **20** (`J=8,c=39`) | — |
| 225 | — | **23** (`J=5,c=64`) | — |
| 400 | 70 | **30** (`J=8,c=79`) | — |
| 897 | — | `[71,75]` bounds [PROVED certs] (`J=5,c=256`) | — |

Sources: `results/baseline.json`, `results/dyadic_general.json`,
`results/dyadicJ.json`, `results/dyadic_small.json` (dyadic beats
Round-2 POS128 best-found from `n=40` wherever the rounded
construction hits the exact `n`; widths `116,124` at `n=40,41` —
inside POS128 — rising to `188` at `n=64`); all headline values re-verified by fresh CP-SAT
OPTIMAL in `scripts/verify3.py` (`ALL_PASS=true`).

## 4. Q2/Q3 — other families, endpoint-blocking, and why `ρ=2` is forced

**Searches run** (`scripts/families_search.py`, 161–179 candidates per
`n∈{64,100,200,400}` screened by greedy LB + colouring UB, finalists
exactified; best per-family exact among finalists):

| family | n=64 | n=100 | n=200 | n=400 |
|---|---|---|---|---|
| dyadic-2 `L2`-only (≈`J=2`) | 14 | **17** | **32** | **59** |
| dyadic-3 (per-level endpoints) | 15 | 17 | 34 | 63 |
| multi-endpoint interval/blocks | 14 | 21 | 38 | 79 |
| AP-mod shells (`m=3..10`, residue subsets) | 14 | 20 | 36 | 105 |
| two-interval `+[M,M+w]+L` | 19 | 28 | 56 | 108 |
| recursive core (POS core + shell) | 18 | 24 | 53 | 88 |
| shifted core `[s,s+c]` | 14 | 20 | 36 | 70 |
| huge/geometric endpoints | 17 | 22 | 46 | 86 |

(Numerical/`[EXACT-finite]` for finalists only; screening values are
lower bounds on `M(A)` and were *not* used as claims — e.g. at
`n=400` the top screened dyadic-3 candidate had `lb=58` but exact
`M=66`.) Unstructured swap annealing seeded at the dyadic hosts
(`n=64,100,200`, universes `3n`–`10n`, 1500 iterations, LB-scored)
found **no improvement** (`results/anneal.json`, heuristic label;
seed exact values retained). Conclusion: within all searched classes
the `J`-level dyadic host is best at `n=100–400`; the earlier
random-search dyadic-2 hits are exactly the `J=2` case of §3.

**Endpoint-blocked hosts (Q3).** Call a positive host
*endpoint-blocked* if it partitions into cliques, complementary pairs
summing to `Λ=max A`, and `{Λ}` — then `M≤#blocks`, and the top-band
bound `M≥|A∩(Λ/2,Λ]|` is tight up to the clique count because the top
band is precisely one side of the complementary pairs plus `Λ`.
Baseline (`J=1`) and dyadic (`J` levels, one endpoint per level
conceptually, realised by the next level plus a single top endpoint)
are the canonical examples. Why the top band does not force more:
pairs of large shell elements sum to `>Λ` (no edge), pairs summing to
exactly `Λ` form a *matching* (one per complementary pair), and
cross-parity core–shell sums are odd or exceed the shell range.
Optimal `L` must satisfy `L≈f+E` (perfect matching on the shell);
`L` sweeps (§2) show `L−(f+E)∈[−2,8]` at the optimum and larger `L`
strictly worse — a single huge endpoint loses the matching on most
of the shell. Multi-endpoint variants lose because the extra
endpoints are themselves (mostly) independent top-band elements:
with `k` interval endpoints the shell contribution
`≈t/2−k/4` is offset by `≈k/2` from the endpoints (matched by a final
`Λ`) and by the `+k` added host elements; exact finalists above
confirm they never beat the single-endpoint dyadic host at equal `n`.

**Why doubling (`ρ=2`) cannot be relaxed to `ρ<2` in this scheme
[PROVED obstruction for complete dyadic levels].** Suppose level `j`
consists of *all* multiples of `2^j` in `(E_{j−1},E_j]` and is
partitioned into residue classes mod `2^{j+1}` cliquified by level
`j+1`. Pair sums in a class are multiples of `2^{j+1}` up to `2E_j`;
covering them by level `j+1` needs `E_{j+1}≥2E_j`. Refining classes
mod `2^{j+2}` does not help: classes with residue `2^j,3·2^j` have
pair sums `≡2^{j+1} (mod 2^{j+2})`, not multiples of `2^{j+2}`, so
level `j+2` (multiples of `2^{j+2}`) misses sums in `(E_{j+1},2E_j]`.
Concretely for `J=2,ρ=√2`: core odd classes mod 4 have pair sums
`≡2 (mod 4)` in `(E_1,2c]`, absent from multiples-of-4 level 2; the
resulting independent sets have size `≈c/4` (greedy LB `274` at
`c=1024,n=1718`, clique certificates fail:
`results/dyadic_rho.json`). More generally, residue-class cliquifying
with step ratio `R=step_{j+1}/step_j` requires `R|2` (the class
`r=step_j` is present in a complete level and needs
`step_{j+1}|2r`), forcing `R=2`. Finer moduli `2^{j+s}` fail by the
same valuation-`j+1` classes. This refutes the `O(log n)` dyadic
variant; it is **not** a proof that no positive host beats `√n`.

## 5. Q4 — SYM vs POS gap, and what is not proved

- At `n≤24` (Track 7) POS penalty over SYM/`g` is `+1/+2`. At larger
  `n` the penalty grows: `[KNOWN]` `g(64)=8`, POS128 best-found `14`,
  dyadic POS `12`; `g(100)=10`, dyadic POS `15`. Asymptotically the
  dyadic POS upper bound is `O(√n)` [PROVED, §3.2] vs polylog-scale
  unrestricted hosts [KNOWN thresholds `3@8,4@14,5@22,6@32,7@44,8@60,
  9@78,10@98`]. So positivity plausibly costs a polynomial-vs-polylog
  gap, but **not** linear-vs-polylog: the `n/6` staircase is a
  one-level, width-`≈2n` phenomenon.
- **Lower bounds proved here:** (i) for the dyadic class itself,
  `M≥c/4+1` (top band) — the `Θ(√n)` is tight *within* the class by
  optimisation over `(c,J)`; (ii) `M_pos(n)≥g(n)` trivially.
  **Not proved:** any super-polylog general lower bound for positive
  hosts. In particular we do *not* prove `M_pos(n)=Ω(√n)`.
  **[CONJECTURE]** `M_pos(n)=Θ(√n)`. Supporting evidence: dyadic
  step-doubling is forced for complete level schemes (§4); all
  searched alternatives are worse at `n≤400`; the `ρ<2` route to
  `O(log n)` fails by the mod-4 obstruction. A general proof would
  need a band/recursion argument showing `n=O(M²)` for positive
  hosts — attempts via top/mid/bottom bands lose a factor 2 per
  stripped maximum (matching bound), which is exactly the dyadic
  level count, suggesting `√n` is the natural barrier for band
  arguments but not a proof. A polylog positive construction, if it
  exists, must use a non-level mechanism (e.g. encoding signed
  cancellation into carries) — none was found heuristically.
- **Endpoint-blocked upper-bound route:** §3 shows endpoint/level
  blocking *does* beat the Ruzsa-style baseline staircase at
  moderate `n` (by 2 at `n=64`, by 40 at `n=400`), with width growing
  exponentially in `J`. It does not approach SYM `g(n)` values.

## 6. Reproducibility and files

Python 3.11.9, OR-Tools 9.15.6755. `core.py`/`alpha_fast.py` copied
unmodified from Round 2. Commands (workdir = this folder):
`python scripts\baseline_theory.py` · `python scripts\sweep_ct.py` ·
`python scripts\l_sweep_large.py` · `python scripts\families_search.py`
· `python scripts\dyadicJ.py` · `python scripts\dyadic_general.py` ·
`python scripts\dyadic_small.py` · `python scripts\dyadic_witness.py` ·
`python scripts\dyadic_rho.py` (negative result) ·
`python scripts\anneal_search.py` · `python scripts\verify3.py` ·
`python scripts\make_instances.py`.
Results in `results/*.json`; instances in `instances/*.json`;
experiment record in `records/2026-12-15-round3-pos-theory-01.md`;
`SHA256SUMS.txt` regenerated last.

**What this does not show:** no POS128-restricted optimum is proved
(Round-2 CEGIS timeouts stand; our exactness claims are per-host or
within swept (sub)families as labelled); no general positive lower
bound beyond §5; dyadic exact formula `c/4+J+2` is [EXACT-finite] on
tested cases and [CONJECTURE] in general (proved bounds differ by
`J−1`); `ρ<2` impossibility is for complete dyadic level schemes
only.
