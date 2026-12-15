# Round 4 Track R4-E — positive-host lower bound Ω(√n): dyadic formula closed, √n open at one potential lemma

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round4-pos-lower/` only.
No Lean builds. Labels: **[PROVED]** = proved on paper here (finite instances
machine-checked). **[EXACT-finite]** = exact `M(A)` for named finite hosts
(clique-partition / witness certificates verified by direct pair-sum checks,
or CP-SAT/`lb=ub`). **[NUMERICAL]** = heuristic search/screening (lower
bounds from greedy are *not* exact `M` values). **[CONJECTURE]** = stated
unproved lemma with the exact missing step named. **[KNOWN]** = R3/R2 values
cited, not re-proved.

## 0. Verdict

1. **Task 4 (dyadic exact formula) is closed [PROVED].** For the clean dyadic
   family (`c` divisible by 4, `J≥1`) the R3 gap `J−1` disappears: a global
   2-adic valuation partition (§2) gives a clique partition with
   `c/4+J+2` blocks, matching the R3 witness. Hence
   **`M = c/4+J+2` exactly** for all clean parameters. Optimising
   (`c=4t,J=t`): `n=2t²+4t+1`, `M=2t+2∼√(2n)`.
2. **`Ω(√n)` for arbitrary positive hosts is NOT proved; no `o(√n)` family
   was found. The question is open at one exact step** (§3.4): a greedy-potential
   inequality `S_i+R_i ≤ 2i²−2i` (conjectured, tested on 301 hosts including an
   adversarial host built to break it) which would give
   `M_pos(n) ≥ (1+√(1+8n))/4 ∼ √(n/2)`. Stronger versions are **refuted**
   by explicit hosts saved in `instances/` (`ΣU≤k²` false: ratio 1.17 host;
   per-index `U_i≤2i−2` false; C=1 potential false). What *is* proved
   unconditionally here is `M(A) ≥ log₂(n+1)` for every positive host `A`
   (`n≤2^k−1` for descending-greedy picks `k≤M(A)`, §3.3), plus the sharp
   per-band inequalities of §3.1 explaining why band arguments alone stop at
   exponential (log) bounds.
3. **Counterexample search (Task 3) [NUMERICAL/EXACT-finite]:** 392 layered /
   geometric / random-density / multi-endpoint candidates at `n≤450` plus
   swap-annealing at `n=84,101,161,225` found **nothing beating dyadic**.
   Best screening ratio `ub/√n≈1.41` is the dyadic family itself (`ρ=σ=2`);
   a `ρ=1.8` layered host ties it at one size (`n=84,M=13` vs dyadic
   `n=85,M=13`). Geometric-ratio layers and random subsets are catastrophically
   worse (screening `lb` in the hundreds). This is evidence for, not proof of,
   `Θ(√n)`.

## 1. Definitions

For finite `A⊂{1,2,…}`, `M(A)=α(G_A)`, `G_A` on `A` with edge `x≠y` iff
`x+y∈A`. `M_pos(n)=min_{|A|=n,A>0} M(A)`. A clique partition proves
`M≤#blocks`; an independent witness `B` proves `M≥|B|`. Dyadic family (R3):
`E_j=2^j c`, `S_j={x∈(E_{j-1},E_j]:2^j|x}` (`E_0=c`, level 0 = `[1..c]`),
`L_J=min S_J+max S_J`, `A=[1..c]∪S_1∪…∪S_J∪{L_J}`, `n=c(1+J/2)+1` for even `c`.

## 2. Task 4 — exact dyadic formula [PROVED]

**Theorem.** Let `c` be divisible by 4, `J≥1`, `A` dyadic as above. Then
`M(A)=c/4+J+2`.

*Proof of upper bound (new global valuation partition).* Partition the lower
levels `0..J−1` by 2-adic valuation:
`D_r={x∈levels<J : v2(x)=r}` for `r=0,…,J−1`, and `D_{≥J}={x∈levels<J :
v2(x)≥J}` — `J+1` blocks. Partition `S_J` into the `c/4` complementary pairs
`{u,L_J−u}`, and `{L_J}` alone. Total `(J+1)+c/4+1=c/4+J+2` blocks.

- *Top pairs.* `|S_J|=c/2` is even. `v2(L_J)=J`: indeed
  `L_J=(E_{J−1}+2^J)+E_J` with `v2(E_{J−1})=J−1+v2(c)≥J+1` and
  `v2(E_J)≥J+1` (as `v2(c)≥2`), while the middle term has valuation exactly
  `J`. Hence `v2(L_J/2)=J−1<J`, so `L_J/2∉S_J`; the involution
  `u↔L_J−u` on `S_J` is fixed-point-free, giving `c/4` pairs, each a clique
  (pair sum `L_J∈A`).
- *`D_r` (`r<J`) is a clique.* If `x∈D_r` lies in level `k≥1` then
  `2^k|x` and `v2(x)=r`, so `k≤r`; if in the core `x≤c=E_0≤E_r`. Hence
  `x≤E_r` for all `x∈D_r`, and distinct `x,y∈D_r` have
  `v2(x+y)≥r+1` (both `2^r·odd`) and `x+y≤2E_r=E_{r+1}` (with
  `E_J` allowed when `r=J−1`). If `x+y≤c` it is in the core; else
  `x+y∈(E_{k−1},E_k]` for some `1≤k≤r+1≤J`, and `2^k|x+y`, so
  `x+y∈S_k⊆A`. ∎ (for this block)
- *`D_{≥J}` is a clique.* Here `x≤E_{J−1}`, `x+y≤E_J`, and
  `2^J|x+y`. If `x+y≤c` it is in the core; else `x+y∈(E_{k−1},E_k]`,
  `1≤k≤J`, and `2^k|2^J|x+y`, so `x+y∈S_k`. ∎

*Lower bound* is the R3 witness [KNOWN, R3-E §3.1]: upper half of `S_J`
(`c/4` elements) `∪{L_J}∪{y_0,…,y_{J−2},z_0,z_1}` (`J+1` further elements,
`y_j=E_j−2^j`, `z_0=E_{J−1}−2^{J−1}`, `z_1=E_{J−1}`; for `J=1` read
`{c−1,c}`), independent by the mod-`2^i` checks in R3-E. Sizes match, so
`M=c/4+J+2`. ∎

Machine verification: `scripts/dyadic_v2partition.py` checks every block is a
clique and the witness independent for all `c∈{4,8,12,16,20,32,48,64,96,128,256}`,
`J=1..9` (99 cases, incl. `n=1409`) — all pass (`results/dyadic_v2partition.json`).
Independently, greedy complement-colouring had already found LB-sized partitions
in 42 cases (`scripts/dyadic_exact4.py`, `results/dyadic_exact4.json`); inspecting
those blocks (triples `{y,u,v}` with `y+v=E_J`) revealed the valuation pattern,
which the proof above simplifies (no triples needed: `D_{≥J}` is already one
block). With R3's padding lemma this gives `M_pos(n)=O(√n)` for all large `n`
[KNOWN R3-E §3.2], now with exact sequence values `M=2t+2` at `n=2t²+4t+1`.

## 3. Tasks 1–2 — band/greedy recursion for a general positive host

### 3.1 Magnitude bands: sharp per-band inequality, exponential barrier [PROVED]

Let `L=max A`, `T_j=A∩(L/2^j, L/2^{j−1}]` (`j≥1`), `t_j=|T_j|`, `t_0=0`.
Pair sums inside `T_j` (`j≥2`) lie in `(L/2^{j−1}, L/2^{j−2}]`, i.e. in the
interval of `T_{j−1}`; hence the induced graph on `T_j` is the union of the
`t_{j−1}` matchings `{(x,y):x+y=z}`, `z∈T_{j−1}`, so `Δ≤t_{j−1}` and greedy
colouring gives an independent set in `T_j` (hence in `A`) of size
`≥ t_j/(t_{j−1}+1)`. For `j=1`, `T_1` is independent, `M≥t_1`. Thus,
writing `m=M(A)`,

> `t_j ≤ m·(t_{j−1}+1)` for all `j`, and `t_1≤m`.   (B)

This alone permits `t_j∼m^j`: e.g. taking `t_{j}≈m·t_{j−1}` saturates (B) and
gives `n` exponential in the number of bands. So **no argument using only
per-band internal independence can prove polynomial `n=O(m²)`** — cross-band
interaction is essential (in dyadic hosts `t_j` is constant, saturating
nothing; the binding constraint is cross-band blocking by top picks, §3.2).
Note also `J` (number of bands) is unbounded a priori (`L` arbitrary vs `n`),
so (B) plus `n≤mJ` is circular without a bound on effective bands.

### 3.2 Descending greedy: assignment inequality [PROVED]

Process `A` descending; pick `x` iff it is adjacent to no earlier pick.
Let picks be `b_1>…>b_k` (`b_1=L`, `b_2` is the second-largest element of `A`),
`k≤M(A)`. Every non-pick `a` has a first blocker `b_i` (`i` minimal with
`a+b_i∈A`; then `b_i>a`) and sum `z=a+b_i∈A∩(b_i,2b_i)`. For fixed `i` the
map `a↦z` is injective, so with `U_i=#{z∈A:b_i<z<2b_i}` and
`R_i=#{z∈A:z>b_i}`, `S_i=Σ_{j≤i}U_j`:

> `#non-picks ≤ Σ_i U_i`, i.e. `n ≤ k+S_k`.   (A)

This is the correct form of the "top-band recursion": stripping the top band
is the first step (`b_1,…,b_{t_1}` are exactly `T_1`), but elements below are
charged to blockers in *all* bands, not recursed as a standalone host
(`M(A∩[1,L/2])` can exceed `M(A)` — deleting top sums deletes matching edges;
cf. the `3^i`-pairs example in the working notes, `scripts/test_injection.py`).

### 3.3 Unconditional bound `n≤2^k−1`, i.e. `M_pos(n)≥log₂(n+1)` [PROVED]

Non-picks `>b_i` have first blocker among `b_1,…,b_{i−1}` (blocker exceeds the
element), so by (A) per-blocker, `#{non-picks>b_i}≤Σ_{j<i}U_j≤Σ_{j<i}R_j`, and

> `R_i ≤ (i−1)+Σ_{j<i}R_j`.   (R)

Induction gives `R_i≤2^{i−1}−1` (base `R_1=0,R_2=1`; step:
`(i−1)+Σ_{j<i}(2^{j−1}−1)=2^{i−1}−1`). Then
`n≤k+Σ_iU_i≤k+Σ_iR_i≤2^k−1`. Since `k≤M(A)`, **every positive host has
`M(A)≥log₂(n+1)`**. (This direct argument may be weaker than known
unrestricted-host lower bounds where they apply; it is proved here for
positive hosts with constant 1 in `log₂` and makes the exponential barrier
of §3.1 precise in greedy form.)

### 3.4 The missing step for √n: greedy potential (C=2) [CONJECTURE, tested; C=1 refuted]

(A) would give `Ω(√n)` if `ΣU_i=O(k²)`. Data (`scripts/greedyU.py`,
`scripts/test_potential.py`, `scripts/testU_adversarial.py`,
`scripts/hillU.py`):

- Dyadic/interval/random hosts: `ΣU/k²≈0.43–0.79`.
- **C=1 versions are false.** Per-index `U_i≤2i−2` fails (adversarial random
  hosts, violation +7; `results/testU_adversarial.json`). `ΣU≤k²` fails:
  hill-climbing `ΣU/k²` from dyadic `c=64,J=5` reached ratio **1.17**
  (`n=225,k=60,ΣU=4211`, host saved in `instances/hillU_ratio_host.json`;
  this host has greedy independent set 60, so it is *not* a good host — it
  only refutes the lemma). The C=1 potential `S_i+R_i≤i²` fails on it by 787.
- **C=2 potential survives all tests.** Conjecture (★):
  `S_i+R_i ≤ 2i²−2i` for every descending-greedy index `i`.
  Tested on 301 hosts (dyadic, interval, 300 random, and the adversarial
  hillU host above): maximum excess `0`, attained only at `i=1`
  (`results/test_potential.json` plus the check recorded in §6).
  Per-step C=2 also fails in isolation (hillU host, transition at `i=29`:
  `U+1+gap=135` vs increment bound `116`, excess 19, covered by accumulated
  slack), so (★) needs a genuine slack-carryover argument — the initial
  slack is created by top-band picks (`U_j=j−1`, gaps empty, slack
  `∼t_1²`), and low picks (dyadic: `U+gap=48` vs C=1 increment `34` at
  `i=17→18`, `c=64,J=5`) spend it. **This slack lemma is the exact open step.**
- If (★) holds, then at `i=k`: `ΣU=S_k≤2k²−2k`, so by (A)
  `n≤2k²−k`, i.e. `k≥(1+√(1+8n))/4∼√(n/2)`, and `M_pos(n)≥k` gives
  **`Ω(√n)` with constant `1/√2`** (conjectured constant, not proved).

Attempts that fail and why (all recorded above): per-band internal bounds
(§3.1, exponential barrier (B)); top-band recursion on the standalone
truncated host (α can increase when top sums are deleted — matching-deletion
counterexamples in `scripts/test_injection.py`); first-blocker pair injections
`(p, pred(a+p))` (13–136 collisions on dyadic hosts, core odds all map to
`(39,39)` etc. — `scripts/test_injection.py`); per-index and C=1 potentials
(refuted hosts above). A successful proof of (★) must use that elements in
`(b_i,2b_i)` are blocked by picks *above* `2b_i` or are themselves picks, in a
global charging (empty pick-pair cells pay for concentrated cells such as
`(156,L_J)` in dyadic `c=40,J=3`, where 10 objects share one cell).

## 4. Task 3 — counterexample search for `o(√n)` [NUMERICAL / EXACT-finite]

Method (`scripts/search4.py`, `scripts/anneal4.py`): screening by greedy LB +
complement-colouring UB (`lb=ub` ⇒ exact); finalists exactified by capped
B&B/CP-SAT (`poslib.exact_alpha`). A candidate beats dyadic only if a verified
clique partition or exact `α` is smaller at the same `n`.

- **392 candidates** screened (`results/search4_families.json`): layered AP
  families `ρ∈{1.41,1.6,1.8,2,2.5,3}`, `σ∈{1.5,2,2.5,3}`, `J≤9`, residue-skip
  variant for `ρ<2`; geometric layer sizes (ratio 0.5–1.5, random AP offsets);
  random-density layers (60 trials); multi-endpoint (per-level) dyadic.
  Best by `ub/√n`: dyadic itself (`ρ=σ=2`, ratio 1.41; e.g. `c=24,J=5,n=85,M=13`
  EXACT, `c=40,J=9,n=221,ub=21`). Next: `ρ=1.8,σ=2,J=9,c=24` with sizes
  `[24,9,9,8,7,7,5,5,5,4]`, `n=84,lb=ub=13` EXACT — ties dyadic at one fewer
  element, no asymptotic gain (its layer sizes still sum to `Θ(c·J)` with
  `c≈2M`). Geometric-ratio layers: screening `lb` 115–352 (AP offsets destroy
  sum alignment). Random densities `0.3–0.7`: `ub` ≥18 at `n=145` rising to
  `>100` at `n≈400`. Per-level endpoints: `n=408,ub=37` (vs dyadic `M=30` at
  `n=400` [KNOWN R3]), confirming R3's multi-endpoint conclusion at larger `n`.
- **Annealing** (swap moves, score `10·UB+LB`, seeds dyadic/`ρ=1.8`):
  `n=101` (7619 iters), `n=84` (16818), `n=225` (3841), `n=161` (4908) —
  **no improvement**; best remained the seed with exact `M=15,13,23,18`
  respectively (`results/anneal4.json`). Heuristic label; absence of improvement
  is not a proof of optimality.
- Random subsets of `[N]`: top-band obstruction is decisive — a density-`p`
  subset of `[1..N]` contains `∼pN/2` elements `>N/2`, an independent set;
  layered random densities only help when densities are tuned to the dyadic
  AP alignment, recovering dyadic.

Conclusion of the search: no positive family with `M=o(√n)`, nor with
`M/√n` below dyadic's `√2`, was found at `n≤450`. Combined with §3.4 this
supports (but does not prove) `M_pos(n)=Θ(√n)` [CONJECTURE, as in R3-E].

## 5. What is proved / not proved, in one table

| Statement | Status |
|---|---|
| Dyadic clean `M=c/4+J+2` (exact, all `c≡0 mod4`, `J≥1`) | **[PROVED]** §2, verified 99 cases |
| `M_pos(n)=O(√n)` (all large `n`) | [PROVED] R3 padding + §2 sequence |
| Per-band `t_j≤m(t_{j−1}+1)`, `n≤k+ΣU_i` | **[PROVED]** §3.1–3.2 |
| `M(A)≥log₂(n+1)` for positive `A` | **[PROVED]** §3.3 (`n≤2^k−1`) |
| `U_i≤2i−2`; `ΣU≤k²`; C=1 potential | **Refuted** (explicit hosts, §3.4) |
| Potential (★) `S_i+R_i≤2i²−2i` ⇒ `Ω(√n)` | **[CONJECTURE]** tested 301 hosts; slack lemma open |
| `o(√n)` positive family | Not found (§4); none claimed |
| `M_pos(n)=Θ(√n)` | **[CONJECTURE]** (R3-E), evidence §3.4+§4 |

## 6. Reproducibility and files

Python 3.11.9, OR-Tools 9.15.6755. Workdir = this folder. `alpha_fast.py`,
`poslib.py`, `core.py` copied unmodified from Round 3 (provenance noted there).

```text
python scripts\dyadic_v2partition.py    (Task 4 proof check, 99 cases)
python scripts\dyadic_exact4.py         (greedy LB partitions, 42 cases)
python scripts\search4.py               (392 family candidates + exact finalists)
python scripts\anneal4.py               (4 annealing cases, no improvement)
python scripts\greedyU.py               (U_i statistics)
python scripts\testUlemma.py            (484 hosts; U_i bound: no violations there)
python scripts\testU_adversarial.py     (violations of per-index bound found)
python scripts\hillU.py                 (sumU/k^2 = 1.17 host; saves instances\hillU_ratio_host.json)
python scripts\test_potential.py        (C=1 potential on random/dyadic hosts)
python scripts\test_injection.py        (pair-injection collisions)
python scripts\test_Smapping.py         (S-object mapping collisions)
python scripts\inspect_partition.py     (dyadic greedy blocks -> valuation pattern)
```

Results: `results/*.json`. Instances: `instances/` (dyadic partitions,
finalists, hillU host). Experiment record:
`records/2026-12-15-round4-pos-lower-01.md`. `SHA256SUMS.txt` regenerated last.

**What this does not show:** no proof of `Ω(√n)` (the slack lemma in §3.4 is
open and is the precise blocker); no `o(√n)` construction (search is finite
and heuristic outside exactified finalists); dyadic exactness is for clean
parameters `c≡0 (mod 4)` only (other `c` have `[lb,ub]` from R3/greedy, not
closed here); `ρ<2` impossibility remains for complete level schemes only
(R3-E), not for arbitrary hosts.
