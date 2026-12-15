# Round 5 Track R5-D — potential (★) slack-carryover lemma for Ω(√n) positive hosts

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round5-potential/` only.
No Lean builds. Labels: **[PROVED]** = proved on paper here (finite instances
machine-checked). **[EXACT-finite]** = verified by direct computation on named
hosts. **[NUMERICAL]** = heuristic search/screening. **[CONJECTURE]** = stated
unproved lemma with the exact missing step named. **[KNOWN]** = R4/R3 values
cited, not re-proved.

## 0. Verdict

1. **Conjecture (★) is REFUTED [PROVED].** §4 gives an explicit infinite family
   of positive hosts (two top clusters + their cross-differences + a third
   cluster of picks) with
   `P_i := S_i+R_i = (s+3)a²+sa+a+s−1+s(s−1)/2` at `i=2a+s`, against the
   conjectured bound `2i²−2i`. For `s=a` the excess is
   `a³−(27/2)a²+(15/2)a−1`, positive for all `a≥16` (smallest verified case
   `a=s=16`: `n=304, k=48, P_48=5271 > 4512`, excess `759`) and
   `P_i/(2i²−2i) ~ a/18 → ∞`. **No quadratic bound `S_i+R_i ≤ αi²+βi+γ` holds
   for any `α,β,γ`**; the family gives `P_i ≥ i³/27` (at `s=a, i=3a`), so the
   exponent 3 is best possible for a pure `(S_i,R_i)` potential of this shape
   (a cubic upper bound would follow from the corrected conjecture (★★) in
   §5, §5.4). The slack-carryover programme for (★) therefore cannot work:
   per-step excess accumulates cubically, it is not a bounded overshoot
   against `~t_1²` initial slack. Mechanism: `U_p` counts *every*
   cross-difference element for *each* third-cluster pick `p`, although no
   such element has first blocker `p` (`c_p=0`). Interval counts `U_i`
   overcount first-blocker cells `c_i` by an unbounded factor.
2. **Corrected potential [CONJECTURE, extensively tested, proof open at one
   exact step].** Replacing `U_i` by first-blocker cell counts
   `c_i=#{a: first blocker of a is b_i}`:
   - **(★★)** `Σ_{j≤i} c_j ≤ C(i,2)` for all `i` — tight for the
     top-difference family (`Σc=C(k,2)` exactly, §5.3);
   - **(C-cell)** `c_i ≤ 2i−2` — holds on 312 hosts, max excess `−1`;
   - **(★T)** `T_i:=Σ_{j≤i}c_j+R_i ≤ i(i−1)` — holds on the same hosts.
   (★★) ⇒ (★T) ⇒ `n ≤ k(k+1)/2` ⇒ `M(A) ≥ (−1+√(1+8n))/2 ~ √(2n)`
   (§6), matching the dyadic upper bound's constant `√2` exactly at
   `n=2t²+4t+1`. The top-band case of (★★) is **[PROVED]** here by an
   injection into pick pairs (§5.2); the general induction step is open at
   the boxed inequality in §5.5, and two natural strengthening lemmas are
   **[REFUTED]** there (blocker-of-target injectivity; pair-map injectivity
   on dyadic hosts, multiplicity 16).
3. Unconditional status unchanged: `M(A) ≥ log₂(n+1)` for positive hosts
   **[PROVED]** (§2, re-verified independently), dyadic `O(√n)` **[KNOWN]**.
   `Ω(√n)` for arbitrary positive hosts remains open, now reduced to (★★)
   rather than (★).

## 1. Definitions (restated from POS-LOWER.md §3)

For finite `A ⊂ {1,2,…}`, `M(A)=α(G_A)`, `G_A` on `A` with edge `x≠y` iff
`x+y∈A`. `M_pos(n)=min_{|A|=n,A>0} M(A)`.

**Descending greedy.** Process `A` descending; pick `x` iff it is adjacent to
no earlier pick, i.e. `x+b∉A` for every earlier pick `b`. Picks are
`b_1>…>b_k` (`k` = greedy independent-set size, so `k≤M(A)`; `b_1=max A=:L`,
`b_2` is the second-largest element of `A`, since `b_2+L>L`).

**First blocker.** Every non-pick `a` has a first blocker `b_i` (`i` minimal
with `a+b_i∈A`; then `b_i>a`, the blocker being an earlier, larger pick),
and `z=a+b_i∈A∩(b_i,2b_i)`. For fixed `i`, `a↦a+b_i` is injective.

**Interval counts (Round 4).**
`U_i=#{z∈A: b_i<z<2b_i}`, `R_i=#{z∈A: z>b_i}`, `S_i=Σ_{j≤i}U_j`,
`P_i=S_i+R_i`, `g_i=#{z∈A: b_{i+1}<z<b_i}` (gap between consecutive picks),
`q_i=#{j<i: b_j≥2b_i}`.

**Conjecture (★) [now refuted].** `P_i ≤ 2i²−2i` for all `i`, i.e.
`slack_i:=(2i²−2i)−P_i ≥ 0`. At `i=k` this would give `n≤k+S_k≤2k²−k`
(assignment inequality (A) below), i.e. `k≥(1+√(1+8n))/4`.

**New in Round 5: first-blocker cells.**
`c_i=#{a∈A non-pick: first blocker of a is b_i}`,
`T_i=Σ_{j≤i}c_j+R_i`. The *successor* of a non-pick `a` is
`succ(a)=a+b_{f(a)}` (`f(a)` = first-blocker index); iterating `succ`
strictly increases and ends at a pick (the *final pick* of `a`).

## 2. Proved recursion pieces (independent re-verification)

All of §2 is **[PROVED]** on paper; every identity was also machine-checked
on 72 hosts (`scripts/verify_recursion.py`, `results/verify_recursion.json`:
dyadic, interval, the §4 family, top-difference, hillU host, 60 random hosts —
all checks pass, no errors).

**(A) Assignment inequality.** Non-picks with first blocker `b_i` inject
(via `a↦a+b_i`) into `A∩(b_i,2b_i)`, so `c_i≤U_i` and
`n = k+Σ_i c_i ≤ k+S_k`. ∎

**(R) Exponential bound.** A non-pick `>b_i` has blocker `>b_i`, hence index
`<i`; so `#{non-picks>b_i}≤Σ_{j<i}U_j=S_{i-1}` and, counting the `i−1` picks
above `b_i`,
`R_i ≤ (i−1)+S_{i-1} ≤ (i−1)+Σ_{j<i}R_j` (using `U_j≤R_j`).
Induction: `R_1=0`, `R_2=1` (only `b_1` exceeds `b_2`, as `b_2` is second-max);
if `R_j≤2^{j−1}−1` for `j<i` then
`R_i≤(i−1)+Σ_{j<i}(2^{j−1}−1)=2^{i−1}−1`. Hence
`n≤k+Σ_iU_i≤k+Σ_iR_i≤2^k−1` and **`M(A)≥log₂(n+1)`** for every positive host. ∎

**Increment identity.** `R_{i+1}=R_i+1+g_i` (the `+1` is `b_i` itself), so
`P_{i+1}−P_i = U_{i+1}+1+g_i`. (★) by induction would need this `≤4i`
(the increment of `2i²−2i`). Per-step this fails already on Round 4's hillU
host (`i=29→30`: `U+1+g=135>116`, excess 19, `results/inspect_profiles.txt`)
and massively on §4.

**Top band.** Let `t_1=|A∩(L/2,L]|`. Elements `>L/2` have pairwise sums
`>L`, so they are independent and are exactly the first picks
`b_1,…,b_{t_1}`. For `i≤t_1`: every `z>b_i` lies in the top band and
`z≤L<2b_i`, so `U_i=i−1`, `R_i=i−1`, `S_i=i(i−1)/2`,
`P_i=(i−1)(i+2)/2`, **`slack_i=(i−1)(3i−2)/2`** (in particular
`slack_{t_1}∼(3/2)t_1²`). This is the initial slack of Round 4 §3.4. ∎

**Cell basics.** `c_1=0` (no `a` has `a+L∈A`), `c_2≤U_2≤1`,
`Σ_i c_i=n−k`, and (same argument as (R) with `c` in place of `U`)
`R_i≤(i−1)+Σ_{j<i}c_j`. ∎

## 3. Why slack-carryover for (★) had to be examined at small `i`

On all Round 4 hosts the (★) excess is `≤−2` for `i≥2` and is maximised
trivially at `i=2` (`P_2≤2`). Slack is *created* quadratically inside the
top band (§2) and only spent when `U_{i+1}+g_i` is large. Two regimes can
spend it: (i) many gap elements `g_i` between consecutive picks, each
counted in `U_{i+1}` (if `<2b_{i+1}`) *and* in `R_{i+1}`; (ii) many
elements in `(b_{i+1},2b_{i+1})` counted in `U_{i+1}` although their first
blocker lies far above (they are not in `C_{i+1}`). Regime (ii) is the one
§4 amplifies without bound: a whole difference set `D` sits in
`(p,2p)` for *every* third-cluster pick `p`, so `ΣU` gains `|D|` per such
pick while `Σc` gains nothing.

## 4. Counterexample family refuting (★) [PROVED]

**Construction.** Integers `a≥4`, `1≤s≤a`, `M=10a²` (any `M` satisfying the
range inequalities below works; `M=10a²` is verified to satisfy them for
`a≥4`). Put

- `Low = {M+1+i : 0≤i<a}` ⊂ `(M, M+a]`,
- `High = {2M−a²+1+ja : 0≤j<a}` ⊂ `(2M−a², 2M]`,
- `D = {h−l : h∈High, l∈Low}` (cross-differences),
- `P2 = {⌊(M+a)/2⌋+1+t : 0≤t<s}` ⊂ `((M+a)/2, 5M/8]`,
- `A = Low ∪ High ∪ D ∪ P2`.

**Ranges.** `P2 < D < Low < High` (as intervals), all quantities disjoint:
`max P2 ≤5M/8 < min D = M−a²−a+1` (needs `3M/8>a²+a−1`);
`max D = M−a < M+1=min Low`; `max Low=M+a < 2M−a²+1=min High`
(needs `M>a²+a−1`); `min High > 5M/4` (needs `a²<3M/4+1`).
Cross-differences are all distinct: `(2M−a²+1+ja)−(M+1+i)=M−a²+(ja−i)`,
and `ja−i` is injective for `0≤i,j<a` (if `ja−i=j'a−i'` then
`(j−j')a=i−i'`, forcing `j=j', i=i'`); hence
`D=[M−a²−a+1, M−a]`, `|D|=a²`. So `n=a²+2a+s`.

**Greedy picks are exactly `High, Low, P2` (descending).**
- *Top (`High∪Low`).* Two distinct top elements sum to `>2M+2>max A=2M−a+1`,
  so `High∪Low` is independent; all `2a` are picks, first.
- *`D`.* `d=h−l⇒d+l=h∈A` with `l∈Low` an earlier pick: every `d∈D` is a
  non-pick, first blocker in `Low`.
- *`P2`.* Let `p∈P2`; earlier picks are `High∪Low` and larger `P2` elements.
  Against `v∈High`: `p+v>2M−a²+M/2+1>max A`. Against `v∈Low`:
  `p+v∈(3M/2, 5M/8+M+a]`, whose only `A`-elements are in `High`
  (`Low≤M+a<3M/2`, `D,P2≤M`), so `p+v∈A⇒p=h−v∈D`, contradicting
  `p≤5M/8<min D`. Against earlier `q∈P2`: `p+q∈(M+a,5M/4]`, containing no
  `A`-element (`Low≤M+a` excluded by strict `>`; `High>5M/4`; `D,P2<p+q`).
  Hence every `p∈P2` is a pick. ∎

**Exact potential at `i=2a+s`.** Write `U` sums over the three pick groups:
- `High` picks: `U` counts only `High` elements above, sum `=C(a,2)`.
- `Low` picks `l`: `(l,2l)` contains all of `High` (`2l>2M≥max High`)
  and `Low` elements above `l`: sum `=a²+C(a,2)`. Total top `S=2a²−a`.
- Each `p∈P2`: `(p,2p)` contains **all of `D`** (`p≤5M/8<min D`,
  `max D=M−a<2p` since `p>(M+a)/2`), **all of `Low`** (`2p>M+a≥max Low`),
  no `High`, and the `P2` elements above `p`. So
  `Σ_{p∈P2}U_p = s(a²+a)+C(s,2)`.
- `R_i=n−1=a²+2a+s−1` (`p_min` is the global minimum of `A`).

Therefore, exactly,
> `P_{2a+s} = (s+3)a² + sa + a + s − 1 + s(s−1)/2`.   (∗)

For `s=a` (`i=3a`): `P_i=a³+(9/2)a²+(3/2)a−1`, bound `2i(i−1)=18a²−6a`,
> `excess = a³ − (27/2)a² + (15/2)a − 1 > 0` for all `a≥16`,

and `P_i/(2i²−2i) ~ a/18→∞`, `P_i/i² ~ a/9→∞`. In particular
`P_i ≥ a³ = i³/27` along this sequence: **no bound `αi²+βi+γ` (any real
`α,β,γ`) holds for `S_i+R_i`, and exponent 3 is necessary.** The mechanism
is §3(ii): `c_p=0` for `p∈P2` (no element has first blocker in `P2`;
`Σc=a²` from `Low` cells only), yet each `p` contributes `≥a²` to `ΣU`.

**Machine verification** (`scripts/counterexample_family.py`,
`results/counterexample_family.json`; instances
`instances/star_refuting_a{16,17,18,20}.json`): picks exactly as claimed
for every tested `(a,s)`; e.g. `a=s=16: n=304, k=48, P_48=5271, bound 4512,
excess 759, ratio 1.168`; `a=s=40: n=1720, k=120, excess 42699, ratio 2.495`.
Formula (∗) is checked exactly in `scripts/verify_recursion.py` (item (vi)).

Remark. This host is *not* a counterexample to `Ω(√n)` for `M_pos`: its
greedy size is `k=3a≈3√n`, so `M(A)≥3√n`. It refutes the *lemma* (★) (and
every quadratic `(S,R)`-potential), not the √n theorem. The correct
charging must use `c_i`, not `U_i` — §5.

## 5. Corrected potential: first-blocker cells

### 5.1 Statements

> **(★★)** `Σ_{j≤i} c_j ≤ C(i,2)` for every `i`. **[CONJECTURE]**
> **(C-cell)** `c_i ≤ 2i−2` for `i≥2`. **[CONJECTURE]**
> **(★T)** `T_i=Σ_{j≤i}c_j+R_i ≤ i(i−1)` for all `i`. **[CONJECTURE]**

Implications (proved): (★★) at `i−1` gives
`R_i≤(i−1)+Σ_{j<i}c_j≤(i−1)+C(i−1,2)=C(i,2)`, so (★★)⇒(★T)⇒`Σc≤i(i−1)`.
(C-cell)⇒`Σ_{j≤i}c_j≤Σ(2j−2)=i(i−1)` (weaker than (★★) by factor 2).

### 5.2 Proved special case: the top band [PROVED]

**Lemma.** `Σ_{j≤t_1}c_j ≤ C(t_1,2)`. More generally, if `R_i=i−1` (all
elements `>b_i` are picks), then `Σ_{j≤i}c_j≤C(i,2)`.

*Proof.* Let `a` have first blocker `b_f`, `f≤i`, and target
`t=a+b_f∈A`. Then `t>b_f≥b_i`; under either hypothesis every element
`>b_i` (resp. `>L/2`) is a pick among the first `i` (resp. `t_1`) picks,
so `t` is such a pick, `t≠b_f`. Map `a↦{b_f,t}`, an unordered pair of
distinct picks. It is injective: `{b_f,t}` with `b_f<t` determines
`a=t−b_f`. Hence the count is at most the number of pairs. ∎

Verified in `scripts/topcell_injection.py` (32 hosts; tight at topdiff20:
`190=C(20,2)`; for the §4 family at `a=20`: `Σ_top c=400≤780`, the 400
cross pairs `{Low_i,High_j}`, all `Low-Low`/`High-High` pairs empty).

### 5.3 Numerical evidence [NUMERICAL / EXACT-finite]

- `scripts/test_cell_bound.py` (312 hosts: §4 family, dyadic, interval,
  hillU, 300 random, R4 finalists): `c_i−(2i−2)` max `−1`;
  `Σc−i(i−1)` max `−1`; `T_i−i(i−1)` max `0` (attained only at `i=2`);
  `R_i−i(i−1)` max `−1`. No violations. (`results/cell_bound_test.json`,
  `results/worst_cell_cases.json`.)
- Dyadic parameters (`scripts/dyadic_cell_ratio.py`): `Σc/C(k,2)` peaks at
  `0.941` (`c=64,J=9`-scale hosts, e.g. `c=32,J=7`: `128/136`), never exceeds
  1; `c_i/i` reaches `1.90` at `c=256` (so (C-cell) is asymptotically tight
  along dyadic lower picks, while per-index `c_i≤i−1` is false, excess +29
  in the 312-host scan).
- Top-difference family `A=S∪{u−v:u,v∈S,u>v}`, `S` random `t`-subset of
  `(M,2M]`, `M≫t²`: picks are exactly `S`, `Σc=|D|=C(t,2)` (t=20,40 exact;
  t=60: `−2` from two difference collisions). So the constant `1` in
  `C(i,2)` in (★★) is best possible. (`results/pairs_bound_test.json`.)
- Annealing (`scripts/anneal_cell.py`, objective final excess
  `Σc−C(k,2)`): from dyadic64,5 and topdiff30 seeds, 35s each — no positive
  excess found (topdiff seed itself sits at `−1`). Heuristic only.

### 5.4 Why (★★) is the right shape

(★★) is tight for top-difference hosts, gives the sharp dyadic constant
(§6), and implies a cubic upper bound for the original potential:
`U_j≤R_j≤C(j,2)` (by §5.1) ⇒ `S_i≤Σ_{j≤i}C(j,2)=C(i+1,3)` ⇒
`P_i≤C(i+1,3)+C(i,2)`. Against §4's `P_i≥i³/27`, exponent 3 for `(S_i+R_i)`
would then be exact.

### 5.5 Proof attempt and the exact open step

Induction on `i` for (★★) needs `c_{i+1} ≤ i + E_i`, where
`E_i=C(i,2)−Σ_{j≤i}c_j` is the accumulated slack. Decompose targets
`t=a+b_{i+1}` (`a∈C_{i+1}`) into pick targets `P` and non-pick targets `N`:
`|P|≤#{j≤i: b_j<2b_{i+1}}=i−q_{i+1}`. It therefore suffices to prove

> **[OPEN STEP]** `|N_{i+1}| ≤ q_{i+1} + E_i`,
> where `N_{i+1}` = #{a∈C_{i+1} : a+b_{i+1} is a non-pick},
> `q_{i+1}=#{j≤i: b_j≥2b_{i+1}}`, `E_i=C(i,2)−Σ_{j≤i}c_j`.

Two natural attacks on this step are **refuted by explicit hosts**:
- *φ-injectivity* (non-pick targets have distinct first blockers) is false:
  dyadic `c=64,J=5`, `i=20 (b=504)`: `|N|=31` targets share just two blockers
  (picks 1024, 1008), `scripts/test_phi_injectivity.py`.
- *Pair-map injectivity* `a↦(f(a),final(a))` (and variants `(f0,f1)`,
  `(f0,pred1)`, tested over 7 features × ordered pairs) is false on dyadic:
  best maps have multiplicity 16, using only 112 of 253 pairs for 202
  non-picks; collisions are paid for by 141 empty pairs
  (`scripts/test_pair_mappings.py`, `scripts/inspect_chain_collisions.py`;
  e.g. `(f,final)=(19,1)` has 16 preimages `a=48,80,…,272` with chains
  `a→a+1008→3104`). HillU host: max multiplicity 2, close to injective.

So a proof of the OPEN STEP must charge colliding targets to empty pick
pairs (`E_i`) and to the `q_{i+1}` large blockers `≥2b_{i+1}` — a genuine
slack-carryover, now at the level of cells/pairs rather than interval
counts. The §5.2 injection shows the mechanism exactly when targets stay
among picks; after the top band, targets land in earlier cells `C_f`,
and counting those landings against empty pairs is the missing lemma.

## 6. Conditional Ω(√n) assembly (from (★★), not from (★))

**Theorem (conditional on (★★)).** For every positive host `A`, `|A|=n`,
`M(A) ≥ (−1+√(1+8n))/2` (real bound; `M_pos(n)` at least the ceiling).
*Proof.* `n=k+Σc_j≤k+C(k,2)=k(k+1)/2` by (★★) at `i=k`; `k≤M(A)` since
greedy picks are independent. Solve `k(k+1)/2≥n`. ∎

Constants: lower bound `~√(2n)`. Upper bound **[KNOWN]** (R4 §2, dyadic
exact formula): for `c=4t, J=t`, `n=2t²+4t+1` and `M=2t+2~√(2n)`. At these
`n_t` the conditional lower bound is already exact: `k=2t+1` allows at most
`(2t+1)(2t+2)/2=2t²+3t+1<n_t`, so `k≥2t+2`. Hence (★★) ⇒
`M_pos(n_t)=2t+2` on the dyadic sequence and `M_pos(n)=Θ(√n)` with matching
asymptotic constant `√2` on both sides (upper for all large `n` by R3/R4
padding [KNOWN]). Under the weaker (C-cell) alone: `n≤k²`, `M_pos(n)≥√n`.

Unconditionally, what stands is `log₂(n+1) ≤ M_pos(n) ≤ O(√n)`; the √n
lower bound is exactly (★★) (equivalently, modulo §5.1 implications, the
OPEN STEP of §5.5).

## 7. Search summary (Task 3)

- **Analytic (decisive):** §4 family, found by targeting regime §3(ii)
  (maximise `U_p` over picks `p` whose cell is empty). Ratio
  `P_i/(2i²−2i)` unbounded (`1.168` at `n=304`; `2.495` at `a=40`).
  This supersedes Round 4's hillU host (ratio `1.17` for `ΣU/k²` at
  `n=225`; here `ΣU/k² ~ a/…` unbounded: `a=40` gives `ΣU=69540, k=120`).
- **Annealing for (★)** (`scripts/anneal_potential.py`): objectives based on
  max-excess/max-ratio are degenerate at `i=2` (excess `≤−2`, ratio `≤1/2`
  always) — early runs recorded this and were superseded (files removed).
  Fixed version (max over `i≥3`): dyadic64,5 seed, ratio objective, 25s,
  77k iters — no improvement over seed ratio `0.478`; seed
  `instances/star_refuting_a17.json` immediately exhibits excess `+1138`
  (`results/anneal_dyadic64_ratio25_v2.json`, `results/anneal_cex17_ratio_check.json`).
- **Annealing for (★★)** (§5.3): no positive excess found.
- Random/dyadic/interval/topdiff scans: (★) excess `≤−2` (`i≥2`) on all
  non-§4 hosts tested (§2, `results/profile_existing.json`); (★★)/(C-cell)/
  (★T) never violated (§5.3).

## 8. Files and reproducibility

Python 3.11, no external solvers needed. Workdir = this folder.

```text
python scripts\verify_recursion.py        (72 hosts: all proved pieces of Sec.2, cex formula (vi))
python scripts\counterexample_family.py   (Sec.4 family; saves instances/star_refuting_a{16,17,18,20}.json)
python scripts\profile_existing.py        ((star) profiles: dyadic/interval/hillU)
python scripts\inspect_profiles.py        (per-step excesses; hillU 29->30 excess 19)
python scripts\test_cell_bound.py         (312-host scan of (C-cell)/(starT)/(starstar) margins)
python scripts\worst_cell_cases.py        (worst cases attained at i=2)
python scripts\test_corrected_potential.py(cells vs U on named hosts)
python scripts\test_pairs_bound.py        (sumc<=C(k,2); topdiff tightness; chain multiplicities)
python scripts\test_phi_injectivity.py    (phi-injectivity refuted on dyadic)
python scripts\test_pair_mappings.py      (pair maps collide on dyadic, mult 16)
python scripts\inspect_chain_collisions.py(dyadic collision groups in detail)
python scripts\topcell_injection.py       (Sec.5.2 lemma, 32 hosts)
python scripts\dyadic_cell_ratio.py       (dyadic sumc/C(k,2) ratios, c_i/i -> 1.90)
python scripts\anneal_potential.py --seed-host dyadic:64,5 --objective ratio --seconds 25 --rng-seed 51 --tag dyadic64_ratio25_v2 --temp0 0.003
python scripts\anneal_cell.py --seed-host topdiff:30,50000,3 --objective final --seconds 35 --rng-seed 33 --tag topdiff30_final35 --temp0 2
```

Results: `results/*.json` (+ `inspect_profiles.txt`). Instances:
`instances/star_refuting_a*.json` (unique evidence for §4 at `a=16,…,20`;
all `a` regenerated deterministically by `counterexample_family.py`),
anneal best-hosts. Experiment record:
`records/2026-12-15-round5-potential-01.md`. `SHA256SUMS.txt` last.

**What this does not show:** no proof of `Ω(√n)` (blocked exactly at the
§5.5 OPEN STEP); (★★)/(C-cell)/(★T) are conjectures with numerical support
only, except the §5.2 top-band case; the §4 family says nothing against
`M_pos(n)=Ω(√n)` itself (its `M(A)≥3a`); whether `P_i=O(i³)` unconditionally
is open (it would follow from (★★), §5.4).
