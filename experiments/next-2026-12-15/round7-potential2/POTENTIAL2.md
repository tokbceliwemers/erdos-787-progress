# Round 7 Track R7-D — correct potential beyond cell-counting for Ω(√n) positive hosts

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round7-potential2/` only.
No Lean builds. R6 scripts copied by copy into `scripts/` (provenance §8).
Labels: **[PROVED]** = proved on paper here (finite instances machine-checked by
an independent verifier where stated). **[EXACT-finite]** = exact `M(A)` for
named hosts (CP-SAT `OPTIMAL`, or CP-SAT bound intervals where stated; witnesses
independently re-verified by naive pair-sum checks in `scripts/verify_r7.py`).
**[NUMERICAL]** = heuristic search/screening (greedy lower bounds `lb≤M(A)` are
rigorous as bounds, not exact values). **[CONJECTURE]** = stated unproved lemma
with exact missing step. **[NUMERICAL+SKETCH]** = finite data plus the R6-style
expectation calculation, not a complete asymptotic proof. **[KNOWN]** = R4/R5/R6
values cited, not re-proved.

## 0. Verdict

1. **Diagnosis (Task 1) [EXACT-finite].** The R6-D refuting hosts are *not*
   extremal and are not close to extremal. The smallest clean host
   (layered single, `s=20`, `n=268`, descending-greedy `k=21`) has
   **`M(A)=154`** (CP-SAT `OPTIMAL`), i.e. `M/√n=9.41`, `M/n=0.575`.
   Dyadic at `n≈261–287` has `M=23–24` (`M/√n≈1.41`, exact formula
   `M=c/4+J+2` **[KNOWN, R4]**). The layered host's `M` is **6.5× the dyadic
   value at essentially the same `n`**; `k=21` is an artefact of descending
   greedy on a sparse-range host (ascending greedy already gives `97`, local
   search `151`). Depth-2 hosts are worse: `M/n=0.95–0.98`. So R6-D refutes the
   *lemma* (★★), not `Ω(√n)`, exactly as R6-D §6 warned — now quantified exactly.
2. **No potential in `(c_j,b_j,k)` alone can work (Task 2) [PROVED modulo
   R6 scaling sketches].** Absolute-`b` weights are scale-vacuous (§3.1,
   **[PROVED]** by the scaling argument). Rank-only weights `Σc_j·w_j≤C(k,2)`
   must have `w_j=j^{-p}` with `p≥2` (depth-2), `p>2` (depth-3 sketch), in
   general super-polynomial decay — and then `n≤C(k,2)/w_k` is super-polynomial
   in `k`, giving no `Ω(√n)` (§3.2). Ratio weights `(b_j/L)^α`, entropy
   `Σlog(1+c_j)`, distinct succ-targets, chain-depth weights all either fail
   asymptotically on depth-`d` layered families (finite ratios §3.3–3.5,
   crossing estimates labelled sketch) or are vacuous as implications.
   Distinct-differences potential `|D(A)|≤C(k,2)` is **refuted already by
   dyadic** (ratio up to `54`) **[EXACT-finite]**.
3. **Correct two-parameter form (Task 2) [CONJECTURE, tested].** The form that
   survives every family is
   **(★★α)** `Σc_j ≤ C(α,2)`, equivalently `n≤α(α+1)/2`, α=`M(A)`,
   and its strengthening **(★★2)** `Σc_j ≤ C(k,2)+k(α−k)`.
   (★★α)⇒`M_pos(n)≥(−1+√(1+8n))/2∼√(2n)` with dyadic-matching constant
   **[PROVED arithmetic]**; it is tight *only* at dyadic (ratio `0.94`, all
   other tested families `≤0.25`). But (★★α) is essentially a restatement of
   the theorem: the pair-map collision lemma for a *maximum* (not merely
   maximal) independent set is exactly the missing step (§3.6, boxed).
4. **Band recursion alone cannot prove `n=O(m²)` (Task 3) [PROVED for the
   relaxation].** Matching-deletion and low/high lemmas are proved (§4), but
   explicit band sequences (`t_j≡m`, `t_j≈m^{j/2}`) satisfy *all* band-size +
   max-degree inequalities derived, with `Σt_j/m²→∞` (§4.3, machine-checked).
   Two auxiliary conjectures that *would* close it — **(BC1)** `α≥J` (number of
   nonempty dyadic bands) and **(BC2)** `t_j≤Cα` — are tested: BC1 survives all
   exact tests (min `α−J=0`, powers of two); **BC2 with `C=2` is REFUTED**
   **[EXACT-finite via CP-SAT bound]**: two-band host `Z∪X`, `|X|=200` in band 2,
   `α≤78`, so `t_2>2α`. BC2 with `C=3` is unresolved (larger scaled instances
   have ratio intervals straddling 3).
5. **No `o(√n)` layered counterexample (Task 4) [EXACT-finite + NUMERICAL].**
   Huge-ambient-`M₀` layered families (the R6 ones) have `α/√n→∞`
   (`α/n→0.58` single, `0.89` depth-1-multi, `0.95` depth-2, `0.96` depth-3 new
   here). Moderate-`M₀` layered families (190 candidates, `n≤454`, random /
   greedy-Sidon / AP `S`, depths 1–2) all have rigorous greedy `lb/√n≥1.67`;
   exactified leaders have `α/√n=2.65–3.41` vs dyadic `1.41`. Deeper layering
   moves `α/n` *up*, opposite to a counterexample. **Ω(√n) remains open,
   neither proved nor refuted; the layered/cell route to a counterexample is
   dead for the tested parametrisations.**

Unconditional status unchanged: `log₂(n+1)≤M_pos(n)` **[KNOWN, R4]**,
`M_pos(n)=O(√n)` **[KNOWN]**. Nothing here improves the unconditional bound;
§3.6/§4.4 name the exact lemmas that would.

## 1. Definitions (restated)

For finite `A⊂{1,2,…}`, `M(A)=α(G_A)`, `G_A` on `A` with edge `x≠y` iff
`x+y∈A`. `M_pos(n)=min_{|A|=n,A>0}M(A)`. Descending greedy picks
`b_1>…>b_k` (`k≤M(A)`); `c_j` = size of first-blocker cell `C_j`;
`Σc_j=n−k`. Successor `succ(a)=a+b_{f(a)}`; chain depth = iterations to a pick.
Magnitude bands from `L=max A`: `T_j=A∩(L/2^j,L/2^{j−1}]`, `t_j=|T_j|`,
`J` = number of nonempty bands. Dyadic family and exact `M=c/4+J+2` as in R4 §2.
All other notation as in R5/R6 (`E_i`, `q_{i+1}`, excess_open).

## 2. Task 1 — diagnosis: layered hosts have huge M(A), dyadic is the comparator

### 2.1 The `n=268` confusion, resolved

Prompt's tentative comparison mixed three different numbers. Correct ones:

| host | n | k_desc (greedy) | asc greedy | **M(A) exact** | M/√n | M/n |
|---|---|---|---|---|---|---|
| dyadic c=40,J=11 | 261 | 23 | 23 | **23** (=40/4+11+2 ✓) | 1.42 | 0.088 |
| dyadic c=44,J=11 | 287 | 24 | 15 | **24** (=44/4+11+2 ✓) | 1.42 | 0.084 |
| layered single s=20 (R6) | 268 | 21 | 97 | **154** | 9.41 | 0.575 |

`[EXACT-finite]` CP-SAT `OPTIMAL` for all three (`results/diag1_exact.json`);
dyadic values match R4 formula independently. At `n=268` dyadic interpolation
(`√(2n)=23.2`) is right: the nearest dyadic hosts bracket `n=268` with
`M=23,24`. The layered host at the same `n` has `M=154≈6.5×` that. **The
layered host is not extremal; it is a bad host (large M) whose descending
greedy is exceptionally bad.** R6-D §6's ascending-greedy remark (`97`) was
already a lower bound `M≥97`; exact `154` is larger (local search found `151`).

Why is descending greedy so bad there? `max A≈1.25×10⁸` while `n=268`:
the host lives in a huge sparse range (`M₀=s⁶`), so most pair sums miss `A`.
Descending greedy picks the sparse top cluster `S` (20 elements) and `p`,
then everything else is blocked; ascending greedy picks almost all the low
elements first. Edge breakdown on the s=20 host **[EXACT-finite]**
(`scripts/edge_breakdown.py`): 1694 edges, `davg=12.6`; by succ-depth class
(0=picks,1=D,2=X): `(0,1)=190,(0,2)=57` are exactly the first-blocker edges,
`(1,1)=1140` D–D edges, `(1,2)=307`, **`(2,2)=0` — X is independent in this
instance** (hence `M≥|X|=57` from X alone; the optimum mixes classes).
The `(2,2)=0` pattern recurs in depth-2 instances (no edges within the deepest
class, none between deepest two classes; §5) — an empirical feature of these
random huge-`M₀` instances, *not* claimed as a theorem.

### 2.2 All saved R6-D instances, exact M(A)

`[EXACT-finite]` CP-SAT `OPTIMAL` in every row (`results/diag_exact_all.json`,
`results/diag_depth2_t20.json`); witnesses re-verified naively
(`scripts/verify_r7.py`, `results/verify_r7.json`).

| instance | n | k_desc | asc | **M(A)** | M/√n | M/n | edges |
|---|---|---|---|---|---|---|---|
| layered_single_s20 | 268 | 21 | 97 | **154** | 9.4 | 0.58 | 1694 |
| layered_single_s30 | 627 | 31 | 198 | **378** | 15.1 | 0.60 | 6021 |
| layered_single_s40 | 1102 | 41 | 316 | **684** | 20.6 | 0.62 | 14619 |
| depth1multi_t20 | 1260 | 40 | 1009 | **1122** | 31.6 | 0.89 | 5834 |
| depth1multi_t30 | 3219 | 60 | 2899 | **2927** | 51.6 | 0.91 | 21477 |
| depth2_t16 | 3468 | 48 | 3352 | **3358** | 57.0 | 0.97 | 8723 |
| depth2_t20 | 7876 | 60 | 7704 | **7711** | 86.9 | 0.98 | 21186 |

Greedy clique-cover upper bounds (155, 388, 692, 1128, 2944, 3360) are within
1–8 of the optima, corroborating CP-SAT. **Conclusion for Task 1:** on every
saved refuting host, `M(A)` is between `6×` and `60×` the dyadic value at the
same `n` (in `M/√n` terms). These hosts refute (★★) *as a statement about
descending-greedy cells*; they say nothing against `M_pos(n)=Ω(√n)`.

## 3. Task 2 — candidate potentials

Fit data: `results/potentials_fit.json` (21 hosts: dyadic grid, intervals,
R5 cex, topdiff, layered single/depth1/depth2/depth3, scaled dyadics; exact α
where `n≤1600`). Ratios below are `Φ/C(k,2)` unless stated.

### 3.1 Absolute-`b` weights are scale-vacuous [PROVED]

**Lemma.** For `λ≥1`, `λA` has the same `n,k,c_j,α` and graph as `A`, but
`b_j→λb_j`. Hence for any weight `w(b)→0` as `b→∞` (e.g. `1/log₂(2+b)`,
`1/√b`, `1/b`), `Σc_jw(b_j)` can be made arbitrarily small at fixed
`(n,k,α)` by scaling. A bound `Σc_jw(b_j)≤C(k,2)` therefore cannot imply any
bound `n≤F(k)`. ∎

Data: dyadic(64,5) `w_logb/C(k,2)=0.097`; `×1000`: `0.043`; `×10⁶`: `0.028`
(same `n,k,α,Σc`). Any correct potential must be scale-invariant: depend on
`b_j` only through ratios (`b_j/L`, `b_j/b_{j−1}`), ranks, cell sizes, chain
structure, or `α`.

### 3.2 Rank weights `Σc_j/j^p` — finite fit, asymptotic death

Finite ratios `Σc_j/j /C(k,2)`: dyadic `0.02–0.15`, layered single `0.09–0.14`,
depth1-multi `0.06–0.07`, depth2 `0.086–0.096`, depth3(t8) `0.065`, interval
`≤0.01`, topdiff `0.05–0.09`. All `≤0.15` on tested hosts. `Σc_j/j²` ratios
`≤0.031`. So at tested scales both weighted bounds hold with room.

Asymptotics kill them. Depth-2 (R6 §5.3 **[NUMERICAL+SKETCH]** in R6,
reconfirmed here §5): level-2 cells total `≈0.049t⁴` at ranks `j≈2t..3t`,
`k=3t`. Contribution to `Σc_j/j^p` is `≈0.049t⁴/(3t)^p`; to stay `≤C(k,2)≈4.5t²`
needs `p≥2`. Depth-3 (new here, §5: level-3 total `~ct⁵` at ranks `≈3t..4t`)
needs `p>2` by the same calculation (coefficient small, `c≈0.008` at `t=10`,
so crossing is at large `t`). In general:

**Tradeoff lemma [PROVED, conditional on depth-d scaling].** Let
`Φ_w=Σw_jc_j` with `w_j` nonincreasing, `w_1=1`. If `Φ_w≤C(k,2)` holds on all
hosts, then applying it to depth-`d` families (`Σc≈c_dt^{d+1}`, `k≈(d+1)t`,
most cells at rank `Θ(k)`) forces `w_k=O_d(k^{1−d})` for every fixed `d`;
`w_k` decays faster than any polynomial. The best implication
`Σc_j≤Φ_w/w_k` then gives `n=O(k²/w_k)` super-polynomial in `k`, i.e. only a
sub-polynomial lower bound on `k` — never `Ω(√n)`. ∎ (algebra)

So rank weights either are refuted (slow decay) or vacuous (fast decay).
This is a *proof that no rank-only weight works*, modulo the depth-`d`
expectation sketches (R6 §5.2–5.3 method; depth-3 here is numerical).

### 3.3 Ratio-to-max weights `Σc_j(b_j/L)^α` and `(b_j/b_{j−1})` weights

Finite: `Σc_j(b_j/L)/C(k,2)`: dyadic `0.10–0.25`, topdiff `0.67` (**max**),
layered single `0.63–0.65`, depth1-multi `0.22–0.31`, depth2 `0.19–0.25`,
depth3 `0.09`, interval `0.01–0.05`. Squared ratio much smaller.
Depth-2 scaling: deepest picks have `b/L≤1/12`, weight `~1/20`, contribution
`≈0.049t⁴/20≈0.0025t⁴` vs `C(k,2)≈4.5t²`: ratio `≈0.00055t²`, crosses 1 at
`t≈43` **[NUMERICAL+SKETCH estimate]**. Larger `α` delays crossing by
`12^α` but makes dyadic low picks' weights `(b/L)^α` exponentially small in
`J`, so the bound becomes vacuous exactly on the tight family. The small-ratio
cells are precisely those with `a<b_j` small — bounding them needs recursion
on scale (§4), not a weight.

### 3.4 Entropy `Σlog₂(1+c_j)` — holds on tests, vacuous as implication

Ratios `Σlog₂(1+c_j)/C(k,2)≤0.47` on all tested hosts; also
`Σlog₂(1+c_j)/(k log₂(k+1))≤0.90` (dyadic `0.44–0.63`, topdiff `0.70–0.74`,
depth2_t16 `0.904`). Depth-2 scaling: mean `log c_j∼2log t`, so
`Σlog(1+c_j)/(klog k)→2` **[SKETCH]** — even the `klogk` form fails
asymptotically. Independently **[PROVED]**: `Σlog(1+c_j)≤C(k,2)` alone allows
one cell `c_j≈2^{C(k,2)}`; with only `c_j≤b_j−1` (interval size) also allowed,
it implies no polynomial `n(k)` bound. Entropy is the wrong shape.

### 3.5 Distinct targets, distinct differences, chain-depth weights

- **Distinct succ-targets** `|{succ(a)}|/C(k,2)`: dyadic `0.54–0.84`, layered
  `0.36–0.51`, depth2_t16 `0.51`. Depth-2 scaling `≈0.16t³/4.5t²≈0.036t`
  crosses 1 at `t≈28` **[SKETCH]**. Also targets `≤n` always, so a bound on
  targets never bounds `n` (multiplicity unbounded across cells).
- **Distinct differences** `|D(A)|/C(k,2)`: dyadic up to **`54.4`**,
  topdiff_t40 **`274`**, depth1multi_t20 **`808`**, depth2_t12 **`995`**
  **[EXACT-finite refutation]** of `|D(A)|≤C(k,2)`. Note `|D(A)|≥n−1` always
  (`L−a_i` distinct) **[PROVED]**, so a bound `|D(A)|≤poly(k)` *would* give the
  theorem — it is simply false on dyadic, the tight family.
- **Chain-depth weight** `Σ_a(1/(1+depth(a)))/C(k,2)`: `0.20–0.34` dyadic,
  `0.55` depth2_t12, `0.83` depth2_t16, `0.54` layered_single_s20. Depth-2
  scaling: deepest class (depth 3, weight 1/4) alone gives ratio
  `≈0.0027t²`, crossing at `t≈19` **[SKETCH]**. Weighting by depth cannot
  fix depth-`d` (deepest weight `1/(d+1)`, mass `t^{d+1}`).

### 3.6 The two-parameter potential (★★α)/(★★2) — correct shape, missing collision lemma

> **(★★α)** `Σ_{j≤k}c_j ≤ C(α,2)` for every positive host, α=`M(A)`.
> **(★★2)** `Σ_{j≤k}c_j ≤ C(k,2)+k(α−k)`.

**[PROVED arithmetic]** (★★α) ⇔ `n≤α(α+1)/2` ⇒
`α≥(−1+√(1+8n))/2∼√(2n)`, matching dyadic's constant `√2` exactly as (★★) did.
(★★2)⇒(★★α) since `C(α,2)−[C(k,2)+k(α−k)]=C(α−k,2)≥0`.
**Fit [EXACT-finite]** (`results/star_alpha_fit.json`, 40+ hosts incl. all above
with optimal α): `Σc/C(α,2)` max **`0.941`** (dyadic c40,J11), next dyadic
`0.933,0.929`; *every* non-dyadic family `≤0.25` (moderate layered `0.16–0.25`,
interval `≤0.07`, topdiff `≤0.03`, layered/depth `≤0.05`, cex `≤0.02`).
(★★2) slack `Σc` vs RHS: minimum slack `4` (dyadic c16,J3), all positive.
So both survive all tests and are tight only where `α=k` (dyadic), as they must be.

**Proof attempt and exact gap.** Let `I` be a *maximum* independent set,
`|I|=α`. For `a∉I` choose neighbour `i(a)∈I` (`a+i(a)∈A`, exists by maximality),
iterate `succ_I`. Chains end in `I` (`final(a)`). Map `a↦{i(a),final(a)}`
(same map as R5 §5.5, now for `I` instead of greedy picks).
- If `final(a)∈I` step-1 targets only, map is injective (pair determines `a`).
- Collisions: R5 showed multiplicity 16 for greedy `I` on dyadic (where
  `I`=greedy=`α`, yet counting holds because many pairs are unused).
For greedy `I` on depth-2 hosts the map's codomain budget `C(k,2)` is simply
too small — collisions are unavoidable and (★★) fails. For maximum `I` the
budget is `C(α,2)`. The needed statement is:

> **[MISSING LEMMA — collision charging for maximum I]** Let `I` be maximum
> independent, `succ_I` chains as above, `μ_p` = multiplicity of pair
> `p={i,z}` under `a↦{i(a),final(a)}`. Then
> `Σ_p(μ_p−1)_+ ≤ #{unused pairs}` — equivalently the map can be chosen
> (choice of `i(a)` per `a`, and/or `I` extremal among maximum sets, e.g.
> lex-maximum) so that total multiplicity excess is paid by unused pairs.
> Maximum (not maximal) is essential: greedy `I` is maximal and fails.

No proof of this lemma is claimed. Note (★★α) is *equivalent* to the desired
theorem (`n≤α(α+1)/2`), so this is a reformulation with a concrete target —
the collision groups have distinct intermediate succ-nodes (distinct elements
of `A`), which is the extra structure a proof must exploit (each collision
group of size `r` consumes `r` distinct chain nodes in other cells, whose own
pairs must be distinct by the same token — a global injection into
`{(i,z,node)}` triples bounded by `C(α,2)` would need a second counting pass).
This is the most promising exact open step identified in R7-D.

## 4. Task 3 — direct recursion on the maximum element / band-pair counting

### 4.1 Proved lemmas

Let `m=M(A)`, `T_j,t_j` as in §1, `t_0=0`.

**(B) [PROVED, R4]** `t_1≤m`, `t_j≤m(t_{j−1}+1)`. (Internal graph on `T_j` is
union of `t_{j−1}` matchings, `Δ≤t_{j−1}`, colourable with `t_{j−1}+1` colours.)

**(MD) Matching deletion [PROVED].** Split at `L/2`: `A'=A∩[1,L/2]`.
`G_A[A'] = G_{A'} ∪ M`, `M` = union of `t_1` matchings (pairs in `A'` summing
to each `z∈T_1`). Hence `m ≥ α(A')/(t_1+1)` and `m≥t_1`.
*Proof.* Take max independent `I'` in `G_{A'}`; `M[I']` has `Δ≤t_1`, colour
with `t_1+1` colours, largest class is independent in `G_A[A']`. ∎
*Why this alone fails:* induction `f(n)≥c√n` would need
`max(a, c√(n−a)/(a+1))≥c√n` for all `a=t_1`; adversary balances at
`a≈(cn)^{1/4}`, value `≈n^{1/4}`. The `(t_1+1)` loss is the obstruction
**[PROVED algebra about this recursion]**.

**(LH) Low/high split [PROVED].** For `j≥2`, `Z=T_{j−1}`, `a=min Z`, `b=max Z`
(if `Z=∅`, `T_j` independent). For `x∈T_j` put `x` in LOW if `x<a/2`, HIGH if
`x>b/2`, MID otherwise. LOW and HIGH are each independent in `A` (pair sums
`<a` resp. `>b`, while pair sums of `T_j` elements lie in `T_{j−1}`'s interval,
whose `A`-elements are exactly `Z`). Hence `m≥max(|LOW|,|HIGH|)`, and
MID `⊆[a/2,b/2]`, an interval of length `(b−a)/2`. ∎
This is the interval-geometric input that pure Δ-counting lacks; the gap is
MID when `Z` is sparse in `[a,b]` but `T_j` concentrates in `[a/2,b/2]`
(e.g. `Z={L/2+1,L}`, MID = whole band; then 2 matchings, bipartite, `α≥t_j/2`).

**(CL) Clique-size bound [PROVED].** A clique in `G[T_j]` (`j≥2`) has size
`s≤(t_{j−1}+3)/2`: its `2s−3` chain pair-sums
`x_1+x_2<x_1+x_3<…<x_1+x_s<x_2+x_s<…<x_{s−1}+x_s` are distinct elements of
`T_{j−1}`. ∎ (Improves Δ-bound factor by ~2 for clique-cover arguments; not
enough alone, §4.3.)

**Pair-band Δ bound [PROVED].** For `U_j=T_j∪T_{j+1}`, `Δ(U_j)≤t_{j−1}+2t_j+1`
(neighbours of `T_{j+1}` vertices: in `T_{j+1}` via `T_j` sums `≤t_j`, in
`T_j` via `T_{j−1}∪T_j` sums `≤t_{j−1}+t_j`; neighbours of `T_j` vertices
similarly fewer). Since `α(U_j)≤m`:
`t_j+t_{j+1} ≤ m(t_{j−1}+2t_j+2)`. ∎

### 4.2 Two band conjectures that would close the proof

> **(BC1)** `m ≥ J` (α at least the number of nonempty dyadic bands).
> **(BC2-C)** `t_j ≤ C·m` for all `j`.

**[PROVED]** BC1 + BC2-C ⇒ `n=Σt_j ≤ C·m·J ≤ C·m²` ⇒ `M_pos(n)≥√(n/C)`.
BC1+BC2-2 would give constant `1/√2`; BC2-3 gives `1/√3`.

**Test results.** (`results/band_conjectures.json`, 26 hosts with exact α;
`results/twoband_*.json`.)
- BC1: `α−J≥0` on **all** exact hosts (min `0` at powers-of-two, where `α=J`;
  dyadic `α−J=1…11`); also `desc`-greedy picks ≥1 per band is **false**
  (interval: bands 3+ have zero desc picks; dyadic low bands zero) — BC1, if
  true, needs a non-greedy independent set. **[CONJECTURE, unrefuted]**
- BC2-2: **REFUTED [EXACT-finite via CP-SAT bound].** Two-band host
  `A=X∪Z`, `X=(200,400]` (`t_2=200`), `Z` = 20 random elements of `(400,800]`
  (seed 11 sequence in `scripts/twoband_scan.py`, saved
  `instances/twoband_Zrand20_L800.json`): CP-SAT gives `α∈[72,78]`
  (feasible witness 72 verified; solver bound 78), so `t_2=200>2·78≥2α`.
  Companion `|Z|=50`: `α∈[71,82]`, `t_2=199>164`. (Greedy clique-cover
  certificates only reached 108/110 blocks — the `<100` certificate needed for
  an independent proof was *not* found by 302 random orders; the refutation
  rests on the CP-SAT branch-and-bound bound, the same standard as R4's exact
  values.) Note the *same* hosts are far from extremal for `M_pos` (`α/√n≈5`):
  BC2-2 fails as a lemma, not as a route to `o(√n)`.
- BC2-3: unresolved. At `L=800` ratio `t_2/α≤2.78<3` (from LB witnesses);
  cex family ratio `t_2/α=(a+1)/(a/2+3)→2` from below as `a→∞` (exact
  `α=a²/2+3a` observed to `a=80`, `t_2/α=1.88`); scaled random two-band hosts
  (`L=2000,4000`) have ratio intervals `[2.5,3.9]`, `[2.7,5.3]` (CP bound/LB)
  straddling 3 (`results/twoband_scaling.json`). **[CONJECTURE/open]**

### 4.3 Band-size + Δ counting cannot suffice [PROVED relaxation]

The sequences in `results/band_relaxation.json` (machine-checked) satisfy
(B), the pair-band bound, `t_1≤m`, and interval-length feasibility
(`L≥max_j t_j2^{j−1}`) with `Σt_j/m²` arbitrarily large, e.g. `m=20`:
`t_j≡20, J=200` gives `Σt=4000=10m²` and satisfies both bounds;
`t_j=m^{j/2}` (`j≤12`) gives `Σt≈8.2×10⁷≈2×10⁵·m²`.
Hence **no argument using only band sizes and Δ-colouring bounds can prove
`n=O(m²)`** — it must use reflection geometry (LH/MID structure, §4.1) or
BC1-type input. Conversely BC1 is essentially sharp: dyadic has
`J≈m−c/4`, powers-of-two have `J=m`.

### 4.4 Exact missing step for the recursion route

> **[MISSING]** Either (i) BC1 (`m≥J`), or (ii) a MID lemma: for
> `X=T_j`, `Z=T_{j−1}` with LOW/HIGH as in (LH),
> `α(G[X]) ≥ max(|LOW|,|HIGH|, |MID|/h(|Z|))` with `h` such that maximising
> `Σt_j` subject to (B),(LH),(ii) and `t_1≤m` yields `Σt_j=O(m²)`.
> The random two-band hosts of §4.2 show `h(20)≥3`-ish is needed
> (`|MID|≈180`, `α≈75`), so (ii) must use that MID pair-sums lie in the
> *specific* set `Z`, not just `Δ≤|Z|`.

## 5. Task 4 — counterexample direction: layered families optimised for small M(A)

### 5.1 Huge-ambient families move the wrong way [EXACT-finite instances]

New depth-3 generation (`scripts/scaling_hugeM.py`, sequential lemma of R6
§5.1 applied levelwise; `verify_claimed` passed) plus R6 families, all
CP-SAT `OPTIMAL` (`results/scaling_hugeM.json`):

| family | t | n | k_desc | Σc | **M(A)** | M/√n | M/n |
|---|---|---|---|---|---|---|---|
| single | s=24 | 397 | 25 | 372 | 229 | 11.5 | 0.58 |
| depth1-multi | 15 | 408 | 30 | 378 | 335 | 16.6 | 0.82 |
| depth2 | 12 | 1266 | 36 | 1230 | 1200 | 33.7 | 0.95 |
| depth3 (new) | 8 | 679 | 32 | 647 | 638 | 24.5 | 0.94 |
| depth3 (new) | 10 | 1507 | 40 | 1467 | 1451 | 37.4 | 0.96 |

`Σc` grows super-quadratically in `k` (depth-3 level totals at t=10:
`[136,472,814]`, total `1467` vs `C(40,2)=780`) while `M(A)≈n`. **Scaling
answer: `M(A)/√n→∞` along these families (already `86.9` at depth2_t20);
deeper layering increases `M/n` toward 1.** The would-be mechanism
(`n≈t^{d+1}`, `k≈(d+1)t`, `M≈k`) fails because `M≠k`: the deepest level class
is (in these instances) independent and of size `Θ(n)` (§2.1 edge breakdown;
depth2_t16: depth sizes `[48,120,601,2699]`, no edges within/between the top
two depth classes — **[EXACT-finite]** on that instance). Asymptotically this
is the R6 expectation picture run in reverse: with `M₀` a large polynomial in
`t`, unintended sum-hits are `o(n)` beyond forced/telescoping edges
(`davg=2.2–5.4` computed), so Turán/Caro-type bounds already give
`M≥n/(davg+1)≫√n` on the computed instances **[NUMERICAL+SKETCH for the
asymptotic statement; EXACT-finite per instance]**.

### 5.2 Moderate-ambient optimisation: still ≥2× dyadic [EXACT-finite + NUMERICAL]

190 candidates (`scripts/scan_moderate.py`): `S` random / greedy-Sidon / AP in
`(M₀,2M₀]`, `M₀∈[10s,64s²]`, depths 1–2 (sequential construction), `n≤454`
screened by greedy LB (desc/asc, rigorous `lb≤M(A)`) and greedy clique-cover UB:

- **No candidate has `lb/√n<1.6` at `n≤450`**; minimum `lb/√n=1.673`
  (`s=20,M₀=40s,depth1,n=280,lb=28`). Since `lb≤M(A)`, **none of the 190 beats
  dyadic (`1.41`)** — screening alone excludes them as counterexamples.
- Exactified leaders (`scripts/exactify_moderate.py`, CP-SAT; instances +
  witnesses saved, §8): `α/√n = 2.65, 2.68, 2.80, 2.86, 3.21, 3.22, 3.41`
  (7 `OPTIMAL`), and one `FEASIBLE` (`n=431, α≥76`, ratio `≥3.66`).
  Moderate `M₀` does reduce `α/n` to `0.20–0.32` (vs `0.58–0.98` huge-`M₀`)
  by forcing sum coincidences, but `α/√n` stays ≈2–2.4× dyadic.
- Dyadic controls in the same screen: `ub/√n=1.410–1.413` with `lb=ub=M`.

**Verdict Task 4:** no `o(√n)` family found; the layered direction is
*refuted as a counterexample route* for both huge and moderate ambient
parameters in the tested ranges. A hypothetical `o(√n)` family would need
sum-dense structure at every scale simultaneously (dyadic-like AP alignment)
while keeping band counts `J≫m` or band sizes `t_j≫m` — exactly what BC1/BC2
testing (§4.2) probes and finds only mild violations (`t_2/α≈2.8` two-band).

## 6. Status table

| Statement | Status |
|---|---|
| Layered s20: `k_desc=21` but `M(A)=154` (6.5× dyadic at same n) | **[EXACT-finite]** §2 |
| All saved R6 instances exact `M(A)` (`α/n` 0.58–0.98) | **[EXACT-finite]** §2.2 |
| Absolute-`b` weighted potentials imply `n(k)` bound | **Refuted [PROVED]** scaling §3.1 |
| Rank weights `j^{-p}`, `p<2` (any) / fixed `p` (depth-d) | **Refuted [NUMERICAL+SKETCH]** §3.2 |
| Entropy / succ-target / chain-depth potentials ≤`C(k,2)` asymptotically | **Refuted [NUMERICAL+SKETCH]** §3.4–3.5; vacuous regardless **[PROVED]** |
| `|D(A)|≤C(k,2)` | **Refuted [EXACT-finite]** dyadic ratio 54 §3.5 |
| (★★α) `Σc≤C(α,2)`, (★★2) `Σc≤C(k,2)+k(α−k)` | **[CONJECTURE]** tested, tight only dyadic §3.6 |
| Matching-deletion, low/high, clique-size, pair-band lemmas | **[PROVED]** §4.1 |
| Band-size+Δ counting ⇒ `n=O(m²)` | **Refuted [PROVED relaxation]** §4.3 |
| (BC1) `α≥J` | **[CONJECTURE]** unrefuted on exact tests §4.2 |
| (BC2-2) `t_j≤2α` | **Refuted [EXACT-finite, CP-SAT bound]** §4.2 |
| (BC2-3) `t_j≤3α` | **Open** (intervals straddle 3) §4.2 |
| `o(√n)` layered family (huge or moderate `M₀`, depths≤3) | **Not found; route refuted in tested ranges [EXACT-finite+NUMERICAL]** §5 |
| `M_pos(n)=Ω(√n)` | **Open** (tightest formulation: (★★α) collision lemma §3.6, or BC1+BC2 §4.4) |

## 7. What this does not show

No proof of `Ω(√n)` (blocked at §3.6 collision lemma / §4.4 MID lemma);
no `o(√n)` family (layered routes tested exhaustively in §5 ranges and fail
in the opposite direction); depth-`d≥3` asymptotics are numerical+sketch;
the BC2-2 refutation rests on CP-SAT bounds (no clique-cover certificate
`<100` found by greedy heuristics — reported honestly in §4.2). The dyadic
upper bound and `log₂(n+1)` lower bound are **[KNOWN]** and unchanged.

## 8. Files and reproducibility

Python 3.11.9, OR-Tools 9.15.6755 (CP-SAT), no Lean builds. Workdir = this folder.
R6 scripts copied byte-for-byte into `scripts/` (`cell_lib.py`, `layered.py`,
`layered_family.py`, etc. — see their headers; new R7 code imports them).

```text
python scripts\diag1_exact.py            (dyadic controls + layered_single_s20 exact M=154)
python scripts\diag_exact_all.py         (saved R6 instances s30/s40/depth1/depth2_t16 exact)
python scripts\diag_depth2_t20.py        (depth2_t20 exact M=7711)
python scripts\scaling_hugeM.py          (single/depth1/depth2/depth3 scaling, depth3 new)
python scripts\potentials_fit.py         (21-host candidate-potential fit table)
python scripts\star_alpha_fit.py         ((starstar-alpha)/(starstar-2) fit aggregation)
python scripts\scan_moderate.py          (190 moderate-M0 candidates, screening)
python scripts\exactify_moderate.py      (8 leaders exact CP-SAT; saves instances/)
python scripts\explore_bands.py          (band profiles on named hosts)
python scripts\band_conjectures.py       (BC1/BC2 tests, desc picks per band)
python scripts\cex_band_ratio.py         (cex a=16..80, t2/alpha -> 2-)
python scripts\twoband_scan.py           (two-band families; BC2-2 refuting hosts)
python scripts\twoband_scaling.py        (L=800 repro + L=2000/4000 ratio intervals)
python scripts\twoband_cliquecover_try.py(302-order clique-cover attempts: 108/110, no <100 cert)
python scripts\band_relaxation.py        (abstract band sequences satisfying (B)+pair bounds)
python scripts\edge_breakdown.py         (depth-class edge counts, s20 + depth2_t16)
python scripts\verify_r7.py              (naive independent verification of all saved witnesses)
```

Results: `results/*.json` (diag1_exact, diag_exact_all, diag_depth2_t20,
scaling_hugeM, potentials_fit, star_alpha_fit, scan_moderate_screen,
exactify_moderate, explore_bands, band_conjectures, cex_band_ratio,
twoband_scan, twoband_scaling, band_relaxation, verify_r7).
Instances (unique evidence): `instances/alpha_witness_layered_*.json`
(s30, s40, depth1multi_t20 optimal witnesses), `instances/moderate_*.json`
(8 moderate hosts + witnesses), `instances/twoband_Zrand{20,50}_L800.json`
(BC2-2 refuting hosts; `..._cliquecover.json` = best greedy covers 108/110).
Experiment record: `records/2026-12-15-round7-potential2-01.md`.
`SHA256SUMS.txt` generated last.
