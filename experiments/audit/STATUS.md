# Audit of MIDPOINT-RESEARCH-NOTE.md and RANDOM-THINNING.md, and first multistep attempt

**Scope.** Worked only in `787-asymptotic-next/audit/`. The frozen 1/13 releases
(`erdos-787-1-13-release-candidate` HEAD c3ae0b4, `erdos-787-1-13-release` e12d871),
the original proof, candidate, notes and files sent to Claude were not modified.
Nothing was published, pushed or sent. Attribution preserved throughout:
Uyar PR 67851 (Apache-2.0), Beker arXiv:2501.10203, Sanders, Zhi arXiv:2610.03750.
No Lean work is claimed in this audit; where frozen Lean statements are cited they
were read in the frozen source, not re-run (re-running would create build artefacts
in the frozen tree).

**Evidence labels.** [Lean-frozen] = statement read verbatim in frozen source.
[Checked computation] = `audit/verify_constants.py` (all PASS) or exact arithmetic
done inline. [Paper proof] = complete mathematical argument checked in this audit.
[Sketch/gap] = standard theorem true but the draft's exposition omits a step that
must be filled. [Conjecture/open] = not proved here.

## Executive verdict

| Claim | Verdict | Confidence |
|---|---|---|
| Eq. (1) local bound `log(2d) ≤ C(a+1)^68 [log(2a(1+m/d))]^16` | **Stands** (minor edge cases/constants to fix, §B) | High, modulo Beker Thm 3.1 [paper proof] |
| Eq. (2) corollary for `m≤2n` | **Stands**, derivation verified with the `T=log(6a)+log(1/δ)` trick | High |
| Eq. (3) `B≤2^23 a^6 (m/d)^4` | **Stands, constant exact** [Checked computation] | High |
| Plünnecke step `|2R−2R|≤B^4 r` from difference bound | **True** (standard); draft's minimal-`U` sketch is incomplete in the summing step [Sketch/gap]. Frozen Lean already has the exact wrapper at `TuranConflict.lean:361` [Lean-frozen] — see §C | High |
| Eq. (4) 43-power bound from frozen Config | **Stands as a mathematical implication** conditional on the paper proof of (3); **not** a Lean theorem in the frozen release. All constants `2^27 t^178`, `2^30 t^181`, `18 vs 17` check | High |
| Eq. (5) record-drop telescoping | **Stands** after enlarging `C` / replacing `4hL` by `8hL` (draft constant `4` is off by a factor 2 as printed) and absorbing `+1` and a `log(2L)` term | High |
| §1 two modelling inputs (host→chain loses `k^3`/`k^4`; chain→host exact) | **Both correct**, distinct directions, not circular (§A) | High |
| Terminal cost `a_{L-1}=n_{L-1}` and initial-segment vs complete-chain distinction | **Correct and essential**; RANDOM §B is only an initial segment | High |
| Beker v2 Thm 3.1 and Lemma 4.3 as used | **Verified verbatim** from arXiv html v2 (§B) | High |
| Local result vs `luna_constant_local_contraction.md` restricted question (`a≤3`, `|T|≤C|S|`) | **Answered quantitatively** by (2) for every fixed `a`; that file's first part only got `2/3`, its later BSG sketch claimed the qualitative statement without the explicit bound. Draft route avoids BSG but still needs Ruzsa modelling + Plünnecke + Beker | High |
| RANDOM-THINNING §§A–D | **Stands** in full (§F), including the unconditional union-bound point in §B | High |
| Multistep `O(log log N)` bound for halving steps with `a_i≤C log^3(2N)` | **Not proved. First-exit + local theory fails quantitatively; naive energy/density decay is false** (counterexamples in §H). Random thinning gives `Ω(log log N)` steps, so `O(log log N)` would be sharp *if* true. The next smallest lemma is stated in §H.4 | — [Conjecture/open] |

**Bottom line:** the draft is mathematically sound as a *restricted* local/record-drop
theory and as a critique of where cheap chains survive. It does **not** improve the
unrestricted 1/13 theorem, and (1)/(4) are vacuous at the scale `a≈(log N)^3` needed
for §5: the RHS of (1) is `≈(log N)^{204}`, and `log Φ(t)` for `t≈(log N)^3` is
`≈(log N)^{39}`, both `≫log N`. No multi-day formalisation is recommended until
Lemma M (§H.4) is resolved.

---

## A. §1 modelling inputs, terminal cost, scale

Notation: `G(X,Y)` on `X`, edges distinct `x,x'` with `(x+x')/2∈Y`;
`a(X,Y)=α(G)`; chain `F_0,…,F_{L-1}` nonempty, `F_L=∅`, `F_{i+1}` a selected subset
of distinct-pair midpoints of `F_i`; `n_i=|F_i|`, `a_i=a(F_i,F_{i+1})`, `K=Σa_i`.

**Terminal cost [Paper proof].** `a_{L-1}=n_{L-1}` compulsory: `G(F_{L-1},∅)` has no
edges, so `α=n_{L-1}`. Any complete-chain accounting must pay it; an unfinished last
layer is never free. This is used correctly in MIDPOINT §5 and RANDOM §§A–B.

**Forward input (host → chain) [Paper proof, cross-checked].**
For a positive-integer host `A`, `k=M(A)`, `luna_magnitude_profile.md` §1 proves
`#occupied dyadic bins ≤k^3` (valuations `V≤k`, good bins `≤k^2`, bad runs charged to
good bins). Hence a largest bin has `|F_0|≥|A|/k^3`. `luna_modular_midpoint_comparison`
eq. (3) defines the witness-generated tower `C_{t+1}={(x+y)/2: x,y∈C_t, x≠y,
2^{j0+t}(x+y)∈A_{j0+t+1}}` in normalised coordinates. Key point checked:
the tower graph on `C_t` is the *induced subgraph* of the full-bin graph `κ_{j0+t}`
(edges = sums in the full next bin), because for a pair already in `C_t`, tower-edge
⇔ midpoint in `C_{t+1}` ⇔ sum in `A_{j0+t+1}` by construction of `C_{t+1}`.
Hence `a_t^{tower}≤κ_{j0+t}≤k`, and summing over the `≤k^3` visited bins,
`K≤k^4` (`k≥2`; use `max(2,k)` otherwise, constants absorbed). This is a crude
`#bins × max` bound — it does **not** contradict `luna_magnitude_profile.md` §3,
which warns the *local* `α_{i,q}` over (valuation × primitive-bin) cells cannot be
summed to `≤k`; the tower uses magnitude bins and pays `k^4`.

**Reverse input (chain → host) [Paper proof].** Points `(2^i,2^i x)`, `x∈F_i`, in
`ℝ^2`: same-layer sums give `(2^{i+1},2^i(x+y))`, which is a layer-`i+1` host point
iff `(x+y)/2∈F_{i+1}`; cross-layer first coordinates `2^i+2^j (i≠j)` are not powers
of two, so no cross edges. Graph = disjoint union, `α=K` exactly (not `max a_i`).
A generic linear functional `ℓ(u,v)=αu+βv` avoiding finitely many hyperplanes
`ℓ(v)=0` for nonzero differences of host points and `ℓ(v+w-u)=0` for triples with
`v+w≠u` (finite union of proper subspaces of `ℝ^2` dual — actually of the dual
space; existence over `ℝ` is standard) is injective and reflects pair-sums, giving
a real host of size `Σn_i` with `M=K`. Rational version (functional over the
`ℚ`-span, then clear denominators) gives an integer host. This matches
`luna_sparse_full_midpoint_depth.md` "Exact guarded realization" (which uses a shift
`C` and radix encoding only because it needs *positive integers* in a *fixed*
coordinate system; for real hosts the draft's 2-coordinate version suffices).

**Sign/rational reduction [Paper proof].** Arbitrary real host: one strict sign part
has size `≥(|A|−1)/2` and `M(part)≤M(A)` (sums of two positives are positive, so
avoiding the part = avoiding the whole host for subsets of the part; reflection for
negatives). Rational projection preserving `x+y=z` and its negations exists by the
finite-hyperplane argument over `ℚ` (see §B). Constant-factor losses are absorbed
in `log` bounds. The frozen proof formalises this route
(`Sub437Scaled435.scale_real`, `Sub206RationalProj`) [Lean-frozen, read lines 458–525].

**Scale remarks [Sketch/gap, not load-bearing].** Intermediate target
`|A|≤exp(C log^2(2k))` ⇒ `k≥exp(c√(log n))`, and with Ruzsa's
`g(n)≤exp(O(√log n))` this determines `log g = Θ(√log n)`, not `g` up to constant
factors (exponent constants `c≠C` still differ hugely multiplicatively). Caveat:
Ruzsa's construction is most cleanly a subsequence bound (cf.
`erdos_787_monograph.md` line 32, `asymptotic_closure_synthesis.md` line 20);
filling gaps to all `n` needs an interpolation/padding argument that the draft does
not supply. This does not affect (1)–(5). Zhi arXiv:2610.03750 (claiming `c<1/36`
along Beker's route) is a lower-bound improvement, unrelated to the chain model;
it is not used by the draft and should not be conflated with it.

**Hypothetical transfer.** *If* `log(2|F_0|)≪log^2(2K)` held for all guarded chains,
forward input gives `log|A|≤log|F_0|+3log k = O(log^2(2k))` — the draft's claim is
correct conditional on that hypothetical bound, which is **not** proved (see §D).

## B. Local claim (1)–(3) and Beker verification

**Integer model [Paper proof].** For finite `X,Y⊂ℝ`, choose a `ℚ`-linear
`φ:span_ℚ(X∪Y)→ℚ` avoiding `φ(v)=0` for the finitely many nonzero
`v∈{differences of points of X∪Y}∪{x+x'−2y≠0}`. A finite union of proper subspaces
of a vector space over infinite `ℚ` is not the whole space, so `φ` exists.
Then `φ` is injective on `X∪Y`, membership `X\Y` is preserved, and
`(x+x')/2∈Y ⇔ φ(x)+φ(x')=2φ(y)` for some/all corresponding `y` (forward by linearity,
reverse by avoidance, including the case `x=x'` for doubles). Scaling by a common
denominator gives an integer model with identical cardinalities `n,m,d` and graph.
Draft's one-sentence version is correct; the `x=x'` triples must be included (they are,
as `x+x'−2y` ranges over all `x,x'∈X`).

**Setup.** `D=X∖Y`, `d=|D|>0`. Then `a≥1` (a singleton is independent; `D⊆X` nonempty
forces `X` nonempty). *Minor gap in draft:* (1) as printed needs `a≥1` for
`log(2a(…))`; harmless since `a=0` is impossible when `d>0`. Any `a+1` distinct points
of `D` with all pairwise midpoints in `D` is independent in `G(X,Y)` (midpoints
`∉Y`), including midpoints equal to other selected points; no condition on doubles
is needed. Correct.

**Turán step [Paper proof].** Complement of `G[D]` is `K_{a+1}`-free, so by Turán
`e(G[D])≥ d(d/a−1)/2` (using `ex(d,K_{a+1})≤(1−1/a)d^2/2`), average degree
`≥d/a−1`. If `d≥2a` this is `≥ρd`, `ρ=1/(2a)`. Draft's "by Turán" is correct.
Edge sums lie in `P={2y:y∈Y}`, `|P|=m`.

**Common-neighbour extraction [Paper proof, constants checked].**
Bad ordered pair = `<βd` common neighbours in `D`, `β=ρ²/128`. Random centre `c`,
`S=N(c)`, `s=|S|`, `b=#bad ordered pairs in S²` (diagonal `(u,u)` counts `deg(u)`).
`E s²≥(E s)²≥ρ²d²`; `E b≤βd²` because each bad pair `(u,v)` is counted for exactly
its common neighbours `<βd` centres, divided by `d`. Hence some `S` has
`s²−64b≥ρ²d²/2` (`64β=ρ²/2`). Deleting vertices with `>s/4` bad partners in `S`
removes `<4b/s≤s/16`, leaving `R`, `r≥15s/16≥ρd/2` (in fact `s≥ρd/√2`). Badness is
symmetric, so any `x,x'∈R` have `≥s/2` common *good* partners `w∈S`
(`(x,w),(x',w)` good). All as drafted.

**Difference counting [Paper proof].** `Δ` = differences of good ordered pairs in
`S²`. For a representative `(u,v)` of `δ∈Δ`, common neighbours `z` give distinct
`(u+z)−(v+z)∈P−P`, disjoint across `δ` (difference recovers `δ`). Hence
`|Δ|·βd≤m²`. For `x−x'∈R−R` with representative `(x,x')`, common good partners `w`
give distinct `(x−w)+(w−x')∈Δ×Δ`, disjoint across differences, `≥s/2` per difference.
Hence `|R−R|·s/2≤|Δ|²`. Diagonal/repeat cases (`u=v`, `w=x`) are consistent:
they contribute the difference `0` or a degenerate summand and are already counted
in the `≥s/2` good-partner bound. Then
`|R−R|/r ≤ 2m⁴/(srβ²d²) ≤ 8(m/d)⁴/(ρ²β²) = 2^{23}a⁶(m/d)⁴`,
using `sr≥ρ²d²/4`. The constant `2^{23}` is **exact** [Checked computation:
`8/(ρ²β²)=2^{17}(2a)⁶`].

**From `|R−R|` to `|2R−2R|` [Sketch/gap in draft, theorem true].**
Draft's minimal-`U⊆−R` argument: `γ=min|U+R|/|U|≤B` (take `U=−R`);
`|U+R|−|U0+R|≤γ(|U|−|U0|)` for `U0⊆U` is correct (`|U+R|=γ|U|` and
`|U0+R|≥γ|U0|` by minimality); the "summing" sentence compresses the standard
Plünnecke induction (`|U+2R|≤γ²|U|`, i.e. Plünnecke for the pair `(U,R)` with
`|U+R|≤γ|U|`), and the final count needs the squaring
`|2R−2R|·|U|≤|U+2R|²` (pairs `(u+b,u+c)`), giving `|2R−2R|≤γ⁴|U|≤B⁴r`.
The *statement* `|2R−2R|≤B⁴r` from `|R−R|≤Br` is standard Plünnecke–Ruzsa
(`m=n=2`). Exposition gap only. See §C: the frozen Lean code already contains
exactly this wrapper.

**Beker v2 verification [Checked against arXiv html v2].**
- *Theorem 3.1 (v2):* `G` finite abelian of odd order, `k≥2`, `A⊆G` density `α>0`:
  `P_{x_1..x_k∈G}((x_i+x_j)/2∈A ∀i≤j) ≥ exp(−O(k^68 ℒ(α)^16))`, `ℒ(α)=log(2/α)`;
  in particular no non-degenerate `k`-configuration ⇒ `|G|≤exp(O(k^68ℒ(α)^16))`
  (the `≤C(k,2)|G|^{k−1}` repeat-tuple bound is absorbed into the `O(·)` since
  `k^68ℒ^16` dominates `log k` for `k≥2`, `α≤1`).
- *Lemma 4.3 (v2, Ruzsa embedding):* `A⊆ℤ` finite nonempty, `N>4|2A−2A|`
  (`2A=A+A`) ⇒ subset `A'⊆A`, `|A'|≥|A|/2`, Freiman 2-isomorphic to a subset of
  `ℤ/Nℤ`: `a_1+a_2=a'_1+a'_2 ⇔ φ(a_1)+φ(a_2)=φ(a'_1)+φ(a'_2)`.
Draft applies it with `q=4|2R−2R|+1` (odd, `>4|…|` ✓), subset `R'`, `|R'|≥r/2`,
density `α=|φ(R')|/q ≥ 1/(10B⁴)` (using `q≤4B⁴r+1≤5B⁴r`, `B≥1` since
`|R−R|≥2r−1`). Pullback: a non-degenerate `(a+1)`-configuration in `φ(R')`
(endpoints distinct, `φ(x_i)+φ(x_j)=2φ(t_{ij})`) pulls back via the iff to
`x_i+x_j=t_{ij}+t_{ij}` in `ℤ`, i.e. midpoints `t_{ij}∈R'⊆D`, giving an independent
`(a+1)`-set in `G(X,Y)` (note `a+1≥2` so Thm 3.1 applies; `φ` injective on `R'`
follows from the iff with `a_1'=a_2'=a_2`). Hence
`log q ≤ C_B (a+1)^68 [log(20B⁴)]^16`, and `B≤2^{23}a⁶(m/d)⁴≤2^{13}A_0^{10}` for
`A_0=2a(1+m/d)≥2`, so `log(20B⁴)≤C_1 log A_0`. Absorbing `log(16a)` into the RHS
(enlarging `C`) gives (1). Case `d<2a`: `log(2d)<log(4a)` is absorbed since
`(a+1)^68≥2^68` and `log A_0≥log2`. **(1) stands.**

**(2) [Paper proof].** `δ=d/n`, `m≤2n⇒1+m/d≤3/δ`. Put
`T=log(6a)+log(1/δ)≥log6`. From (1), `log(2d)≤C(a+1)^68T^16` and
`log(2n)=log(2d)+log(1/δ)≤C(a+1)^68T^16+T≤(C+1)(a+1)^68T^16`, so
`T≥c(log(2n))^{1/16}/(a+1)^{17/4}` (`68/16=17/4`) and
`δ=6a·e^{−T}≤6a·exp(−c…)`. Draft's one-line "absorb" is this argument; correct.
For fixed `a`, `d/n→0`, so `m≥n−d=(1−o(1))n` (also trivial if `m>2n`).

**Restricted question.** `luna_constant_local_contraction.md` proves for `α≤3`
only `liminf|T|/n≥2/3` by edge-sum colouring (and `47/138` by reflections), leaving
`(1−o(1))n` open there; its later "size-controlled targets" section *claims* the
qualitative `(1−o(1))` for fixed `a,C` via polynomial BSG + Ruzsa model + Beker,
without explicit constants. Draft (2) proves the quantitative form for all fixed
`a` (hence `a≤3`) under `m≤2n`, by a direct common-neighbour difference bound
avoiding BSG/containers. It is **not** a new unrestricted statement: the
powers-of-two example (`S={2^j}`, `T` all averages, `a=1`, `d=n`, `m≈n²/2`)
satisfies (1) (RHS `≈(log n)^16`) but violates (2)'s hypothesis, as it must.

## C. Eq. (4): the 43-power bound and the difference-vs-sum issue

Frozen inputs read verbatim:
- `Audit787.lean:75` `fixed_config (k)(9216≤k): Sub437Scaled435.Config (10^110) k` [Lean-frozen].
- `Config` (`Sub437Scaled435.lean:19-24`): for odd `N`, `S⊆ZMod N` with
  `(1/(17·Dd(k)^4))·N≤|S|` and `oneThirteenthThreshold C k≤N`
  (`=exp(Ck^13(log(2k)+1)^9)`, `OneThirteenthScale.lean:40-41`), there is an injective
  `a:Fin k→ZMod N` in `S` with all pairwise `a_i+a_j=z+z`, `z∈S`.
- `Dd(k)=2^30·C2(k)^6·(3k/2)^13` (`TuranConflict.lean:19657-58`), `C2` ceil-formula
  at `:19652`, lower bound `C2 k≥115200·C1²·k^28` (`le_C2`, `:19703`, **not** in the
  draft's cited range 19648–59 — citation imprecision only; with `C1≥1`,
  `Dd(t)≥2^30 t^{168+13}=2^30t^{181}` ✓ [Checked computation]).
- Odd model `exists_odd_N_and_embedding` (`:9802`): unconditional; `4|2•X'−2•X'|<N≤8|2•X'−2•X'|+1`,
  subset `≥|X'|/2`, Freiman-2 iso. [Lean-frozen]

Constant audit of (4) (`a<t`, `m≤2n`, `n≥4t^{44}Φ(t)⇒d<n/t^{43}`,
`Φ(t)=exp(10^{110}t^{13}(1+log2t)^9)` = frozen threshold ✓):
if `d≥n/t^{43}` then `d≥4tΦ`, `d≥2a`, `r≥d/(4a)≥Φ` (using `r≥ρd/2=d/(4a)`);
`B≤2^{23}t⁶(2t^{43})⁴=2^{27}t^{178}` ✓ [Checked computation];
`q≤8B⁴r+1` gives density `≥(r/2)/(8B⁴r+1)≥1/(18B⁴)` (`B⁴r≥1`) ✓;
`1/(18B⁴)≥1/(17Dd⁴)` since `Dd/B≥8t³` and `17(8t³)⁴≥18` ✓;
`q≥r` needs the extra line `q>4|2R−2R|≥4(2r−1)≥r` (true for `r≥1`; not from the
Lean statement alone — draft asserts it without the one-line justification).
Pullback gives `t` distinct endpoints in `D` with midpoints in `D`, independent of
size `t>a`, contradiction. **(4) stands as mathematics.**

**Difference-vs-sum (correction to draft's pointer).** Draft correctly warns that
`card_two_nsmul_sub_two_nsmul_le_real` (`TuranConflict.lean:8507`) takes a *sumset*
hypothesis `|X'+X'|≤M|X'|` and must not be fed the difference bound `B`. But frozen
code already has the needed difference wrapper:
`card_two_nsmul_sub_two_nsmul_le_of_doubling` (`:361-375`): if `|A−B|≤K|A|` in
`ℚ≥0` then `|2•B−2•B|≤K⁴|A|`, via Mathlib Plünnecke at `m=n=2`. At `A=B=R` this is
exactly `|2R−2R|≤B⁴r` (with `K` the rational ratio `|R−R|/r≤B`). So no new
Plünnecke proof is needed for a future Lean assembly — but the common-neighbour
extraction (3) itself is **not** in the frozen Lean code, so (4) remains a paper
implication, not a Lean-proved theorem. Do not describe it as improving the
unrestricted theorem: `logΦ(t)` with `t≈a≈(log N)^3` is `≈10^{110}(log N)^{39}(loglog N)^9≫log N`,
so (4) is vacuous in the §5 regime (see §D).

## D. Eq. (5) record-drop telescoping

**[Paper proof, with constant fixes].** `s_i=min_{j≤i}n_j`, record drops
`s_{i+1}<s_i` (then `n_{i+1}=s_{i+1}<s_i≤n_i`).
- *Greedy bound:* `Δ(G_i)≤n_{i+1}` (midpoint determines the other endpoint), maximal
  independent set of size `≤a_i` covers all vertices by closed neighbourhoods:
  `n_i≤a_i(n_{i+1}+1)`. Hence at expensive record drops
  `(1+s_i)/(1+s_{i+1})≤1+a_i` (check: `1+s_i≤1+a_i(s_{i+1}+1)≤(1+a_i)(1+s_{i+1})`).
- *Cheap small-loss drops* (`a_i≤h`, `d_i<n_i/(2L)`): `n_{i+1}≥n_i−d_i>(1−1/(2L))s_i`,
  so `log(1+s_i)−log(1+s_{i+1})≤−log(1−1/(2L))`; sum over `≤L` drops is
  `≤L·(−log(1−1/(2L)))≤1` [Checked computation: max `0.693…` at `L=1`, →`1/2`].
  (If `s_{i+1}=0` then `d_i=n_i≥n_i/(2L)`, so this case does not occur.)
- *Cheap big-loss stop* (`d_i≥n_i/(2L)`): (1) bounds `log(2d_i)`. Draft claims
  `log(1+n_i)≤C(h+1)^68log^{16}(4hL)`. As printed `4hL` is too small:
  `2a(1+m/d)≤2h(1+2L)≤6hL` (record drop gives `m<n`), and passing from `d_i` to
  `n_i≤2Ld_i` adds a `log(2L)` term. Both are absorbed by enlarging `C`
  (`log(8hL)/log(4hL)≤3/2` for `h,L≥1`, raised to 16 and absorbed). The `+1` from
  small losses is likewise absorbed in (5) (draft includes it explicitly in the
  (4)-variant). Telescoping to `s_L=0` or to the first stop (charging
  `log(1+s_i)≤log(1+n_i)`) gives (5) with enlarged `C`, `8hL` for safety, domain
  `L≥1` (`n_0>0`). **(5) stands after these fixes.**
- *(4)-variant:* for `t^{43}≥2L`, cheap drops (`a_i<t`) either have
  `d_i<n_i/t^{43}` (small loss `≤2L/t^{43}≤1` total, using `−log(1−x)≤2x`) or
  `n_i<4t^{44}Φ(t)` by contrapositive of (4) (needs `m≤2n`: record drop gives `m<n`).
  Formula as drafted is correct.
- *Consequence:* uniformly bounded `a_i` ⇒ `log(1+n_0)=O_h(log^{16}(2L))`, not
  exponential in `L`. If `h` and `#expensive` are `≤(log(2K))^{O(1)}` (and `L≤K`
  since each nonempty layer has `a_i≥1`), then `log(1+n_0)≤(log(2K))^{O(1)}`.
  This is a **restricted-chain** conclusion only. Nothing bounds `#expensive` in
  general — long tapered chains can have many expensive record drops, each charged
  `log(1+a_i)` with `Σa_i=K` allowing `≈K/log K` drops of size `≈log K`.
  **Neither (5) nor its (4)-variant improves the unconditional lower bound.**

## E. Cross-checks against the Dec. 5–6 project notes

- `luna_magnitude_profile.md`: `k^4` cells, top-band recurrence `log N_top=o(k)`
  only for the *top primitive band*; §3 warns local `α_{i,q}` do not sum over bands.
  Draft §1 uses magnitude bins (sum `≤k^4` crude), not primitive cells — no conflict.
- `luna_modular_midpoint_comparison_2026-12-05.md`: guarded tower exact (eq. 3–4,
  `(2k)^t` worst-case palette loss); modular lift loses a genuine `2^r` parity tax
  (full-interval parity-signature clique), random prime hashing removes collisions
  but not parity. The abstract chain model has **no** `2^r` tax (midpoints are actual
  reals); do not import modular-lift losses into §5.
- `luna_dependent_palette_extraction_2026-12-05.md`: two-generation common-centre
  palettes lose only `poly(k)` for moderate drops (ratios 2–8), with a structured
  small-doubling subset at generation 2 — but gluing across centres fails
  (`2x+s=2x'+s'` uncontrolled). This supports that *structured subsets* can transfer
  two steps; it does not give whole-layer renewal over many steps.
- `luna_sparse_full_midpoint_depth_2026-12-05.md`: full midpoint iteration has
  `log|F_0|=O((log K)^2)`, and selective chains only with omissions
  `log|F_0|=O(log K·log(K+E))`. Halving chains omit `≈|Mid(F_i)|−n_i/3` values
  (typically `Θ(n_i)`), so `E` is huge and the bound is vacuous here. Do not cite it
  against §5.
- Dec. 6 adaptive-grid notes (`luna_adaptive_grid_phase_barrier`,
  `luna_adaptive_grid_error_erosion`): few-phase coarsening forces
  `α≥exp(Θ(d²))` on the sparse tower; polynomial floor meshes leave
  `exp(Θ(d²))` underfilled cells; approximate witness maps need polynomial error.
  These rule out *specific compression schemes*, not arbitrary correlated layers
  (random thinning occupies all phases at fine scale and is unaffected).

## F. RANDOM-THINNING.md audit

**§A (necessary length) [Paper proof].** `n_i≤A(1+n_{i+1})` (greedy, `Δ≤n_{i+1}`),
`1+n_i≤(1+A)(1+n_{i+1})`, so termination (`n_L=0`) ⇒
`L≥log(1+N)/log(1+A)=Ω(log N/log log N)` for `A=C(log(2N))³`. Halving ⇒
`L≤1+log_2N`. An initial segment pays only its transitions; a completed chain also
pays `a_{L-1}=n_{L-1}`. Correct.

**§B (initial segment `Θ(log log N)`) [Paper proof].**
`λ=log(2N)`, `p_i=3^{−i}`, `h=⌊logλ/(2log3)⌋`, `B=⌈10λ²⌉`, `F_i` independent
`p_i`-subsets of `I_i=[1+iB,N−iB]∩ℤ`; `F_0=[N]`, `p_i≥λ^{−1/2}`.
1. Sizes: `|I_i|=N−o(N)`, Chernoff (`mean≥Nλ^{−1/2}`) gives
   `0.9Np_i≤n_i≤1.1Np_i` whp uniformly in `i≤h`; ratios in `(1/4,1/2)` ✓.
2. Realisation: each `z∈I_{i+1}` has `B` *disjoint* pairs `z±r` in `I_i`
   (`1≤r≤B` by the `B`-shrinkage), each retained pair with prob `p_i²`
   independently (disjoint point sets), failure `≤exp(−Bp_i²)≤(2N)^{−10}`
   since `Bp_i²≥10λ²·λ^{−1}=10λ`; union over `≤Nh` labels/steps →0 ✓.
3. Independence: subset-sampling lemma verified — collisions
   `Σ_zC(m_z,2)≤(s/4)C(s,2)≤s³/8` (`m_z≤s/2` matching), a fixed 4-point collision
   lies in a uniform `t`-subset with prob `≤(t/s)⁴`, expectation `≤t²/32`
   (`s≥4t²`), distinct sums `≥C(t,2)−t²/32≥t²/4` for `t≥4`
   [Checked computation]. Independence: if `|U|>2B+8t_i²`
   (`t_i=⌈12λ/p_{i+1}⌉`), then `U∩I_{i+1}` has a parity class `>4t_i²`, yielding
   `t_i` points with `≥t_i²/4` distinct *integer* midpoints in `I_{i+1}`, none in
   `F_{i+1}` if `U` independent. The union bound over deterministic `t_i`-subsets
   of `I_{i+1}` (event depends only on `F_{i+1}`, a superset of the bad event) gives
   `≤N^{t_i}exp(−p_{i+1}t_i²/4)≤(2N)^{−2t_i}` [Checked computation]; summed over
   `i<h` →0. Hence `a_i≤2B+8t_i²=O(λ³)` (`t_i=O(λ^{3/2})` since
   `p_{i+1}≥λ^{−1/2}`). The draft's "unconditional" warning is exactly right and
   resolves the conditioning subtlety. Last layer `n_h≈N/√λ` cannot be sent to
   `∅` within budget (`a=n_h`). **§B stands; it is an initial segment only.**

**§C (independent thinning cannot finish) [Paper proof].**
`r=⌈4logλ/log3⌉`, `p=p_r∈[1/(3λ⁴),λ^{−4}]`. For a fixed label, representation
pairs are disjoint, count `∼Bin(M,p²)`, `M≤N/2`, dominated by `Bin(⌊N/2⌋,p²)`;
threshold `Np²=2·mean_max`, Chernoff `exp(−cNp²)` with `Np²≥N/(9λ⁸)≫log N`,
union over `<2N` labels (incl. half-integers) →0. Then for *any* `Y`, `|Y|≤n_r/2`
(adversarial, after seeing `F_r`): `avgdeg≤Np²` (each label in `Y` contributes
`≤Np²` edges), `a(F_r,Y)≥n_r/(1+Np²)≥c/p≥cλ⁴`, violating `Cλ³` for any fixed `C`
and large `N`. Only the marginal law of `F_r` is used ✓. Scoped correctly to
halving targets and to *independent* thinning (max-representation bound fails for
structured sources).

**§D** benchmark and popular-label counting (`n_i/(4A)` labels each with
`≥n_i/(4A)` representations when `n_i≥2A`, `n_{i+1}≤n_i/2`, `a_i≤A`) verified in §H.1.

## G. MIDPOINT §5 controls

- **Hypothesis (H) arithmetic [Paper proof].** Halving ⇒ host size
  `Σn_i∈[N,2N)`, `L≤1+log_2N`, `K≤A(1+log_2N)=O((log N)⁴)`, so a completed (H) family
  gives `g(m)=O((log m)⁴)` on an unbounded subsequence `m∈[N,2N)` — refuting the
  `exp(c√log n)` conjecture, *not* giving an all-`n` upper bound (no monotonicity of
  `g` assumed). Correct as drafted.
- **First halving control [Paper proof].** `X=[N]`, each of `2N−3` midpoints kept
  indep. prob `1/5`: `m∈[N/3,N/2]` whp (mean `≈0.4N`). Every `U`, `|U|≥b³`
  (`b=⌈12log(2N)⌉`), contains a Sidon `b`-set (greedy: at stage `s<b` at most
  `s+s·C(s,2)<b³` forbidden values). For a fixed Sidon `b`-set,
  `P(independent)=(4/5)^{C(b,2)}` (distinct midpoints); union over Sidon sets
  (`≤N^b`) is `o(1)` since `b·logN−C(b,2)|log(4/5)|<0` for large `N`
  (`12·0.223/2≈1.34>1`). Hence `a(X,Y)<b³=O(log³N)` whp. One cheap halving is
  genuinely possible; renewal is the whole question. (Union must be over Sidon
  sets only — non-Sidon sets have larger avoidance probability; draft's wording
  "for a fixed such `b`-set" is correct.)

## H. Multistep attempt: successive drops `n_i/4≤n_{i+1}≤n_i/2`, `a_i≤A=Cλ³`

Regime: `N=n_0`, `λ=log(2N)`, `A=C_0λ³`, factors in `[1/4,1/2]`. Random thinning
(§F) gives `T≥h≈(logλ)/(2log3)=Ω(log log N)` steps (initial segment). Question:
is `T=O_C(log log N)` forced?

### H.1 First-exit formalisation — proved, but local theory cannot close it

**Lemma (first exit) [Paper proof].** Fix `i`, `U⊆F_i`, `u=|U|≥2A`, `a_i≤A`.
Conflict pairs in `U`: `≥u²/(4A)` (Turán, avg degree `≥u/A−1≥u/(2A)`).
Let `b=⌈log_2(4An_i/u)⌉` (extend by empty layers if the chain ends).
Then `n_{i+b}≤n_i/2^b≤u/(4A)`. Pairs whose label lies in `F_{i+b}` number
`≤|F_{i+b}|·(u/2)≤u²/(8A)` (matching per label). Every other conflict pair has a
label `z∈F_{i+1}∖F_{i+b}`, hence a **first exit** `j` (`i<j<i+b`) with
`z∈F_j∖F_{j+1}=:D_j` — well-defined regardless of later reappearance (never assume
permanent deletion ✓). Some `j` captures `≥u²/(8Ab)` pairs, with distinct labels
`P⊆D_j`, `|P|≥u/(4Ab)` (each label `≤u/2` pairs). Any subset of `D_j` is
`(a_j+1)`-configuration-free (midpoints in `D_j` miss `F_{j+1}`). ∎

**Why (1)/(2)/(4) cannot contradict this [Checked computation / asymptotic].**
Take `U=F_i`: `|P|≥n_i/(4Ab)` with `b≈log_2(4A)=O(logλ)`, and `|P|/n_j≥1/(2Ab)`
for the pigeonholed `j`. But (2) at layer `j` bounds
`d_j/n_j≤6A·exp(−c(log n_j)^{1/16}/A^{17/4})≈6A` (the exponent is
`≈(logN)^{1/16}/(logN)^{51/4}≪1`), and (1) bounds
`log(2d_j)≤C(A+1)^{68}log^{16}(… )≈(logN)^{204}≫logN`. (4) needs
`n_j≥4t^{44}Φ(t)` with `t≈A`, i.e. `log n_j≳t^{13}≈(logN)^{39}` — false/vacuous.
**Obstruction (proved):** first-exit + local Beker/frozen-config theory loses by
the factor `A^{68}` (resp. `t^{13}`); it is nontrivial only for
`a≪(logN)^{1/68}`. The missing input is *cross-layer* multiplicity transfer, not
layer sizes.

### H.2 Energy/max-multiplicity decay — one-step lemma is FALSE

Necessary for a cheap halving step (`n_i≥2A`): popular labels
`P_i⊆F_{i+1}`, `|P_i|≥n_i/(4A)`, each with `r_i(z)≥n_i/(4A)` representations;
in particular `ρ_i:=max_z r_i(z)/n_i≥1/(4A)`, and
`Σ_{z∈F_{i+1}}r_i(z)²≥n_i³/(64A³)`.

**Counterexample to one-step decay [Paper proof].** Let `F=[N]` (integers).
Labels `L=Mid(F)`, `|L|=2N−3` half-integers. Let `B⊆L` be `⌊N/6⌋` consecutive
middle labels, and `R` each other label independently with prob `q=1/20`.
`Y=B∪R` has `|Y|≈N/6+N/10∈[N/4,N/2]` whp (concentration), and
`α(F,Y)≤α(F,R)≤b³` whp with `b=⌈Klog(2N)⌉`, `K` large for `q=1/20`
(`N^b(19/20)^{C(b,2)}→0`), i.e. `α(F,Y)≤C_0λ³` for a suitable absolute `C_0`
(the Sidon argument of §G; adding `B` only adds edges).
But `Y` contains the AP block `B`, whose internal labels have multiplicity
`≥|B|/2≈N/12`, so `ρ_{next}≥(N/12)/|Y|≥c>0` — **no decay**: `ρ` stays `Θ(1)`
across a fully cheap, halving step. Hence any lemma of the form
"`α_i≤A` + ratio ⇒ `ρ_{i+1}≤θρ_i`, `θ<1`" is false. Popularity *can* be renewed
for one step by hybrid block+random targets. (This does not iterate for free:
see H.3.)

### H.3 Iterating the hybrid — conditional `O(log log N)` obstruction

**Component lemma [Paper proof].** If `S⊆F_i` and `Y` is *any* target with
`|Y|≤n_i/2`, then `a_i≥α(S,Y)≥|S|/(1+Δ_S(Y))` where
`Δ_S(Y)≤max_z r_S(z)·|Y|/|S|`… in the clean form: if `max_z r_S(z)≤M_S` then
`avgdeg_{G[S]}≤M_S|Y|/|S|`. For the §C form (`Y` halving relative to `S` as well)
`α≥|S|/(1+M_S)`.

Apply to a *random* spread component `S_i⊆[1,N]` of density `p_i` on its grid
(integer grid: `M_{S_i}≤CNp_i²` whp by §F §C; dyadic hybrid grid:
`M_{S_i}≈|S_i|p_i^{grid}`): every halving next step has
`a_i≥c/p_i` (integer) resp. `≥c/p_i^{grid}`. In the dyadic hybrid
`p_i^{grid}≈6^{−i}` and in the integer-grid hybrid `p_i≈3^{−i}`, so
`a_i≤Cλ³` forces `i=O(logλ)=O(log log N)` **for that family**.
**Gap:** a general `F_i` satisfying the hypotheses need not contain a random
spread component with controlled `max_z r_S(z)`; block-union (mesoscopic blocks
of size `≈A`, gaps `≈A`) components evade the Chernoff max-representation bound.
Whether the `α_i≤A` + net conditions force such a component with decaying
density is exactly the unresolved point.

**Exact net lemma [Paper proof, new building block].** If `J` is an interval
disjoint from `F_{i+1}` (a gap between consecutive target points, or a tail),
then `F_i∩J` is independent in `G_i` (pair midpoints of points in `J` lie in
`J`), so `|F_i∩J|≤a_i≤A`. In particular at most `A` points of `F_i` lie left of
`minF_{i+1}` or right of `maxF_{i+1}`. Iterating gives, for any gap `J` of
`F_T`, `|F_0∩J|≤(A+1)^{T+1}−1` (recurrence
`m_{k}≤(m_{k+1}+1)A+m_{k+1}` going backward). **Why it does not close:**
pigeonhole only gives a gap with `|F_0∩J|≥(N−n_T)/(n_T+1)≈4^T` (using ratio
`≥1/4`), while the recurrence allows `(A+1)^{T+1}` — factor `A/4` per level too
weak. Average-gap versions lose the same factor. The net lemma is the 1-D exact
form of the Dec. 6 corner-erosion cap argument; the missing ingredient is a
bound on *average* gap occupancy weighted by representations, not max occupancy.

### H.4 Next smallest unresolved lemma (exact statement)

Attempts above fail for identified reasons; the following is the smallest
statement that would (a) imply `T=O_C(log log N)` in the regime and (b) is not
already refuted by H.2/H.3:

> **Lemma M (two-step spread-or-block dichotomy).** There are absolute
> `c>0, θ∈(0,1)` such that for any step with ratios in `[1/4,1/2]` and
> `a_i≤A=Cλ³`, writing `F_{i+1}=B_i∪S_i` where `B_i` is a union of intervals
> (blocks) of the level-`(i+1)` dyadic/integer grid each of length at most
> `A²` grid points and `S_i` is the remainder, one has either
> (i) `|S_i|≥c·n_{i+1}` and `max_z r_{S_i}(z)≤θ^{i}·|S_i|` after re-choosing
> the decomposition at each step with densities decaying geometrically, or
> (ii) `B_i` is concentrated in an interval whose length (in grid points) is
> `≤C·n_{i+1}`, and then `F_i` itself was concentrated in the corresponding
> interval except for `≤CA` points — so (ii) can occur only `O(1)` times
> consecutively before (i) applies with the *original* hull.

Status: **open**. H.2 refutes the one-step version without the two-step/block
alternative; the far-tail example (dense block + `≤A/2` geometric outliers per
side, target = random block midpoints, `α≤A/2+O(log²N)`) refutes full-hull
density decay, and a geometric tail with `A³` points refutes fixed-trim
core-density decay (core length can drop by shedding the tail in one step,
paying `≈A⁶` target points for tail-tail midpoints, `≪n_i`). A proof of Lemma M
would need a multiscale (trim parameter growing per step) erosion argument
stronger than Dec. 6's for arbitrary (not just sparse-tower) sources — plausibly
as hard as the original problem. A counterexample to Lemma M (a verified family
with `T/log log N→∞`, ratios in `[1/4,1/2]`, `a_i≤Cλ³`) would disprove the
`O(log log N)` bound and, if completable, give `g(m)=O((log m)⁴)` on a subsequence
(§G). Neither is claimed here. Small simulations cannot distinguish these
asymptotics (`log log N≈2` at any feasible `N`), so no computational claim is made.

## I. What is proved, what is not — summary for the parent session

- **Proved Lean (frozen, read not re-run):** `fixed_config` density/threshold range;
  odd-model embedding `exists_odd_N_and_embedding`; difference-Plünnecke wrapper
  at `TuranConflict.lean:361`; sum-Plünnecke at `:8507`; `Dd` definition and
  `le_C2` lower bound. The 1/13 endpoint itself is untouched.
- **Checked computations:** `audit/verify_constants.py` (B-coefficient `2^23`,
  43-power exponents, density margin, `(5)` loss sum, subset-sampling and union
  exponents) — all PASS. Beker v2 Thm 3.1 / Lemma 4.3 verified against arXiv html.
- **Paper proofs in this audit:** (1)–(5) with fixes above; both modelling inputs;
  terminal cost; RANDOM §§A–D; first-exit lemma; net/gap lemma; hybrid one-step
  renewal counterexample; conditional component obstruction for random spread
  components.
- **Conjectures/heuristic:** `T=O_C(log log N)` for halving+`a_i≤Cλ³` (Lemma M) —
  open; no complete cheap chain is proved or refuted here. Failure of (H) would
  not prove the square-root lower-bound conjecture (slow tapers/irregular chains
  remain), exactly as the draft states.
- **Dead ends recorded:** first-exit+(1)/(2)/(4) (quantitative `A^{68}`/`t^{13}`
  loss, §H.1); one-step energy/maxrep decay (false, §H.2); full-hull and
  fixed-trim core-density decay (false, far/geometric-tail examples, §H.4);
  net-recurrence `(A+1)^T` bound (too weak by `A/4` per level, §H.3).

**Recommendation:** do not formalise (1)–(5) as a route to the unrestricted theorem
(it does not improve 1/13). The mathematically meaningful next step is Lemma M
above (or a construction beating `log log N` steps — the separate construction
track), not more infrastructure.
