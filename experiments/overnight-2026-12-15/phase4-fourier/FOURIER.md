# Phase 4 — Fourier / Bohr-cell backward propagation: investigation

Date: 2026-12-15. Track: `experiments/overnight-2026-12-15/phase4-fourier/`.
No Lean work. Numerical evidence is labelled as such throughout.
Companion experiment record: `EXPERIMENT.md` in this folder.
Scripts/results: `scripts/fourier_stress.py`, `results/results.json`.

**Sources read first.** Repo `AGENTS.md`, `CURRENT_STATUS.md`,
`experiments/audit/STATUS.md` §H (Lemma M, first-exit, net lemma),
`experiments/historical/787-asymptotic-next/RANDOM-THINNING.md` §B–C,
`experiments/TEMPLATE.md`, `experiments/INDEX.md`, and (appeared during this
track) `experiments/overnight-2026-12-15/RETENTION-NOTES.md` (coordinator's
retention target (R) and ceiling). `phase2-capacity/CAPACITY.md` did **not**
exist at time of writing (folder contained only `scripts/` and `results/`);
Phase-2 definitions were taken from the mission statement and cross-checked
against `phase2-capacity/scripts/capacity.py` and
`phase2-capacity/results/calibration.md`, which agree with them.

**Status labels.** [Proved here] = complete argument below, paper proof.
[Conditional W] = uses the Phase-2 capacity package W1–W3 named in §0.
[Quoted] = standard theorem cited, not reproved here. [Conjecture/open].
[False as stated] = correction to a mission/coordinator phrasing, with reason.
[Numerical] = finite computation, `results/results.json`.

---

## 0. Setup, models, and what is assumed from Phase 2

Layers `F_0, …, F_t ⊆ ℤ`, finite, `F_{i+1}` a subset of the distinct-pair
midpoints of `F_i` (so `x, y ∈ F_i`, `x ≠ y`, `(x+y)/2 ∈ F_{i+1}` implies
`x+y = 2z` for some `z ∈ F_{i+1}`). Graph `G_i` on `F_i`: edge `x~y` iff
`x ≠ y` and `(x+y)/2 ∈ F_{i+1}`. `a_i = α(G_i) ≤ A`, `n_i = |F_i|`,
`N = n_0`, `λ = log(2N)`, `A = Cλ³`, and (where used) `n_i/4 ≤ n_{i+1} ≤ n_i/2`.
Hulls shrink: `min F_i ≤ min F_{i+1}`, `max F_{i+1} ≤ max F_i`, since midpoints
lie in `[min F_i, max F_i]`.

Capacity (mission/Phase-2 definitions): for a probability distribution `p`
supported on a finite set `F ⊆ ℤ`,
`E(p) = Σ_s (p*p)(s)²` (ordered pairs, convolution on ℤ),
`W(F) = 1 / min_p E(p)`, minimizer `p*` (exists: simplex compact, `E`
continuous), and the variational certificate
`ψ = (p*p*\tilde p)/E(p*)`, `\tilde p(s) = p(−s)`, `p = p*` below.
Write `q = p*\tilde p` (autocorrelation), `P2 = Σ_x p(x)²`, note
`q(0) = P2`, `Σ_s q(s) = 1`, `q(s) ≤ P2`, and by Plancherel on ℤ
`E(p) = Σ_s q(s)²` (equivalently `Σ_{a+b=c+d} p(a)p(b)p(c)p(d)` regrouped by
difference). `ψ ≥ 0` everywhere (convolution of nonnegative functions) and
`ψ` is supported on `F+F−F` (finite).

**Capacity package taken as hypothesis [Conditional W].** Phase 2 is proving
(we assume exactly):
- (W1) `Σ_{x∈ℤ} ψ(x) = 1/E(p*) = W(F)`.
- (W2) `ψ(x) ≥ 1` for `x ∈ F` (applied to `F = F_t`).
- (W3) `ψ(x) = 1` for `x ∈ supp p*`.
Consequences used below: `W(F) ≥ |F|` (sum (W1) over `x∈F`, terms `≥0`);
for `x ∈ supp p*`, `E(p*) = (p*q)(x) ≥ p(x)q(0) = p(x)P2` (the `y=x` term,
all terms `≥0`), hence **`max_{supp p*} p ≤ E/P2 = 1/D`** where
`D := P2/E(p*)` (§4–5), `|supp p*| ≥ D`, `P2 ≤ 1/D`, and
**`W(F) = D/P2 ≥ D²`** [Conditional W3]. Flag: `P2 ≤ 1/D` also follows from
`E ≥ P2²` (§5, unconditional), but `max p ≤ 1/D` needs (W3).

**Models chosen.**
- *Recurrence (§1–2):* integer model ℤ with characters `ξ_j : ℤ → 𝕋`
  (𝕋 = ℝ/ℤ, additive), in practice `ξ_j(x) = e^{2πiγ_j x/M}`.
  Boxes are preimages in ℤ of products of arcs in 𝕋^d. No wraparound issues.
- *Fourier (§4–5):* finite cyclic model `ℤ_M` with `M` chosen in §3 (transfer
  lemma: `M > R_0 + 2R_t`, `R_i = diam F_i`), so cyclic convolutions agree
  with integer convolutions on the relevant interval and `D_cyc = D_int`.
  Normalization is fixed in §4 and is essential (see correction F-d).

**Coordinator's target (from `RETENTION-NOTES.md`).** Retention (R):
`W(F_t) > N/(8A²)` at `t_R = ⌈4 log_2(2A)⌉`, which (with the Phase-2 ceiling
`W(F_t) ≤ 4A² n_{t+1}` if a further cheap step exists) would force
`T = O(log A) = O(log log N)`. Our §3 theorem is evaluated against (R) in §5.

---

## 1. Bohr recurrence — claimed bound is TRUE, via η-branches [Proved here]

**Theorem 1.** Let `ξ_1,…,ξ_d : ℤ → 𝕋` be homomorphisms, and choose
homomorphisms `η_j : ℤ → 𝕋` with `2η_j = ξ_j` (additive notation; e.g.
`ξ_j(x)=e^{2πiγ_jx/M}`, `η_j(x)=e^{2πiγ_jx/(2M)}`; two choices per `j`,
either works). Let `B = ∏_j I_j ⊂ 𝕋^d` be a box of arcs `I_j` of length
`ℓ_j ∈ (0,1)` (partition use: `ℓ_j = 1/L_j ≤ 1/2`), and
`Q = {x ∈ ℤ : ξ(x) ∈ B}`, `n_i(Q) = |F_i ∩ Q|`. Partition `F_i ∩ Q` by the
`2^d` **η-branches** `C_ε = {x ∈ F_i∩Q : η_j(x) ∈ I_j^ε ∀j}`, `ε∈{0,1}^d`,
where `I_j^0, I_j^1` are the two arcs of length `ℓ_j/2` comprising the
preimage of `I_j` under doubling `θ ↦ 2θ`. Then

```
n_i(Q) ≤ 2^d · A · (1 + n_{i+1}(Q)).
```

**Proof.** (i) *Branch midpoint lemma.* If `x,y ∈ C_ε` and `x+y = 2z`
(`z ∈ ℤ`), then `ξ(z) ∈ B`, i.e. `z ∈ Q`. Indeed in additive 𝕋 notation,
`ξ_j(z) = 2η_j(z) = η_j(2z) = η_j(x+y) = η_j(x)+η_j(y)`. Choose lifts of
`η_j(x), η_j(y)` in the interval `J_j^ε = J_j/2 + ε_j/2 ⊂ ℝ` (`J_j` a lift of
`I_j`, length `ℓ_j`; `J_j^ε` has length `ℓ_j/2 < 1/2`, so the lift is unique).
Their sum lies in `J_j + ε_j`, an interval of length `ℓ_j` whose image in 𝕋
is `I_j` (`ε_j ∈ ℤ`). Hence `ξ_j(z) ∈ I_j` for all `j`. ∎
The point: the square-root ambiguity `2θ(z) = θ(x)+θ(y)` is at the `η`-level
and is **bypassed** by working at the `ξ`-level: `ξ(z) = η(x)+η(y)` has no
ambiguity. Branching points by `η` (not by `ξ`) is essential.

(ii) *Domination.* Let `U ⊆ C_ε` be inclusion-maximal independent in
`G_i[C_ε]`. Then `|U| ≤ α(G_i[C_ε]) ≤ a_i ≤ A`. Every `x ∈ C_ε ∖ U` is
adjacent in `G_i[C_ε]` to some `u ∈ U` (else `U ∪ {x}` is independent).
Adjacency gives `z = (x+u)/2 ∈ F_{i+1}`, and by (i) `z ∈ Q`. For fixed `u`,
`x ↦ (x+u)/2` is injective (`x = 2z−u`), so `u` dominates at most
`n_{i+1}(Q)` points of `C_ε ∖ U`. Hence
`|C_ε| ≤ |U|(1 + n_{i+1}(Q)) ≤ A(1 + n_{i+1}(Q))`.

(iii) Sum over `ε ∈ {0,1}^d` (the `C_ε` partition `F_i∩Q` since
`2η(x) = ξ(x) ∈ B` forces `η(x)` into the doubling-preimage). ∎

**Conditions/edge cases.** `ℓ_j < 1` is needed (components disjoint, lifts
unique); partition arcs `ℓ_j = 1/L_j`, `L_j ≥ 2`, satisfy it. Half-open arcs
make the partition disjoint. Distinctness `x ≠ u` is automatic for neighbours.
If `C_ε ≠ ∅` then `a_i ≥ 1`; the bound with `A` in place of `a_i` is valid
as stated.

**Correction F-a (proof-route).** Partitioning *pairs* by which of the `2^d`
shifted boxes `Q+ε/2` their midpoint falls in proves only the weaker
`n_i(Q) ≤ A(1 + Σ_ε n_{i+1}(Q+ε/2))` (same domination, labels in `2^d` boxes).
That route does **not** prove Theorem 1 as stated. The η-branch proof above
does. [Numerical] Branch identity spot-checked: 2498 same-branch integer
pairs, 0 violations (`results.json: branch_identity`). Recurrence itself
checked on 30 small instances (`F_0=[48]`, random `F_1`, exact `α` by HiGHS
MILP): 0 violations (instances of a proved theorem; not independent evidence).

---

## 2. Backward iteration — exact losses [Proved here]

Put `B₀ = 2^d A` (rename to avoid clash with §5's `D`; `B₀ ≥ 2` if `d ≥ 1`,
`A ≥ 1`). Unrolling `n_i(Q) ≤ B₀(1+n_{i+1}(Q))` for `m = t−i` steps:

```
n_i(Q) ≤ B₀^m · n_t(Q) + Σ_{k=1}^{m} B₀^k,
Σ_{k=1}^{m} B₀^k = B₀(B₀^m − 1)/(B₀ − 1)   (B₀ > 1),   = m (B₀ = 1).
```

Empty terminal box (`n_t(Q)=0`): `n_0(Q) ≤ Σ_{k=1}^{t} B₀^k ≤ 2B₀^t` (`B₀≥2`).
Mission's `≤ (2^dA)^{t+1}` holds for `B₀ ≥ 2`
(sum `≤ B₀^{t+1}/(B₀−1) ≤ B₀^{t+1}`) but **fails for `B₀=1`** (`t > 1`) —
use the exact sum. [Correction F-f]

For a collection `𝒬` of boxes, summing:
`Σ_{Q∈𝒬} n_i(Q) ≤ B₀^m Σ n_t(Q) + |𝒬|·Σ_{k=1}^{m} B₀^k`.
If all boxes in `𝒬` are empty at `t`: `Σ n_0(Q) ≤ |𝒬|·S_t`,
`S_t := Σ_{k=1}^{t} B₀^k`. This `|𝒬|·S_t` is the loss in §3.

---

## 3. Combining with ψ — conditional retention theorem [Conditional W, on OSC]

Boxes partition 𝕋^d, hence partition ℤ. Call `Q` **good** if `Q ∩ F_t ≠ ∅`,
**bad** otherwise. The needed hypothesis is *oscillation control on good
boxes, restricted to relevant points*:

**(OSC)** There is `c₀ > 0` such that `ψ(x) ≥ c₀` for all `x ∈ F_0 ∩ Q`,
every good box `Q`. (Sufficient: `|ψ(x)−ψ(y)| ≤ 1−c₀` for `x,y` in a common
good box, plus (W2). §4 produces `c₀ = 5/8` under explicit Fourier/box
conditions.)

**Theorem 2 (additive retention).** Assume (W1),(W2) and (OSC). Then

```
W(F_t) ≥ c₀ · ( N − |𝒬_bad^{F_0}| · S_t )_+  ≥  c₀ · ( N − |𝒬| · S_t )_+,
```

where `𝒬_bad^{F_0}` = bad boxes meeting `F_0`, `S_t` as in §2.

**Proof.** Bad boxes have `n_t(Q)=0`, so by §2 `n_0(Q) ≤ S_t`; summing,
`#{F_0 in bad boxes} ≤ |𝒬_bad^{F_0}|·S_t`. Hence
`#{F_0 ∩ good} ≥ N − |𝒬_bad^{F_0}|S_t`. By (W1), nonnegativity of `ψ`, (OSC):
`W(F_t) = Σ_{x∈ℤ}ψ(x) ≥ Σ_{x∈F_0∩good} ψ(x) ≥ c₀·#{F_0∩good}`. ∎

Remarks. (1) The inequality is *subtractive*: retention `W ≳ N` follows as
soon as the loss `Λ := |𝒬|·S_t ≪ N`, however large `Λ` is compared to
polynomials in `A`. This corrects the coordinator's multiplicative-budget
conclusion in `RETENTION-NOTES.md` lines 44–55 for this route: there,
`(2^dA)^t = A^{Θ(log A)}` was compared against an `A²`–`A⁶` slack, giving
"plain counting cannot prove (R)". Under (OSC) the additive form is stronger:
e.g. `d = O(log A)`, `|𝒬| = exp(O(logA·loglogA))` still gives
`Λ = exp(O((logA)²)) ≪ N = e^{λ/2}` at `t = t_R` (§5). `d = O(1)` is
sufficient but not necessary for this route. (2) No per-good-box lower bound
on `F_0`-points is asserted or needed; a good box may contain no `F_0` point.
The mission's phrasing "cell containing an `F_t` point must contain `F_0`
points" is only true in the contrapositive aggregate sense above.
(3) [Correction F-e] `ψ_min(Q) := min_{x∈Q⊆ℤ} ψ(x) = 0` for every box
(`ψ` finitely supported, boxes infinite periodic), so any skeleton using
`ψ_min` over ℤ-boxes is degenerate; (OSC) restricted to `F_0∩Q` (or to
finite `ℤ_M`-boxes) is the correct form.

**Transfer lemma (cyclic → integer) [Proved here].** Let `R_i = diam F_i`,
`I = [minF_0 − R_t, maxF_0 + R_t]` (length `≤ R_0+2R_t ≤ 3R_0`), containing
`F_0 ∪ supp ψ`. Choose any integer `M > R_0 + 2R_t` (e.g. `M ≈ 3R_0`).
Embed `I ↪ ℤ_M` by translation; push `p` (on `F_t`) forward. Then cyclic
convolutions (`p*p`, triple) agree with integer convolutions on `I`
(supports of `p*p` and triple have lengths `2R_t, 3R_t ≤ R_0+2R_t < M`, no
wrap aliasing), `E_cyc = E_int`, `D_cyc = D_int`, and (OSC) for `ψ_cyc` on
`ℤ_M`-boxes (characters `γ_jx/M`) implies (OSC) for `ψ_int` at points of
`F_0`. The price is in Fourier counting: `M·P2` with `M ≈ 3R_0`, not `≈3R_t`
(§5) — a genuine loss when hulls shrink (see §6, AP/cardinality discussion).

---

## 4. Fourier split — threshold `1/(8D)` is correct (unnormalized) [Proved here]

**Normalization (fixed throughout).** On `ℤ_M`, for `γ ∈ ℤ_M`:
`p̂(γ) = Σ_x p(x) e^{−2πiγx/M}` (so `p̂(0)=1`, `|p̂|≤1`), inversion
`f(x) = (1/M)Σ_γ f̂(γ)e^{2πiγx/M}`, Parseval `Σ_γ|p̂(γ)|² = M·P2`.
Then `E = Σ_s(p*p)(s)² = (1/M)Σ_γ|p̂(γ)|⁴` and
`ψ̂(γ) = |p̂(γ)|²p̂(γ)/E` (since `(p*p)̂=p̂²`, `\tilde p̂ = conj(p̂)` for real
`p`), `Σ_xψ(x) = ψ̂(0) = 1/E` ✓ (W1).

**Theorem 3 (tail).** Let `τ>0`, `S_τ = {γ : |p̂(γ)| ≥ τ}`,
`ψ = ψ_{S_τ} + ψ_{S_τ^c}` the Fourier partial sums. Then for every `x`,
`|ψ_{S_τ^c}(x)| ≤ τ·D`, `D := P2/E`.

*Proof.* `|ψ_{S^c}(x)| ≤ (1/(ME))Σ_{γ∉S}|p̂(γ)|³
≤ (1/(ME))·τ·Σ_γ|p̂(γ)|² = (1/(ME))·τ·M·P2 = τD`. ∎

With `τ = 1/(8D)`: tail `≤ 1/8` pointwise. **The mission threshold is correct**
in this normalization; the `M` in `Σ|ψ̂| ≤ M·D·max|p̂|` is cancelled by the
`1/M` in inversion. [Correction F-d] In unitary normalization
(`p̂_u = p̂/√M`) the same condition reads `|p̂_u| ≥ τ/√M`; quoting `1/(8D)`
for unitary coefficients without the `√M` would be wrong.
[Correction F-g] "Below threshold" means `|p̂(γ)| < τ` (small Fourier
coefficients), **not** small integer `|γ|` (γ near 0 has `|p̂|≈1`, in `S_τ`).
[Correction F-b] Tail `≤1/8` pointwise gives oscillation contribution
`≤1/4` between two points. Total: if main-term oscillation `≤1/8` (§4.1),
then `|ψ(x)−ψ(y)| ≤ 3/8` on a box and **`c₀ = 1 − 1/8 − 1/8 − 1/8 = 5/8`**
(not `3/4`; that would need e.g. `τ=1/(16D)`).

### 4.1 Main-term oscillation and box systems

For `x,y` in one box, `|ψ_{S}(x)−ψ_S(y)| ≤ (1/(ME))Σ_{S}|p̂|³·2π·d_𝕋(γx/M,γy/M)`
(`|e^{2πiu}−e^{2πiv}| ≤ 2π d_𝕋(u,v)`) `≤ 2π·d_max·D`, using
`Σ_S|p̂|³ ≤ Σ|p̂|² = MP2`. So main oscillation `≤1/8` iff
`d_max := max_{γ∈S} d_𝕋(γx/M,γy/M) ≤ 1/(16πD)`. Two ways to achieve this:

(a) **All-of-`S` boxes (unconditional).** Box characters = all `γ∈S_τ`
(`d_box = K := |S_τ|`, `L ≥ 16πD` divisions each): `d_max ≤ 1/L`. Counting
(proved, Parseval): `K ≤ MP2/τ² = 64D²·MP2`. Boxes `|𝒬| ≤ L^K`, recurrence
branching `2^K`. Always valid for (OSC); usually useless for counting (§5).

(b) **Dissociated boxes (needs Chang-type input).** Let
`Λ₀ ⊆ S_τ` be inclusion-maximal dissociated (`Σ ε_jγ_j = 0`,
`ε_j∈{−1,0,1}`, implies all `ε_j=0`). Then [Proved here] every
`γ∈S_τ` is `Σ_j ε_j(γ)γ_j` with `ε_j∈{−1,0,1}`: otherwise
`Λ₀∪{γ}` is dissociated (a relation with `γ`-coefficient `±1` puts `γ` in
the `{-1,0,1}`-span; with coefficient `0` contradicts dissociatedness).
Box characters = `Λ₀` (`d=|Λ₀|`), `L ≥ 16πDd` divisions: for
`γ=Σε_jγ_j`, `d_𝕋(γx/M,γy/M) ≤ Σ|ε_j|/L ≤ d/L ≤ 1/(16πD)`. Boxes
`|𝒬| ≤ L^d`, branching `2^d`.

**Correction F-c.** An arbitrary spanning *basis* does **not** suffice:
coefficients `γ = Σn_jγ_j` with `|n_j|` large give `d_𝕋` bound
`Σ|n_j|/L_j`, useless unless `L_j` exceeds the coefficient size or the
order of `γ_j` (exact phase isolation). In `ℤ_M` (cyclic) the span of any
set is generated by one element, so "span dimension" collapses to 1 —
the correct Chang parameter is the **dissociated size** `d`, with
`{-1,0,1}` coefficients as above. Counterexample to basis boxes:
AP of §6, character `γ=1` alone (span = everything), oscillation `1.12`
at every `L ≤ 64` tested. [Numerical]

**Chang input [Quoted, not reproved].** We need: there is an absolute
`C_Ch` such that every dissociated `Λ ⊆ S_ρ(μ)` (μ a probability measure on
`ℤ_M`, `μ̂` unnormalized as above) has
`|Λ| ≤ C_Ch·ρ^{−2}·log(2 + M·Σμ²)`.
For `μ` uniform on `A ⊆ ℤ_M` this is the standard form with
`MΣμ² = M/|A| = 1/density` (Chang's theorem for indicators; standard proof
via dissociated sets, Rudin/Bessel — not reproduced here). For general `μ`
the `log(M·P2)` form is what is needed; we **flag** that we did not verify
the general-measure statement against literature in this track.
If only a `log(1/min_{supp}μ)` version were available, it would be useless
here: a minimizer `p*` can a priori have exponentially tiny atoms (no lower
bound proved), while `log(MP2)` is controlled in §5 via `P2 ≤ D_0/n_t`.
With `ρ = τ = 1/(8D)`: `d ≤ 64·C_Ch·D²·log(2+MP2)`.

---

## 5. The parameter D — range, examples, low-D theorem, high-D gap

**Range [Proved here].** `1 ≤ D ≤ 1/P2`. (Proof in §0: `E = Σq² ≤ max q = P2`
gives `D ≥ 1`; `E ≥ q(0)² = P2²` gives `D ≤ 1/P2`. Also
`E ≥ Σ_d p(d)⁴` since `(p*p)(2d) ≥ p(d)²` — weaker than the `q(0)` term.)
Also `D ≤ |supp p|` (`P2 ≥ 1/|supp|`). For minimizer `p*` on `F`, `|F|=n`,
let `R(F) = max_s #{(x,y)∈F² : x+y=s}` (ordered). Then [Proved here]
`E(p_u) ≤ R/n²` for uniform `p_u`, so `W(F) ≥ n²/R(F)` and
`n/R(F) ≤ D* ≤ n` for the minimizer's `D* = D(p*)`
(`P2* ≥ 1/n`, `E* ≤ R/n²`).

**Examples.**
- Uniform interval `[n]` (ℤ): `E = (2n²+1)/(3n³)` exactly
  (`Σ_{j}j²` count), `D = 3n²/(2n²+1) → 3/2`. AP with step `s`: identical
  by scaling. Subgroup of `ℤ_M`: `D = 1`. `δ_0`: `D=1`.
  (Minimizer `D*` for intervals is **not** the uniform value: Phase-2
  calibration gives `W(interval_n)/n → ≈1.74`, vs uniform `1.5`; `D*`
  there was not reported. Low-D below means `D* ≤ D_0` for the minimizer.)
- Uniform Sidon `|F|=n` (all unordered pair sums distinct):
  `E_unif = (2n²−n)/n⁴`, `D_unif = n²/(2n−1) ≈ n/2`, `R=2`, `W ≥ n²/2`.
  For the minimizer `D* ≥ n/R = n/2` (proved above): Sidon forces high `D*`.
- Random `α`-density subset of an interval (heuristic): `D_unif ≈ 1/α`.
  [Numerical] `α=1/8`, `n=119` in `[960]`: `D_unif = 10.75`, `K_τ = 2844/2880`.

**Low-D theorem [Conditional W + Quoted Chang].** Assume `D* ≤ D_0`
(`D_0` absolute), (W1)–(W3), transfer `M` as in §3, `g_0 = R_0/N`
(average gap of `F_0`). Then with `τ=1/(8D*)`, `d ≤ 64C_ChD_0²log(2+MP2)`,
`L = ⌈16πD_0d⌉+1`, boxes by a maximal dissociated `Λ₀ ⊆ S_τ`,

```
W(F_t) ≥ (5/8)·( N − L^d · Σ_{k=1}^{t}(2^dA)^k )_+.
```

`MP2` control: `P2* = D*/W* ≤ D_0/n_t` (using `W* ≥ n_t`), so
`MP2 ≤ (3R_0+1)D_0/n_t ≤ (3g_0+1)D_0·4^t` (using `n_t ≥ N/4^t`),
`log(2+MP2) ≤ t·log4 + log(2+(3g_0+1)D_0) ≤ 2t + log(2+(3g_0+1)D_0)`,
`d = O(D_0²(t + log g_0 + log D_0))`.
Loss log: `log Λ ≤ d·log L + t((d+1)log2 + log A) + log2`.
At coordinator's `t_R = ⌈4log_2(2A)⌉` (`log A = 3logλ + O(1)`), if
`log g_0 = O(log λ)` (dense hull, e.g. interval `g_0=1`, AP step
`λ^{O(1)}`), then `d = O(logλ)`, `logΛ = O((logλ)²) ≪ λ/2 = logN`, so
`Λ ≤ N/2` for large `N` and **`W(F_t) ≥ 5N/16 > N/(8A²)` — retention (R)
holds in this case** (no explicit `N_0` without explicit `C_Ch`).
Retention range of this argument: `logΛ ≪ logN`, roughly
`t ≪ √(logN)` when `d ≍ t` (hull-shrinkage regime `MP2 ≍ 4^t`), far beyond
`t_R = O(loglogN)` but short of `logN/loglogN`. If `g_0` is huge
(`log g_0 ≫ (logλ)²`, e.g. AP step `s = e^{√λ}`), the bound is vacuous —
this is a failure of the route, not of retention (AP is interval-isomorphic;
§6). The all-`S` system (a) needs no Chang but has `K ≤ 64D_0²MP2`;
with `MP2 = O(1)` (e.g. `M ≈ 3R_t`, dense `F_t`) it also gives `d_box=O(1)`;
with `M≈3R_0≫R_t` it is typically far worse than (b).

**High-D obstruction (precise gap) [Proved pieces + open].** Proved:
`W ≥ max(n_t, n_t²/R_t)` and [Cond. W3] `W ≥ D*²`, `D* ≥ n_t/R_t`.
Propagation needs `D* ≤ D_0` (else `τ` small, `d ≲ D*²log(MP2)` large,
`L ≳ D*d`, `Λ` vacuous). Trivial bounds give (R) iff
`max(n_t, n_t²/R_t, D*²) > N/(8A²)`. **Gap regime:** `R_t` intermediate
(e.g. `R_t ≈ n_t/A³`), `D*` intermediate (e.g. `D* ≈ A³`:
`D*² = A^6 ≪ N/A²`, `n_t²/R_t ≈ A³n_t`; at worst-case `n_t = N/4^{t_R}
= N/(2A)^8` this is `≈ N/(256A^5) ≪ N/(8A²)`), and `MP2` large.
Such an `F_t` alone exists (random `A^{−3}`-density subset of a short
interval: `R≈n_t/A³`, `D_unif≈A³` — heuristic/numerical pattern of §6),
but whether it can occur as layer `t_R` of a chain with `a_i ≤ A` and
halving ratios is exactly the Lemma-M-type question (audit §H.4): **open**.
High `D*` does not by itself refute retention (Sidon: `W≈n²/2` huge);
intermediate `D*` with intermediate `R_t` is the unresolved regime.
`D* ≥ n_t/R_t` is only a lower bound: `D*` can exceed it (minimizer
spreading over a Sidon-like part while `R_t` comes from a dense block),
in which case `W ≥ D*²` rescues retention — no dichotomy `D*≤D_0` vs
`R_t` small is proved here. [Conjecture/open]

---

## 6. Stress tests [Numerical]

Script `scripts/fourier_stress.py`, seed-fixed where random, output
`results/results.json`. All `p` below are **uniform** (not minimizers)
unless stated; `ψ` is the uniform-`p` certificate (which may violate (W2)
— e.g. interval uniform `ψ_min` on support `0.756 < 1` — so these test the
Fourier/box mechanism, not the full conditional theorem).

| case | `D_unif` | `K_τ` | box system | max osc. (boxes meeting supp) | min `ψ` there |
|---|---|---|---|---|---|
| interval `n=120, M=360` | 1.500 | 13 | `γ=1`, `L=32` | 0.124 | 0.707 |
| AP step12 `n=120, M=4320` | 1.500 | 156 | `γ=1`, `L≤64` | **1.125** | **≈0** |
| AP step12 refined | 1.500 | 156 | mod-12 × intervals, `L_1=32` | 0.124 | 0.707 |
| Sidon greedy `n=36, M=16384` | 18.25 | 16366/16384 | `γ=1`, `L≤64` | 0.972 | 0.028 |
| random `α=1/8, n=119, M=2880` | 10.75 | 2844/2880 | `γ=1`, `L=64` | 0.365 | 0.563 |
| `ℤ_61²` 1 line | 1.0 | 61 | coord. blocks | 1.0 | ≈0 |
| `ℤ_61²` 2 lines | 3.73 | 121 | coord. blocks | 1.80 | 0.092 |
| `ℤ_61²` 3 lines | 6.78 | 181 | coord. blocks | 2.09 | 0.296 |

Tail bound verified in all 1-D cases: actual `max|ψ_{S^c}| ≤ 0.0017 ≪ τD = 0.125`
(the bound `τD` is loose when `|p̂|` decays; it is sharp only as a worst-case
Parseval estimate).

**Verdicts.**
- *AP step `s`:* `ψ≈const` **fails** for span-basis (`γ=1`) boxes at every
  `L≤64` (`ψ` is `≥0.756` on multiples of `s` in support, `0` off them;
  any box of length `> s` mixes both). It **holds** for the refined system
  (residue mod `s` — character of order `s` with `L≥s` isolating the exact
  phase — times intervals): `osc 0.124`, but `#boxes ≈ s·L_1`. Retention
  itself does not fail (AP ≅ interval; Phase-2 `ap_step5` ratio `1.727`),
  but total-box counting `Λ ≈ s·L_1·S_t` is vacuous for large `s`. The
  sharper `|𝒬_bad^{F_0}|` in Theorem 2 fixes AP-as-`F_0` (only one residue
  meets `F_0`) but is not bounded in general. **Route lossy, retention fine.**
- *Interval:* `γ=1`, `L=32` already gives `osc 0.124 ≤ 3/8`. Warning:
  powers-of-two character boxes at the tested parameters collapsed to
  singletons in `ℤ_360` (`360` boxes, `osc=0` trivially) — over-refinement
  disguised as constancy; box counts must be audited, not just oscillations.
- *Sidon:* `K_τ ≈ M` (threshold `τ≈0.0068`, typical `|p̂|≈1/√36≈0.17≫τ`):
  no nontrivial box system; constancy fails (`osc 0.97`). But
  `W_unif = 657 ≈ n²/2`: retention at `F_t`-level is trivially strong.
  **Constancy fails, retention does not.**
- *Random density `α`:* `D≈1/α`, `K_τ≈M`; `γ=1` boxes at `L=64` give
  `osc 0.365` (≤3/8) but `min ψ = 0.563 < 5/8`. Intermediate regime of §5.
- *2-D strips (`ℤ_61²`, group model):* single line is a subgroup
  (`D=1`, `ψ = 1_line` exactly); coordinate boxes mix line/off-line
  (`osc=1`). Two/three independently oriented lines: `D=3.7/6.8`,
  coordinate-block osc `1.8–2.1`, min `ψ` in meeting blocks `0.09–0.30`:
  **ψ≈const fails for coordinate boxes.** Refined boxes exist in principle
  (characters vanishing on each line, e.g. `(1,−1)`, `(2,−1)`, plus an
  along-line character; exact phases = singletons), and the all-`S` system
  (`K=121`) gives constancy only with astronomically many boxes.
  `W_unif` is large (451, 1227 vs supports 121, 181): no `F_t`-level
  retention failure. Caveat: `ℤ_61²` is an abstract finite-group model;
  embedding `ℤ²`-strips into a ℤ midpoint chain (base-`B` encoding,
  carry-free range) was not tested — chain-level verdicts do not transfer
  automatically.

---

## 7. Summary of verdicts

| Task | Verdict |
|---|---|
| 1. Bohr recurrence `n_i(Q)≤2^dA(1+n_{i+1}(Q))` | **[Proved here]** via η-branches (Thm 1). Pair-branch/shifted-box route proves only the orbit-sum version (F-a). Needs arc length `<1`. |
| 2. Backward iteration | **[Proved here]** exact: `n_0(Q) ≤ B₀^t n_t(Q) + Σ_{k=1}^t B₀^k`, `B₀=2^dA`; empty: `≤ Σ_{k=1}^t B₀^k ≤ 2B₀^t` (`B₀≥2`); collection: `|𝒬|·S_t`. `≤B₀^{t+1}` fails at `B₀=1` (F-f). |
| 3. ψ combination | **[Conditional W + OSC]** `W(F_t) ≥ c₀(N−|𝒬|S_t)_+` (Thm 2). Additive loss; `ψ_min` over ℤ-boxes is `0` (F-e). |
| 4. Fourier split | **[Proved here]** tail `≤τD=1/8` at `τ=1/(8D)` (unnormalized; F-d, F-g). Oscillation total `≤3/8`, `c₀=5/8` (F-b). All-`S` boxes unconditional, `K≤64D²MP2`. Dissociated boxes need **[Quoted Chang]**, `d≤64C_ChD²log(2+MP2)`; arbitrary span basis insufficient (F-c). |
| 5. Low-D / high-D | `1≤D≤1/P2`, interval `→3/2`, Sidon `≈n/2` **[Proved]**. Low-D (`D*≤D_0`, dense hull): retention (R) at `t_R` **[Conditional W+Chang]**. High-D: `W≥max(n_t,n_t²/R_t,D*²)`; intermediate-`D*`/`R_t` gap **[open**, Lemma-M-related]. |
| 6. Stress test | **[Numerical]** Constancy fails for naive boxes (AP `γ=1`, Sidon, strips); holds for refined boxes at higher box-count cost. No `F_t`-level retention failure in tested models; chain-level realizability untested/open. |

**Bottom line.** The recurrence and Fourier tail are exactly as claimed
once branches are `η`-branches and normalization is unnormalized. The route
proves retention (R) **conditionally** (W-package + quoted Chang) in the
low-minimizer-`D`, dense-hull regime, with additive loss
`Λ = L^d·Σ_{k≤t}(2^dA)^k`, `d = O(D_0²(t+log g_0))` — at `t_R` this is
`exp(O((loglogN)²)) ≪ N`. It does not close the problem: the quoted
general-measure Chang bound, the intermediate-`D*` regime, and sparse-hull
(`g_0` large) cases remain open, and are the same difficulty as Lemma M.
Next step if pursued: verify the `log(MP2)` Chang form for arbitrary
densities in literature, and a dichotomy for `D*` vs `R_t` under the chain
hypotheses (not just at `F_t` level).
