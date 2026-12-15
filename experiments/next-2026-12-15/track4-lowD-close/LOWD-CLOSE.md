# Track 4 — Closing the low-D retention theorem: the quoted Chang input is unnecessary

Date: 2026-12-15. Track: `experiments/next-2026-12-15/track4-lowD-close/`.
Companion experiment record: `EXPERIMENT.md`. Numerics:
`scripts/general_chang_stress.py`, `results/results.json` (sanity checks only).

**Sources read first.** Canonical `AGENTS.md`, `CURRENT_STATUS.md`;
`experiments/overnight-2026-12-15/STATUS.md` §§4–5, 8–9;
`phase4-fourier/FOURIER.md` (esp. §§0–5, low-D theorem at lines 308–334,
quoted Chang at lines 268–280);
`phase2-capacity/CAPACITY.md` (W1 §1, W2 §2, W3 §3);
frozen Lean tree `proofs/analytic/Erdos787Analytic/` files listed in §2
(read verbatim; **not** re-run — no new Lean work tonight, per instructions).

**Status labels.** [Proved here] = complete paper proof in this note.
[Conditional W] = uses W1–W3 of `CAPACITY.md` (proved on paper there).
[Lean-checked, frozen] = theorem read verbatim in the frozen tree at the
cited `file:line` (that tree's `verify_all` had just passed elsewhere;
we did not rerun it). [Numerical] = finite computation, labelled as such.

---

## 0. Verdict

**Closed unconditionally modulo W1–W3 (paper proofs) + Theorem A
(paper proof, Track 1).** The single quoted-but-unverified input of
the Phase-4 low-D theorem —

> `d ≤ C_Ch·ρ^{-2}·log(2+MP2)` for dissociated subsets of the large
> spectrum of a *general* probability measure `p` on `Z_M`
> (`FOURIER.md:268-280`, quoted as unverified),

— is **proved on paper** (Track 1, `../track1-chang/CHANG.md` §2,
Theorem A; independently re-derived in §3 below) with the explicit
constant `C_Ch = 2` and the stronger logarithm `log(MP2)` in place of
`log(2+MP2)`:

**Theorem G (general-measure Chang).** *Let `G` be a finite abelian group,
`|G|=M`, `p` any probability on `G`, `P2 = Σ_x p(x)²`,
`p̂(γ) = Σ_x p(x)·conj(γ(x))`. For every dissociated `σ` in the dual group,*
```
Σ_{γ∈σ} |p̂(γ)|²  ≤  2·log(M·P2).
```

No minimizer property, no lower bound on atoms (`c0`, `min p`), and no
comparability of `p` to uniform on its support is used. The proof (§3)
is the frozen Bernstein exponential argument (`BernsteinChang.lean`,
[Lean-checked, frozen] ingredient `sum_exp_bern_le`) with two changes:
weighted Jensen/Cauchy–Schwarz under `p` instead of uniform-over-a-subset,
and one Cauchy–Schwarz under the uniform measure against the density
`Mp`, whose `L²`-norm is exactly `√(MP2)`. This replaces the
`|G|/|A|`-enlargement step of the subset proof and removes tiny-atom
blow-up entirely.

Consequently the Phase-4 low-D retention theorem re-derives with all
constants explicit (§5, Theorem R + Corollary), conditional **only** on
[Conditional W] W1–W3 and Theorem A (both paper proofs; Theorem A is
`CHANG.md` §2, algebra identical to §3 here up to the reparametrization
`t↦2t`) and the elementary Fourier/Bohr lemmas of `FOURIER.md` §§1–4
(themselves proved there). The quoted bound is no longer an unverified
quote. The retention constant is unchanged: tail ≤ 1/8 each at
`τ=1/(8D*)`, main oscillation ≤ 1/8, total ≤ 3/8, hence **`c0 = 5/8`**
and `W(F_t) ≥ 5N/16` once the explicit loss `Λ ≤ N/2`.
`C_Ch=2` enters only through the dimension bound, in the two equivalent
forms tracked in §5.3:
`d ≤ 128·D*²·log(2+MP2)` (Track-1 Theorem A, Phase-4 quoted form) and
`d ≤ 128·D*²·log(MP2)` (sum form; stronger since `MP2≥1`).

Scope honesty: this closes only the *low-D, quantified-hull* case (§5).
It does not touch intermediate-`D*` realizability, the sparse-hull
regime beyond the explicit inequality in §5.4, Lemma M's successor, or
any unrestricted bound on `g`. Nothing here is Lean-checked (new
combination); §7 is the formalization roadmap.

---

## 1. Normalizations (so that Lean and paper statements match)

- Lean: `fourierCoeff f ψ = (card G)⁻¹ Σ_x f(x)·conj(ψ x)`
  (`FiniteFourier.lean:24-25`); Parseval
  `Σ_ψ ‖fourierCoeff f ψ‖² = (card G)⁻¹ Σ_x ‖f x‖²` (`:179-181`).
- `densityOfSubset A x = |G|/|A|` on `A`, else 0
  (`ChangDissociated.lean:242-244`), so
  `fourierCoeff (densityOfSubset A) γ = (1/|A|) Σ_{x∈A} conj(γ x)`
  (`:630-648`, `fourierCoeff_densityOfSubset_apply`) — exactly the
  probability-normalized `μ̂_A(γ)` of `FOURIER.md` §4 (`:210-215`,
  unnormalized sum `Σ_x p(x)e^{-2πiγx/M}`, `|p̂(0)|=1`).
- For a general probability `p`, the matching Lean object is
  `f_p(x) = M·p(x)` (real density, uniform mean 1):
  `fourierCoeff f_p γ = Σ_x p(x)conj(γ x) =: a_γ`, `|a_γ| = |p̂(γ)|`,
  and Parseval gives `Σ_γ |a_γ|² = M·P2`.

---

## 2. Inventory: exactly what the frozen Lean tree gives (and does not give)

All paths are under `proofs/analytic/Erdos787Analytic/`. "Role" is judged
against Phase 4's need: bound the size `d` of a maximal dissociated
`Λ₀ ⊆ S_τ(p*)`, `τ=1/(8D*)`, `p*` an energy minimizer, with
`{-1,0,1}`-representation of `S_τ` by `Λ₀` for box oscillation.

| # | Lean theorem (file:line) | Exact statement (essence) | Role / gap for Phase 4 |
|---|---|---|---|
| L1 | `DissociatedSet` def, `ChangDissociated.lean:20-22`; `exists_maximal_dissociated_span`, `:121-124` | Subset sums all distinct; maximal dissociated `D⊆Spec` spans `Spec` in the **subgroup-closure** sense | Structural half. Subgroup span allows arbitrary integer coefficients — **insufficient** for boxes (`FOURIER.md:258-266`, correction F-c). The `{-1,0,1}` upgrade is elementary/paper (§5.2) and is in the tree only in modulo form (L8). |
| L2 | `largeSpectrum_subset_span_maximal_dissociated`, `ChangDissociated.lean:164-176` | Same span conclusion for the η-large spectrum of **any** `f:G→ℂ` (applies to `f_p`) | No cardinality bound. |
| L3 | `two_pow_card_le_of_dissociated`, `:181-183`; `card_le_log_two_of_dissociated`, `:193-199` | `2^|D| ≤ |G|` | Gives only `d ≤ log₂M = O(λ)` — loss `exp(O(λlogλ))`, vacuous (§5). |
| L4 | `card_mul_sq_le_of_subset_largeSpectrum`, `:202-207` | Parseval: `|D|η² ≤ (card G)⁻¹Σ‖f‖²` for any `f` | For `f_p`: `d ≤ MP2/τ²`, polynomial in `λ` at `t_R` — still vacuous for the loss. Logs, not polynomials, are needed. |
| L5 | `sum_exp_bern_le`, `BernsteinChang.lean:349-368` (via `exp_mul_le_cosh_add_sinh_mul :23-34`, `sum_bernFactor_mul_char_eq_zero :221-290`, `sum_bernFactor :294-344`) | For **arbitrary** `a : dual→ℂ` and dissociated `σ`: `Σ_x exp(t·bernFun a σ x) ≤ |G|·∏_{γ∈σ} cosh(t‖a_γ‖)` | **The load-bearing ingredient.** Proved here (§3.1, paper sketch = Lean proof) and reused verbatim for general `p`. |
| L6 | `sum_norm_sq_fourierCoeff_le_two_mul_log`, `BernsteinChang.lean:447-450` (+ cardinality `:528-537`, spanning `:542-557`; clean copies `Swarm08Chang.lean:28-93`) | `Σ_{γ∈σ}‖fourierCoeff (densityOfSubset A) γ‖² ≤ 2log(|G|/|A|)` for dissociated `σ`, nonempty `A⊆G` | Uniform-measure Chang with `C=2`. **Not** the `p*` spectrum: `a_γ` is tied to `densityOfSubset A` through the uniform-over-`A` average (`bernFun_avg_subset :400-441`) and the `Σ_A ≤ Σ_G` enlargement (`:465-487`). §3 changes exactly this step. |
| L7 | `IsDissociatedWrtMeasure` def `:31-34`; `avg_exp_sum_le_of_isDissociatedMeasure :37-43`; `sum_sq_le_of_isDissociatedMeasure :126-132`; `card_mul_sq_le_of_isDissociatedMeasure :311-324` (`RelativeMeasure.lean`) | If `Λ` is `K`-dissociated wrt weight `w≥0` (every Riesz product has `w`-expectation ≤`e^K`) and `w≥c0>0` on nonempty `X`, then `Σ_{γ∈Λ}‖fourierCoeff (densityOfSubset X) γ‖² ≤ 2log((c0|X|)⁻¹)+2K` | Weighted Sanders engine, but bounds **uniform-`X` coefficients**, needs `c0 = min_X w`. Setting `w=p*`, `X=supp p*` bounds the wrong spectrum with `log(1/(c0|X|))`; `c0→0` blows up (numerics §6: min atom `10⁻¹²` gives bound `44.2` vs true `2log(MP2)=1.39`). Minimizers have no proved lower atom bound — W3 gives the opposite (`p≤1/D`, `FOURIER.md:56-58`). Insufficient as stated; its Jensen/CS pattern is adapted in §3. |
| L8 | `IsDissociatedModulo` def `:600-605`; `exists_maximal_isDissociatedModulo :608-629`; `exists_rep_modulo_of_maximal :631-743`; `sum_weighted_riesz_le_of_dissociatedModulo :332-342`; `isDissociatedMeasure_log_two_of_dissociatedModulo :583-598` (`RelativeMeasure.lean`) | Dissociated-modulo-`S` (no nontrivial `{-1,0,1}` sum lands in `S`); maximal such `Δ⊆Spec` exists; every `χ∈Spec` is `Σ ε_γ·γ + φ`, `ε∈{-1,0,1}`, `φ∈S` (needs `0∈S`, `S` negation-closed) | With `S={0}` this is exactly the `{-1,0,1}`-representation Phase 4 needs (roadmap §7). The `θ·2^|Δ|` Riesz bound is the Sanders-route engine (not needed here). |
| L9 | `sum_sq_le_of_isDissociatedWrt :129-133`, `card_mul_sq_le_of_isDissociatedWrt :314-325` (`RelativeEntropy.lean`) | `Λ` 1-dissociated wrt uniform `μ_{B0}`, `X⊆B0` ⇒ `Σ_{Λ}‖μ̂_X‖² ≤ 2log(|B0|/|X|)+2` | Uniform relative Chang, no `dlog(1/ρ)` term. Still uniform-`X` coefficients. |
| L10 | `card_mul_sq_le_relative :28-35`, `exists_dissociated_span_relative :77-94` (`RelativeChang.lean`) | `X⊆Bohr(Γ,ρ)` ⇒ dissociated `σ` in `δ`-spectrum of `μ_X`: `|σ|δ² ≤ 2(log(|Bohr(Γ,ρ)|/|X|)+|Γ|log(10/ρ))` | Weak relative form (extra `dlog(10/ρ)`). Ambient proof + Bohr size (`BohrSets.lean:244-247`, `|Bohr|≥(ρ/10)^d|G|`). Not applicable to `p̂*` without transfer. |
| L11 | `exists_dissociatedModulo_card_bound :50-73`; `exists_clean_bohr_closeness :148-172`; `exists_dissociated_bohr_closeness_clean :269-296`; `exists_closeness_of_setup :537-558` (`SandersAssembly.lean`) | Clean Chang–Sanders for `μ_X`, `X⊆Bohr(Γ,ρ)`, `Γ` **nonempty**, `Bohr(Γ,ρ)` regular, `0<ρ≤2`, `0<δ≤1`, `0<ν≤1`: `Δ` dissociated-modulo `bohrLargeSpec(Γ,ρ')`, `|Δ|δ² ≤ 2log(2|B|/|X|)+2log2`, representation `χ=ΣεΔ+φ`, `φ∈S`, and `‖γt−1‖≤ν` for `γ∈Spec_δ(μ_X)`, `t∈Bohr(Γ∪Δ,ρ'')`, `(2|Δ|+2)ρ''≤ν`, `ρ'' ≥ ρνδ²/(10⁶|Γ|²(1+(2log(2|B|/|X|)+2log2)))` (`:290-293`) | The Beker-form theorem quoted in the task. Three mismatches for Phase 4: (i) spectrum is `μ_X`'s, not `p*`'s — transfer Lemma missing/false for arbitrary `p` (§4); (ii) `Γ` nonempty + regularity (dummy `Γ={0}` needs a regularity check not in the tree); (iii) boxes would be Bohr cells, not the product-arc boxes of `FOURIER.md` Thm 1 — a coset-partition variant would have to be proved. Radius itself is only polynomially small (`log(1/ρ'')=O(log(1/δ)+loglog(2M/n)+loglog(1/ρ))`), so radius is **not** the blocker; (i) is. Not needed: §3 bypasses all three. |
| L12 | `sum_activeIndicator_mul_sq_le_log_div :993-997`; `sum_norm_sq_half_le_log_add_chiSq_half :2113-2139` (`ChangEntropyIncrement.lean`) | Entropy/χ² telescoping for an ordered family `γ:Fin k→dual` vs uniform `A`: active count `·η²/2 ≤ log(|G|/|A|)`; `Σ‖â‖²/2 ≤ log(|G|/|A|)+chiSq/2` | Uniform-`A`, ordered-family bounds; `chiSq` term blocks a clean dissociated bound. Not used. |

**Bottom line of the inventory.** The tree contains the Bernstein
exponential lemma in full generality (L5, arbitrary `a`) and the
uniform Chang bound (L6). It does **not** contain a general-probability
Chang bound: L7 bounds the wrong coefficients under a `c0` hypothesis,
L11 bounds the wrong spectrum inside a Bohr set. Theorem G (§3) is the
missing statement, proved by modifying L6's proof at exactly the
uniform-averaging step.

---

## 3. Theorem G (= Track 1 Theorem A): general-measure Chang, proved on paper

*Cross-reference.* Track 1 (`../track1-chang/CHANG.md` §2) proves the
identical sum bound `Σ_σ|p̂|²≤2log(MP2)` (its Theorem A) by: Bernstein
uniform bound at `2t`, Jensen under `p`, and the `L²` transfer
`E_p[e^{tB}] ≤ √(MP2)·√(E_U[e^{2tB}])` applied directly at `t=1/2`
(its Step 3, `CHANG.md:120-137`); combined:
`e^{tS1}≤√(MP2)e^{t²S1}` for all `t>0`. The derivation below inserts
one extra Cauchy–Schwarz under `p` and evaluates at `t=1/4`, giving
`exp(2tS1)≤√(MP2)exp(4t²S1)` — the same inequality under `t↦2t`, and
the same optimized consequence `exp(S1/4)≤√(MP2)`. Constants agree
exactly (`C_Ch=2`); only the `log(MP2)` vs `log(2+MP2)` bookkeeping
differs (§5.3). Track 1 §3 also records the atom-mixture pattern
(`S_τ` can be *everything*; dissociated size still bounded, worst
ratio `1/(2ln2)≈0.72`) — matching §6 here.

Fix a finite abelian group `G`, `|G|=M≥1`, a probability `p` on `G`
(`p≥0`, `Σp=1`), `P2=Σp²`. Note `MP2≥1` (`1=(Σp)²≤M·P2` by Cauchy–Schwarz),
`log(MP2)≥0`. For a character `γ` put
`a_γ := Σ_x p(x)·conj(γ(x))` (so `|a_γ|=|p̂(γ)|` in `FOURIER.md` notation),
and for a finset `σ` of characters
`F_σ(x) := Σ_{γ∈σ} Re(a_γ·γ(x))`, `S1 := Σ_{γ∈σ}|a_γ|²`.

### 3.1 Bernstein exponential bound [Lean-checked, frozen ingredient; paper proof]

**Lemma B.** *If `σ` is dissociated (subset sums distinct), then for every
real `t`,*
```
(1/M) Σ_x exp(t·F_σ(x))  ≤  ∏_{γ∈σ} cosh(t·|a_γ|).
```
This is `sum_exp_bern_le` (`BernsteinChang.lean:349-368`) divided by `M`.
Paper proof (identical to the Lean proof): for each `γ`,
`|Re(phase·γ(x))|≤1`, so by convexity of `exp` on `[-s,s]`
(`exp_mul_le_cosh_add_sinh_mul :23-34`),
`exp(t|a_γ|·Re(…)) ≤ cosh(t|a_γ|)+sinh(t|a_γ|)·Re(…)`.
Taking the product over `γ∈σ` bounds `exp(tF_σ(x))` by the Bernstein
factor. Expanding the product gives a `{-1,0,1}`-signed-sum combination
of characters; dissociatedness says every nontrivial signed sum is a
nonzero character, whose uniform average over `G` is `0`
(`sum_bernFactor_mul_char_eq_zero :221-290`); only the constant term
`∏cosh` survives (`sum_bernFactor :294-344`). ∎

No hypothesis on `p` is used in Lemma B (`a` is arbitrary in the Lean
statement). We use it at `4t` below.

### 3.2 The weighted chain [Proved here]

Claim: for every real `t`,
```
exp(2t·S1)  ≤  √(MP2) · exp(4t²·S1).        (†)
```
Proof. Three steps.

(i) *Jensen under `p`.* `E_p F_σ = Σ_γ Re(a_γ·Σ_x p(x)γ(x))`.
Since `p` is real, `Σ_x p(x)γ(x) = conj(a_γ)`, so each summand is
`Re(a_γ·conj(a_γ)) = |a_γ|²`, i.e. `E_p F_σ = S1`. By convexity of `exp`
(finite Jensen, cf. the uniform case `exp_avg_le_avg_exp :371-396`),
`exp(t·S1) ≤ E_p exp(tF_σ)`.

(ii) *Cauchy–Schwarz under `p`.* `(E_p exp(tF))² ≤ E_p exp(2tF)`
(probability measure). Hence `exp(2tS1) ≤ E_p exp(2tF_σ)`.

(iii) *Cauchy–Schwarz under uniform, with the density `Mp`.*
`E_p exp(2tF) = (1/M)Σ_x (M p(x))·exp(2tF(x)) = E_unif[(Mp)·exp(2tF)]`
`≤ √(E_unif[(Mp)²]) · √(E_unif[exp(4tF)])`
`= √(MP2) · √(E_unif[exp(4tF)])`,
since `E_unif[(Mp)²] = (1/M)ΣM²p(x)² = MP2`. By Lemma B at `4t` and
`cosh(s) ≤ exp(s²/2)` (used at `BernsteinChang.lean:494`),
`E_unif[exp(4tF)] ≤ ∏cosh(4t|a_γ|) ≤ exp(Σ(4t|a_γ|)²/2) = exp(8t²S1)`.
Taking square roots gives (†). ∎

Now set `t=1/4` in (†): `exp(S1/2) ≤ √(MP2)·exp(S1/4)`, i.e.
`exp(S1/4) ≤ √(MP2)`. Taking logs, `S1/4 ≤ ½log(MP2)`, i.e.
`Σ_{γ∈σ}|p̂(γ)|² ≤ 2log(MP2)`. ∎ (Theorem G.)

**Corollary (cardinality form).** *If `σ` is dissociated and
`|p̂(γ)|≥ρ` for all `γ∈σ`, then `|σ|·ρ² ≤ 2log(MP2)`.*
Same deduction as `card_mul_sq_le_two_mul_log_of_dissociated`
(`BernsteinChang.lean:528-537`).

**Remarks.**
1. Where this differs from the frozen subset proof: there, Jensen and
Cauchy–Schwarz are uniform over `A`, then `Σ_{x∈A} ≤ Σ_{x∈G}` costs the
factor `|G|/|A|` (`BernsteinChang.lean:465-524`). Here the `p`-weighted
steps are followed by the uniform `L²`-Cauchy–Schwarz (iii), which
costs `√(MP2)` but evaluates the exponential at `4t` instead of `2t`;
optimizing `t=1/4` restores the constant `2`. The `L∞` analogue
(`E_p e^{2tF} ≤ (Mp_max)·E_unif e^{2tF}`) would give the weaker
`2log(M·p_max)` — with `p_max≤1/D*` (W3) that is `≈2log M = O(λ)`,
useless here. The `L²` step is the whole point, and tiny atoms are
irrelevant: only `Σ(p)²` enters.
2. Sharpness sanity: for `p` uniform on a subgroup `H≤Z_M`, `MP2=M/|H|`
and dissociated `σ⊆H^⊥` has `2^|σ|≤|H^⊥|=MP2`, `Σ_σ|p̂|²=|σ|≤log₂(MP2)
= (1/(2ln2))·2log(MP2)` — ratio `1/(2ln2)≈0.721` to our bound, attained
numerically (§6). The `MP2=1` case forces `p` uniform on `G`, any
dissociated `σ` excludes `0` and has `p̂=0` on it, `S1=0=2log1`. ∎ consistent.
3. The quoted Phase-4 form `d ≤ C_Ch ρ^{-2} log(2+MP2)` follows with
`C_Ch=2` and `log(MP2)≤log(2+MP2)`.

---

## 4. Why the `μ_F`-spectrum transfer route is not needed (and would need a new lemma)

The task's alternative — boxes from a dissociated set in the spectrum of
`μ_{F_t}`, `ψ` still from `p*` — would require a transfer inclusion such
as `Spec_τ(p*) ⊆ Spec_δ(μ_{F_t})` (or `p̂`/`μ̂` comparability on the
relevant spectrum). For arbitrary probabilities this is **false**:

*Counterexample (arbitrary `p`, not a minimizer; §6 numerics).*
On `Z_256`, `p = ½U_G + ½δ_0`, `μ = U_G` (uniform on `supp p = G`).
Then `|p̂(γ)|=½` for every `γ≠0` while `μ̂(γ)=0` for `γ≠0`:
`Spec_{0.1}(p)` is everything, `Spec_{0.1}(μ)={0}`. Also
`ψ̂(γ)=|p̂|³/E` is `Θ(1)` on all `γ≠0`, so `μ`-boxes (trivial) would
falsely predict small oscillation. (Here `p` is not an energy minimizer
on `G`; uniform is.)

For *minimizers* with `D≤D0`, a comparability lemma
(`|p̂*|≍|μ̂_{F_t}|` on `S_τ(p*)`, or TV-closeness `Σ|p*−μ|` small) is not
proved anywhere in the tree or in `CAPACITY.md`/`FOURIER.md`, and W3
controls `p*` only from above (`max p* ≤ 1/D`, `FOURIER.md:56-58`;
`P2*≤1/D*` from `E≥P2²`). Proving or refuting such a lemma for
minimizers is an extra problem. Theorem G makes it unnecessary: run
Phase 4's argument directly with the `p*`-spectrum and Theorem G.

---

## 5. Low-D retention re-derived, with every constant

### 5.1 Setup and the `D*` definition (resolving the ambiguity)

Layers `F_0,…,F_t ⊆ ℤ`, finite nonempty; `F_{i+1}` consists of midpoints
`(x+y)/2`, `x≠y∈F_i` (in particular hulls shrink: `F_i ⊆ [minF_0,maxF_0]`);
`G_i` = distinct-pair midpoint graph, `α(G_i)≤A` for `i<t` (`A≥1`);
`n_i=|F_i|`, `N=n_0`; ratios `n_i/4 ≤ n_{i+1} ≤ n_i/2` for `i<t`
(only `n_t ≥ N/4^t` is used below; the upper ratio is not).
`λ=log(2N)`. `R_i = diam F_i`, `g_0 = R_0/N`.

For `F=F_t`, energy `E(p)=Σ_s(p*p)(s)²`, `W(F)=1/min E`,
`D(p)=P2(p)/E(p)`. **`D*` in `FOURIER.md` is `D(p*)` at a minimizer**
(§0 ":56-59", §5 ":292-301": "Low-D below means `D*≤D₀` for the
minimizer"), **not** `min_p D(p)` over all `p` — the latter would use a
non-minimizer, for which `ψ≱1` on `F` in general (cf. `FOURIER.md:361-363`).
Minimizers need not be unique, and `P2` (hence `D`) can a priori vary
over `argmin E`. Since `argmin E` is nonempty compact and `P2` continuous,
the following is attained and depends only on `F_t`:

```
D_low(F) := min{ D(p) : p minimises E on F }.
```

**Hypothesis (low-D):** `D_low(F_t) ≤ D0` for a fixed absolute `D0≥1`.
Fix a minimizer `p*` attaining it; write `D*=D(p*)`, `P2*=P2(p*)`,
`E*=E(p*)`, `W*=1/E*`, `ψ=(p**p**\tilde{p*})/E*`.
Uses: [Conditional W] `ψ≥0` ambient, `ψ≥1` on `F_t`, `ψ=1` on `supp p*`,
`Σ_ambient ψ = W*` (`CAPACITY.md` §3, W3; sum over the ambient group,
correction C2 there). Range [proved in `FOURIER.md:286-293`]:
`1≤D≤1/P2` for every `p` (`E=Σq²≤max q=P2`; `E≥q(0)²=P2²`), and
`W(F)≥n²/R(F)`, `|F|≤W(F)≤|F+F|` (`CAPACITY.md` §2, W2). In particular
`P2* = D*/W* ≤ D0/n_t` — the only place `W≥n_t` is needed.

### 5.2 Transfer to `Z_M`, boxes, recurrence, oscillation

Choose an integer `M > R_0+2R_t`, concretely `M = R_0+2R_t+1 ≤ 3R_0+1`
(using `R_t≤R_0`). The natural map `ℤ→Z_M` is injective on
`I=[minF_0−R_t, maxF_0+R_t] ⊇ F_0 ∪ supp ψ` (length `R_0+2R_t < M`);
cyclic convolutions agree with integer ones on `I`, `E,D,P2` are
preserved, and `ψ_cyc` at embedded points equals `ψ_int`
(`FOURIER.md:195-204`, transfer lemma). Henceforth Fourier analysis is
on `Z_M` with Phase-4 normalization (`FOURIER.md:210-215`):
`ψ̂(γ)=|p̂(γ)|²p̂(γ)/E*`, `Σ_γ|p̂|²=M·P2*`.

Let `τ=1/(8D*)≤1/8`, `S_τ={γ:|p̂(γ)|≥τ}` (always `0∈S_τ`).
Let `Λ₀⊆S_τ` be **inclusion-maximal dissociated**. Then every
`γ∈S_τ` is `γ=Σ_j ε_jγ_j` with `ε_j∈{-1,0,1}` [proved in
`FOURIER.md:248-256`]: otherwise (and `γ∉Λ₀`) `Λ₀∪{γ}` is dissociated —
a signed relation with `γ`-coefficient `±1` would write `γ` as such a
sum, with coefficient `0` contradicts dissociatedness — contradicting
maximality. (Lean form: L8 with `S={0}`; roadmap §7.)
Put `d=|Λ₀|`, `L=⌈16πD0·d⌉+1` if `d≥1` (`L≥52`), else `d=0` handled by
the single box. Boxes: partition `T^d` into `L^d` half-open arcs of
length `1/L` in each coordinate for characters `γ_j∈Λ₀`; pull back to
`Z_M`, and to `ℤ` via `ξ_j(n)=γ_j n/M`. A box is **good** if it meets
`F_t`, else **bad**. Total boxes `|𝒬|=L^d` (`=1` if `d=0`).

*Recurrence* (`FOURIER.md` Thm 1 `:79-113` [Proved here there], via
η-branches `η_j(n)=γ_j n/(2M)`): `n_i(Q) ≤ 2^d·A·(1+n_{i+1}(Q))`.
Unrolling (`:132-150`): with `B₀=2^dA` and
`S_t := Σ_{k=1}^t B₀^k` (exact sum; `≤ t·B₀^t` since `B₀≥1`; the
`≤2B₀^t` form needs `B₀≥2`),
`Σ_{bad Q} n_0(Q) ≤ |𝒬|·S_t =: Λ`.

*Tail* (`FOURIER.md` Thm 3 `:217-234` [Proved here there]):
`|ψ_{S_τ^c}(x)| ≤ τD* = 1/8` pointwise, since
`|ψ_{S^c}(x)|≤(ME*)⁻¹τΣ_γ|p̂|²=τD*`.
Hence tail oscillation between two points `≤1/4`.

*Main oscillation* (`:238-256`): for `x,y` in one box and `γ∈S_τ`,
`d_T(γx/M,γy/M) ≤ Σ|ε_j|/L ≤ d/L ≤ 1/(16πD*)` (as `L≥16πD0d≥16πD*d`;
`γ=0` contributes 0). So
`|ψ_{S_τ}(x)−ψ_{S_τ}(y)| ≤ (ME*)⁻¹·2π·(1/(16πD*))·Σ_{S_τ}|p̂|³
≤ 2π·(16πD*)⁻¹·D* = 1/8`, using `Σ|p̂|³≤Σ|p̂|²=MP2*`.
Total oscillation on a box `≤1/4+1/8=3/8`. On a good box pick
`y∈F_t∩Q` with `ψ(y)≥1` (W3); for `x∈F_0∩Q`, `ψ(x)≥5/8= :c₀`.
**`c₀=5/8` is unchanged** — Chang's constant does not enter it; it is
fixed by `τ=1/(8D*)` (correction F-b, `FOURIER.md:231-234`).

*Combination* (`FOURIER.md` Thm 2 `:165-176`): by W1 (ambient sum,
nonnegativity),
```
W(F_t) ≥ Σ_{x∈F_0∩good} ψ(x) ≥ (5/8)·(N − Λ)_+,   Λ = L^d · S_t.
```

### 5.3 Dimension bound: Theorem A/G with `C_Ch=2` (both forms)

Apply Theorem A/G (Track 1 `CHANG.md` §2; re-derived §3 here;
ingredient L5 Lean-checked) to the embedded `p*` on `Z_M` and the
dissociated `Λ₀⊆S_τ` (`τ=1/(8D*)`, so `τ^{-2}=64D*²`):

*Paper-Theorem-A form (Phase-4 quoted logarithm).*
```
d·τ² ≤ 2·log(2+MP2*),   d ≤ 128·D*²·log(2+MP2*) ≤ 128·D0²·log(2+MP2*).
```
*Lean-roadmap / sum form (this note §3; Track 1's proposed Lean statement, `CHANG.md:241-243`).*
```
d·τ² ≤ 2·log(MP2*),     d ≤ 128·D*²·log(MP2*) ≤ 128·D0²·log(MP2*).
```
The second is stronger: `MP2*≥1` gives
`log(2+MP2*) ≤ log(MP2*)+log3`, so the two `d`-bounds differ by at
most the additive `128·D0²·log3` — no asymptotic difference, and the
loss analysis below is written with the weaker (larger) one so both
versions are covered. (Compare `FOURIER.md:310`:
`d≤64C_ChD0²log(2+MP2)` with `C_Ch=2` gives exactly `128`.)

Control of `MP2*` as in `FOURIER.md:317-320`, with `M≤3R_0+1`,
`P2*≤D0/n_t`, `n_t≥N/4^t`:
```
MP2* ≤ (3R_0+1)·D0·4^t/N ≤ (3g_0+1)·D0·4^t =: X_t,
Δ  := log X_t = log((3g_0+1)D0) + t·log4          ≥ log(MP2*),
Δ_A := log(2+X_t) ≤ Δ + log3                       ≥ log(2+MP2*).
```
Hence, with `L=⌈16πD0·d⌉+1` (§5.2; `L≥52` when `d≥1`):
```
d ≤ 128·D0²·Δ_A  ≤ 128·D0²·(Δ+log3),     L ≤ 16π·D0·d+2 ≤ 2048π·D0³·Δ_A+2,
logΛ = d·logL + log S_t ≤ d·logL + log t + t·(d·log2 + logA),
```
(`S_t≤tB₀^t`). Box count is `|𝒬|=L^d` and branching `2^d` inside
`S_t` (`B₀=2^dA`): both recomputed here with `d` now explicit from
`C_Ch=2`. This is the complete, explicit bound.

### 5.4 Theorem R and the dense-hull hypothesis — where it comes from

**Theorem R (low-D retention) [Conditional W + Theorem A (paper); no quoted input].**
*Assume: layers as in §5.1 up to `t≥1` with `α_i≤A` (`A≥1`) and
`n_t≥N/4^t`; `D_low(F_t)≤D0` (`D0≥1`); `M,g_0,Δ,Δ_A,d,L,Λ` as above.
Then `W(F_t) ≥ (5/8)(N−Λ)_+` with `d≤128D0²Δ_A` (Track-1 form;
`d≤128D0²Δ` in sum form).
In particular, under the explicit sufficient condition*
```
d·logL + log t + t·(d·log2+logA) ≤ log(N/2)        (⋆)
```
*one has `Λ≤N/2` and `W(F_t)≥5N/16 > N/(8A²)` (retention (R)).*

**Where does `log g_0=o(·)` come from? It is not implied by the cheap
steps.** Cheap ratios give exactly `n_t≥N/4^t` (the `t·log4` in `Δ`);
hulls shrink (`R_t≤R_0`) but `g_0=R_0/N` is a property of `F_0` alone:
e.g. an AP `F_0` with step `s=e^{λ}` (so `log g_0≈λ`) satisfies every
chain hypothesis a priori and violates any `O(logλ)` hull bound.
Hence `log g_0` control must be an explicit hypothesis. The sharp
form coming out of (⋆) at `t=t_R:=⌈4log₂(2A)⌉`, `A=Cλ³` (`C` fixed),
`D0` fixed, is:

> **(H_hull)** `Δ = o(λ/logλ)` — implied in particular by the
> `FOURIER.md` hypothesis `log g_0=O(logλ)`, but strictly weaker
> (e.g. `log g_0=√λ` suffices).

Indeed then `d=O(Δ)=o(λ/logλ)`, `logL≤logλ` eventually (replacing
`d,L` by their §5.3 upper bounds only increases the right side of
(⋆), by monotonicity in each factor), and
`logΛ ≤ dlogL+logt+t(dlog2+logA)` with `t=O(logλ)`, `logA=O(logλ)`
gives `logΛ = o(λ)+O((logλ)²)=o(λ)<log(N/2)=λ−2log2` for all large
`N`. (Correction to `FOURIER.md:329-331`: `logg_0=≫(logλ)²` alone
does not make the bound vacuous; vacuity begins around
`Δ≳λ/logλ`. The `√λ` AP case is covered asymptotically — §6 table,
with honestly huge crossover `λ` due to the explicit constant
`128D0²`; the theorem is asymptotic in `N` for fixed `D0,C` and hull
constant, with threshold defined implicitly by (⋆).)

No use of `max p*≤1/D` (W3 corollary) is made anywhere: Theorem G's
`L²` step supersedes that `L∞` route (Remark 1, §3).

---

## 6. Numerics [Numerical] — sanity checks, not evidence for the proof

Script `scripts/general_chang_stress.py` (NumPy FFT, deterministic seeds;
rerun command in `EXPERIMENT.md`). Greedy/LHS dissociated subsets of
`Z_M^dual` (subset sums mod `M` distinct), descending `|p̂|` plus random
orders. All `p` below are arbitrary probabilities, **not** minimizers
unless stated.

- **Theorem G stress:** worst ratio `Σ_σ/(2log(MP2)) = 0.7213` over
  25 cases × (descending + up to 60 random orders) — attained only by
  uniform-subgroup cases (`MP2=2`, `Σ=1`), matching the analytic
  saturation `1/(2ln2)` of Remark 2, §3. No ratio `>1`.
- **Bernstein chain at `t=1/4`** (one Dirichlet case, `M=64`, `|σ|=5`):
  `exp(2tS1)=1.191 ≤ (E_p e^{tF})²=1.207 ≤ E_p e^{2tF}=1.223
  ≤ √(MP2)·√(E_unif e^{4tF})=1.790 ≤ √(MP2)·√(∏cosh)=1.867
  ≤ √(MP2)e^{4t²S1}=1.869`; `E_pF−S1≈−2×10⁻¹⁶`. Every step verified.
- **Atom+uniform** `p=(1−a)U_G+aδ_0` (so `p̂(γ)=a` for `γ≠0`;
  `D` computed from FFT): `a=1/√M` gives `MP2≈2.0`, `D≈2.0`,
  `τ≈0.063>a`, `|S_τ|=1`, greedy-in-`S_τ` size `0` — tiny spectrum
  despite `κ=p_max/P2≈√M/2` large; `a=0.5,M=1024`: `D=3.95`,
  `τ=0.032`, `|S_τ|=1024`, greedy `d=10`, ratio `0.225`. No threshold
  violation: dimension vs `τ=1/(8D)` behaves exactly as Theorem G says.
- **Tiny atoms:** uniform on 256 interval points plus atom `ε` at an
  outside point (`M=512`): `D→1.500`, `MP2→2.000`, `2log(MP2)→1.386`
  stable, while the `c0`-bound `2log(1/(ε·257))` grows
  `2.7 → 16.5 → 30.3 → 44.2` for `ε=10⁻³,10⁻⁶,10⁻⁹,10⁻¹²`.
  Greedy-in-`S_τ` ratio stays `0.337`. This is the concrete failure
  mode of the L7 route and non-failure of Theorem G.
- **Loss arithmetic (illustrative, `C=1,D0=2` labels only):** the
  sufficient inequality (⋆) crosses over between `λ=10⁷` and `10⁹`
  (dense `logg_0=logλ`), and between `10⁹` and `10¹²`
  (`logg_0=√λ`); `logg_0=λ/2` never crosses in the table, as (H_hull)
  predicts. Constants are large; no practicality is claimed.

---

## 7. Lean roadmap for future formalization (not done tonight)

Existing frozen names that formalize each step, and the genuinely new
lemmas needed. Suggested new names are proposals, not claims.

| Step | Status / Lean names |
|---|---|
| Bernstein exponential bound (Lemma B) | **Done, frozen:** `sum_exp_bern_le` (`BernsteinChang.lean:349`), `sum_bernFactor :294`, `sum_bernFactor_mul_char_eq_zero :221`, `exp_mul_le_cosh_add_sinh_mul :23`, `cosh_le_exp_half_sq` (used `:494`). Arbitrary `a`, any finite abelian `G`. |
| Theorem A/G (general Chang) | **New in Lean; paper-proved twice** (Track 1 `CHANG.md` §2; §3 here). Adapt `BernsteinChang` proof of `sum_norm_sq_fourierCoeff_le_two_mul_log :447`: replace `bernFun_avg_subset :400` (uniform `A`) by a `p`-weighted average; replace `exp_avg_le_avg_exp :371` (uniform Jensen) by weighted Jensen via `convexOn_exp.map_sum_le` with weights `p(x)` (pattern at `:380-382`); **new** uniform `L²` transfer `E_p[e^{tF}]≤√(MP2)√(E_unif e^{2tF})` (Track 1 Step 3; inner-product CS). Target statement (`CHANG.md:241-243`): for `p:G→ℝ≥0`, `Σp=1`, `σ` dissociated, `Σ_{γ∈σ}‖fourierCoeff (Mp) γ‖² ≤ 2log(M·Σ_x p(x)²)`. Suggested names: `sum_norm_sq_fourierCoeff_le_two_mul_log_measure`, `card_mul_sq_le_two_mul_log_measure`. The generic kernel `sum_mul_entropy_charValue_le` (`ChangEntropyIncrement.lean:454`, arbitrary probability `p`) is the entropy-route analogue; Bernstein route above is cleaner since dissociated ≠ active (Track 1 §2.4). |
| `{-1,0,1}` representation of `S_τ` by maximal dissociated `Λ₀` | **Mostly done, frozen:** `IsDissociatedModulo`/`exists_maximal_isDissociatedModulo`/`exists_rep_modulo_of_maximal` (`RelativeMeasure.lean:602,608,635`) with `S={0}`; small glue lemma `IsDissociatedModulo {0} Δ ↔ DissociatedSet Δ` to formalize. Alternative: upgrade `exists_maximal_dissociated_span` (`ChangDissociated.lean:121`) by the paper argument (`FOURIER.md:248-256`). |
| Uniform Chang / Sanders (alternative route) | Done, frozen but **not needed**: L6, L9–L11 above. |
| Bohr recurrence (Thm 1), backward iteration, tail (Thm 3), main oscillation, transfer `ℤ→Z_M` | **Paper only** (`FOURIER.md` §§1–4, proved there). No Lean names found. To formalize from scratch (η-branch lemma + domination; Parseval tail; arc-distance bound). |
| W1–W3, `ψ` certificate, `D_low`, range `1≤D≤1/P2`, `W≥n²/R` | **Paper only** (`CAPACITY.md` §§1–3). No Lean names found. |

Formalizing Theorem G alone (row 2) would discharge the Chang input in
Lean; the remaining rows are the rest of the low-D theorem.

---

## 8. Summary

| Item | Verdict |
|---|---|
| General-measure Chang `Σ_σ|p̂|²≤2log(MP2)` (hence `d≤128D²log(2+MP2)` at `τ=1/(8D)`), dissociated `σ`, arbitrary probability `p` | **[Proved on paper]** Track 1 Theorem A (`CHANG.md` §2) + §3 here (same bound, `t↦2t`), `C_Ch=2`; Bernstein ingredient [Lean-checked, frozen] L5; no general-`p` Lean theorem yet (§7) |
| Frozen weighted/Sanders theorems (L7, L11) yield `p*`-spectrum dimension directly | **No** — wrong spectrum (`μ_X`), `c0`/Bohr-`Γ` hypotheses; transfer false for arbitrary `p` (§4), unproved for minimizers, unnecessary |
| `μ_F` boxes + `p*`-ψ route | Superseded by direct `p*` run (§§3–5); would need a new minimizer transfer lemma |
| Low-D retention `W(F_t)≥5N/16` at `t_R` | **[Conditional W + Theorem A (paper)] proved** (Theorem R, §5.4) under: `D_low(F_t)≤D0`, explicit (⋆) with `d≤128D0²Δ_A`, implied by (H_hull) `Δ=o(λ/logλ)` for fixed `D0,C`, large `N`; `c0=5/8` unchanged |
| `D*` definition | `D(p*)` at a minimizer; well-defined checkable-from-`F_t` form is `D_low(F_t)=min_{argmin}D` (§5.1) — **not** `min_p D(p)` |
| Dense hull `logg_0=O(logλ)` | Explicit extra hypothesis on `F_0` (not derivable from cheap steps); weakened to (H_hull); `FOURIER.md` AP-vacuity remark corrected (§5.4) |
| Intermediate `D*`, sparse hull beyond (⋆), realizability, Lemma M successor, unrestricted `g` | **Open, untouched** |

**Final verdict: closed unconditionally modulo W1–W3 (paper) +
Theorem A (paper)** — no longer conditional on any unverified quote —
(in the low-D* + quantified-hull regime of Theorem R). Remaining
conditionality, precisely: W1–W3 (`CAPACITY.md`, paper) and Theorem A
(`CHANG.md` §2 / §3 here, paper; Bernstein ingredient Lean-checked
frozen, general-`p` statement not yet in Lean). The exact successor
targets are now (i) Lean formalization of Theorem A (§7, row 2), and
(ii) the intermediate-`D*` regime (`STATUS.md` §8.2), which this note
does not address.
