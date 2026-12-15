# R7-E — Retention Stage-3: G1a (`hrep`), G1b (`hbase`/arc boxes), G3 (transfer), G5 (hull `(★)`)

Date: 2026-12-15. Track folder:
`experiments/next-2026-12-15/round7-retention3/`.
Deliverable: `RetentionStage3.lean` (1501 lines, namespace
`Erdos787Analytic.RetentionStage3`), single-file compiled against
canonical oleans (`Sub573Retention` + `Sub574RetentionStage2`, transitively
`Sub572W2W3`/`Sub571W1`). **No canonical file was edited** (`git status
--porcelain` shows only untracked `round7-*` experiment folders).
No `sorry`/`admit`/`native_decide` (rg scan: only hit is the header
sentence stating this). 30 `#print axioms` probes at the end of the file;
every probed theorem depends only on `[propext, Classical.choice,
Quot.sound]` (two on `[propext, Quot.sound]`).

Inputs read first: canonical `AGENTS.md`;
`round6-retention2/FORMALIZE-STAGE2.md` (G1 tail proved, `err = 3/8`
assembly conditional on `hrep` and `hbase`/`hsmall`);
`track4-lowD-close/LOWD-CLOSE.md` §§5.2–5.4 (transfer `M > R₀ + 2R_t`,
`(★)`, `(H_hull)` `Δ = o(λ/log λ)`);
canonical `Sub573Retention.lean` (`spectrumCoeff` conventions via
`exists_dissociated_span_and_chang_bound`, `capacityW_ge_of_oscillation_err`,
`five_mul_card_div_sixteen_le_capacityW_of_log_star`);
`Sub574RetentionStage2.lean` (`psiCoeff`, `norm_mainFun_sub_le_one_eighth_of_rep`,
`exists_Lambda0_rep_of_spectrum`, `abs_sub_le_three_eighths_of_Lambda0_phase`);
`Sub572W2W3.lean` (`psiAt`, `tripleAt`, `energy`, `tripleFinset`,
`w3_certificate`); `FiniteFourier.lean` (`fourierCoeff`, `fourier_inversion`,
`fourier_parseval`); `Sub571W1.lean` (`alphaMid`, `doubleFinset`, `convAt`).

## 1. G1a — `hrep` identification: **proved, exactly (no conversion factor)**

Normalization alignment (read off all three files):

| Object | Convention |
|---|---|
| `FiniteFourier.fourierCoeff f γ` | `(card H)⁻¹ · ∑_x f x · conj (γ x)` |
| Sub574 `spectrumCoeff p γ` | `fourierCoeff (M • p) γ = ∑_x p x·conj (γ x) =: a_γ` |
| Sub574 `psiCoeff p E γ` | `‖a_γ‖²·a_γ / ((M·E : ℂ))` |
| Sub572 `psiAt p t` | `tripleAt p t / energy X p`, `p : ↥X → ℝ`, `tripleAt` = subtype triple sum |

For `p : ↥X → ℝ`, `X ⊆ H` finite, let `extProb p : H → ℝ` be extension by
zero (line 854). Then, **exactly** (no scalar factor):

| Lean declaration | Line | Content |
|---|---|---|
| `sum_extProb_mul_complex`, `sum_extProb_mul` | 875, 893 | subtype sums = `H`-sums against `extProb` (`Finset.sum_subset` + `sum_attach`) |
| `sum_extProb_sq` | 914 | `∑_x (extProb p x)² = ∑_{↥X} p²` (so Sub574's `D` agrees in both conventions) |
| `spectrumCoeff_extProb` | 937 | `a_γ = ∑_{↥X} p·conj γ` (Sub570 `fourierCoeff_measureDensity_apply_general`) |
| `conj_spectrumCoeff_extProb` | 947 | `conj a_γ = ∑_{↥X} p·γ` |
| `sum_tripleAt_mul_conj` | 962 | **convolution-Fourier**: `∑_t tripleAt(p,t)·conj(γt) = a_γ·a_γ·conj(a_γ)` — swap the four finite sums (`Finset.sum_comm` ×3), collapse the `t`-sum to `t₀ = x+y−z` (`Finset.sum_eq_single`), `conj (γ(x+y−z)) = conj(γx)·conj(γy)·γz` (`AddChar.map_sub_eq_div`, `inv_apply_eq_conj`) |
| `fourierCoeff_psiAt_eq_psiCoeff` | 1085 | `fourierCoeff (psiAt p ·) γ = psiCoeff (extProb p) (energy X p) γ` for `0 < energy X p`: outer `(M)⁻¹` (FiniteFourier) × `/E` (Sub572) = `/((M·E:ℂ))` (Sub574); `‖a‖²·a = a·a·conj a` (`Complex.mul_conj`) |
| `psiAt_eq_sum_psiCoeff` | 1117 | **Sub574 `hrep`, discharged**: `((psiAt p x : ℝ):ℂ) = ∑_γ psiCoeff (extProb p) (energy X p) γ · γ x`, by `fourier_inversion` |

The only hypothesis is `hE : 0 < energy X p`, supplied in applications by
`energy_pos_of_minimizer` (Sub572) at a minimizer. Conventions do **not**
mismatch; no conversion-factor lemma was needed.

## 2. G1b — arc boxes, `δ₀ = 2π/L`, pairwise `3/8` assembly: **proved modulo `hcover`, `hrec`, `hloss`**

Two structural points from the paper that Sub574 had not yet formalized:

1. **Box-local vs global phase.** Sub574's
   `abs_sub_le_three_eighths_of_Lambda0_phase` assumes
   `hbase : ∀ x y, ∀ γ ∈ Λ₀, ‖γ x − γ y‖ ≤ δ₀` globally. Arc boxes only
   give the bound for pairs in a common box, and all that Sub573's
   `hoscerr` needs is common-box pairs. §G1b therefore proves the
   pairwise form `abs_sub_le_three_eighths_of_pair` (line 1281): tail
   `≤ 1/8` at each point (`norm_tailFun_le`, i.e. `τ·D = 1/8`) + main
   `‖mainFun x − mainFun y‖ ≤ 1/8` at the single pair.
2. **Concrete boxes.** `inArcC a ℓ z` (line 1225): `z = e^{2πir}`,
   `r ∈ [a, a+ℓ)`; `arcBox Λ₀ L q x` (line 1248) for
   `q : ↥Λ₀ → Fin L`; Boolean form `arcBoxQ` (line 1254,
   `decide` under `open Classical`) matching Sub573's `Q : ι → H → Bool`.

| Lean declaration | Line | Status |
|---|---|---|
| `norm_exp_sub_one_le` | 1168 | **proved**: `‖e^{iθ}−1‖ ≤ |θ|` via `‖e^{iθ}−1‖² = 4sin²(θ/2) ≤ θ²` (`Complex.exp_ofReal_mul_I`, `Real.cos_two_mul_eq_one_sub`, `Real.abs_sin_le_abs`) |
| `norm_exp_sub_exp_le` | 1202 | **proved**: `‖e^{2πir}−e^{2πis}‖ ≤ 2π|r−s|` (factor `e^{2πis}`) |
| `norm_sub_le_of_inArcC` | 1229 | **proved**: one arc ⟹ `‖u−v‖ ≤ 2πℓ` |
| `norm_sub_le_of_arcBox` | 1268 | **proved**: common `L`-arc box ⟹ `δ₀ := 2π/L` per `γ ∈ Λ₀` |
| `abs_sub_le_three_eighths_of_pair` | 1281 | **proved**: pairwise `3/8` assembly (tail `1/4` + main `1/8`) |
| `psiAt_sub_le_three_eighths_of_arcBox` | 1336 | **proved** given `hrepΛ` (Sub574 `exists_Lambda0_rep_of_spectrum` repackaged), `hDd : Dd = (∑extProb²)/E`, `hLpos`, `hLge : 16π·Dd·|Λ₀| ≤ L`: `hsmall` is pure algebra `(|Λ₀|·2π/L)·Dd ≤ 1/8 ⟺ hLge` (case `|Λ₀| = 0` separate); main term by Sub574 `norm_mainFun_sub_le_one_eighth_of_rep`; `hrep` by §G1a |
| `exists_Lambda0_arcBox_hoscerr` | 1388 | **proved**: `Λ₀` from Sub573/Sub574 at `τ = 1/(8D)`, `L` by `exists_nat_ge (16π·D·|Λ₀|)` (+1 for positivity) |
| `arcBox_card_univ` | 1424 | **proved**: `(univ : Finset (↥Λ₀ → Fin L)).card = L^|Λ₀|` |
| `five_mul_card_div_sixteen_le_capacityW_of_arcBoxes` | 1434 | **proved capstone**: Sub573 `5N/16` theorem with `hosc` now derived (`psiAt y ≥ 1` on `F_t` + `3/8` pair bound ⟹ `ψ x ≥ 5/8`) |

**Why `δ₀` is not derivable from dissociatedness alone** (as flagged in
the task): `Λ₀` being dissociated controls the *representation* of
`S_τ`-characters, not the geometry of the points `x, y`. The phase bound
`‖γx − γy‖ ≤ δ₀` is a statement about where `x, y` sit relative to the
level sets of `γ`; it becomes true only after *choosing* boxes thin in
every `Λ₀`-coordinate direction (arc length `1/L` per coordinate, chord
`≤ 2π/L`), and `L` must additionally dominate `16π·D·|Λ₀|` for
`hsmall`. Both choices are now formalized above.

**Exact remaining hypotheses** (named, not hidden) of the capstone:

- `hcover : ∀ x ∈ F 0, ∃ q ∈ univ, arcBoxQ Λ₀ L q x = true` — every
  `F₀`-point lies in some arc box. *Not formalized here.* It is
  elementary (unit values `γ x` have real lifts `θ ∈ [0,1)` with
  `e^{2πiθ} = γ x`; `q_γ = ⌊θ·L⌋`), but it is a real-lift/floor argument
  that was left as the Stage-1 `hcover` interface, unchanged in status.
- `hrec` (Sub573 shape at `d = |Λ₀|`) — discharged in Sub574
  (`boxCard_recurrence_of_sqrt_branches`) from odd `M` + the
  `AddCircle`-arc box description `hQ` + `alphaMid ≤ A`. Bridging
  Sub574's `inArc` (`AddCircle 1` values) to §G1b's `inArcC`
  (`e^{2πi·}` lifts in `ℂ`) is the remaining identification; `hrec` is
  therefore kept as an explicit hypothesis in the Sub573 shape.
- `hloss : |𝒬|·S_t ≤ |F₀|/2` — the numeric `(★)`; supplied eventually
  by §G5 (log form) through Sub573
  `five_mul_card_div_sixteen_le_capacityW_of_log_star`.

## 3. G3 — transfer `ℤ → ZMod M`: **proved** (sharp sum-range hypothesis)

| Lean declaration | Line | Content |
|---|---|---|
| `intCast_injOn_Icc` | 71 | cast injective on `Set.Icc lo hi` if `hi − lo < M`: `(M:ℤ) ∣ b−a` (`ZMod.intCast_eq_intCast_iff_dvd_sub`) + `\|b−a\| ≤ hi−lo < M` ⟹ `a = b` (`Int.natAbs_dvd_natAbs`, `Nat.le_of_dvd`) |
| `intCast_add_eq_add_of_mem_Icc` | 96 | cast injective on **sums** if `2(hi−lo) < M` |
| `cast_add_eq_two_mul_cast` | 110 | `x+y=2z ⟹ cast x+cast y=2·cast z`, every `M` |
| `add_eq_two_mul_of_cast_add_eq` | 119 | converse under `2(hi−lo) < M` |
| `eq_of_two_mul_eq_of_two_mul_eq_one`, `zmodMid_cast_of_add_eq`, `exists_zmodMid_cast_eq` | 132, 145, 155 | midpoint uniqueness from `2c=1`; odd-`M` existence form (`zmodMid_cast` sends cast midpoint to cast of integer midpoint) |
| `subtypeImageEquiv`, `pushProb`, `sum_pushProb` | 164, 187, 199 | `↥F ≃ ↥(F.image f)` from injectivity on `F`; pushforward probability; `∑ pushProb = ∑ p` |
| `energy_pushProb_cast` | 216 | **`energy` preserved**: `energy (F.image cast) (pushProb p) = energy F p` under cast-injectivity on `F` (`hinj`) + on sums (`hsum`), via `energy_eq_quad_sum` quadruple expansion and reindexing along `subtypeImageEquiv` (4× `Equiv.sum_comp`) |
| `tripleAt_pushProb_cast`, `psiAt_pushProb_cast` | 317, 396 | `tripleAt`/`psiAt` at cast points preserved (triple condition `htri` from sum-range injectivity) |
| `alphaTarget_le_of_forall`, `alphaMid_cast_eq` | 410, 429 | **`alphaMid` preserved**: `alphaMid (X.image cast) (Y.image cast) = alphaMid X Y` for `X, Y ⊆ Icc lo hi`, `2(hi−lo) < M`; adjacency `a+b=2y ↔ cast eq` both ways (`hadj`/`hmem_iff`); independent sets pull back along `X.filter (cast · ∈ S')` and push forward along `image cast`, cardinality by injectivity |

**Sharpness note.** Injectivity of the cast on `F` alone does **not**
imply preservation of the convolution conditions: `cast a + cast b =
cast c + cast d` with `a+b ≠ c+d` is possible when the sum-range has
length `≥ M`. The sharp hypothesis is injectivity on sums, here
`2·(hi − lo) < M` for interval layers. For the energy layer `F_t`
(`hi − lo = R_t`) LOWD-CLOSE's `M > R₀ + 2R_t` gives `2R_t < M`
(since `R₀ ≥ 0`), so §G3 applies as needed. For `alphaMid (F₀, F₁)`
transfer one needs `2R₀ < M`; `M > R₀ + 2R_t` alone does not give it —
harmless to strengthen the choice to any odd `M > 2R₀ + 2R_t` at
instantiation time (oddness is all `zmodMid` needs; primality is never
used). This is an instantiation remark, not a gap in the lemmas.

## 4. G5 — hull `(★)` from `Δ = o(λ/log λ)`: **proved** (analytic chain)

Constants follow LOWD-CLOSE §5.3 exactly: `X_t = (3g₀+1)·D₀·4^t`,
`Δ = log X_t`, `Δ_A = log (2 + X_t)`, `d ≤ 128·D₀²·Δ_A`,
`L ≤ 2048π·D₀³·Δ_A + 2`, `log Λ ≤ d·log L + log t + t·(d·log 2 + log A)`.

| Lean declaration | Line | Content |
|---|---|---|
| `deltaA_le_delta_add_log_three` | 549 | `Δ_A ≤ Δ + log 3` (using `X_t ≥ 1`, so `2 + X_t ≤ 3X_t`) |
| `log_two_add_le_of_le` | 565 | `MP2 ≤ X_t ⟹ log(2+MP2) ≤ Δ_A` monotonicity step |
| `hull_logLambda_le_half` | 577 | **pointwise**: `D0, K ≥ 1`, `λ ≥ (128K²+32)²`, `Δ_A ≤ (16384·D0³·(K+1))⁻¹·(λ/log λ)`, `d ≤ 128D0²Δ_A`, `L ≤ 2048π·D0³Δ_A+2`, `t ≤ K·log λ`, `aℓ ≤ K·log λ` ⟹ `d·log L + log t + t·(d·log 2 + aℓ) ≤ λ/2`. Proof: `log λ ≤ (log λ)²`-free quarter-root bound `log λ ≤ 4·λ^{1/4}`, `K²(log λ)² ≤ λ/8`, `d·log λ ≤ λ/128`, `K·d·log λ ≤ λ/128`, `L ≤ λ` (via `π ≤ 4`, `18432`-constant bookkeeping giving `λ/(2(K+1)log λ) ≤ λ/4`) |
| `exists_eventually_hstar` | 756 | **eventual form**: with `λ(N) = log(2N)`, the §5.3 bounds for all `N`, `t, aℓ = O(log λ)`, and the explicit little-o `hΔlit : ∀ ε>0, ∃N₀, ∀N≥N₀, Δ_A(N) ≤ ε·λ/log λ`, concludes `∃N₀, ∀N≥N₀, d·log L + log t + t·(d·log 2 + aℓ) ≤ log(N/2)` — exactly Sub573's `hstar` input to `five_mul_card_div_sixteen_le_capacityW_of_log_star` (which converts it to `Λ ≤ N/2` canonically). `N₀` from `Nat.ceil (exp ((128K²+32)²))` + the little-o threshold at `ε₀ = (16384·D0³·(K+1))⁻¹`; `log(N/2) = λ − 2log 2 ≥ λ/2` for `λ ≥ 1024` |

**Remaining inputs to `(★)` at instantiation** (explicit hypotheses of
`exists_eventually_hstar`, all paper-side choices of LOWD-CLOSE §5.3–5.4,
none hidden): (i) `MP2* ≤ X_t = (3g₀+1)D₀·4^t` (the §5.3 estimate from
`M ≤ 3R₀+1`, `P2* ≤ D0/n_t`, `n_t ≥ N/4^t` — combinatorics, not
formalized here; combined with Sub573 `card_le_128_mul_of_chang` it gives
`hdle`); (ii) `t ≤ K·log λ` and `log A ≤ K·log λ` (from
`t = t_R = ⌈4log₂(2A)⌉`, `A = Cλ³`); (iii) `hΔlit`, i.e. `(H_hull)`
`Δ = o(λ/log λ)` — by LOWD-CLOSE §5.4 this is *equivalent in strength to*
what `(★)` needs and is **not** derivable from the cheap layer ratios
(`log g₀` is a property of `F₀` alone; AP counterexample there).

## 5. Hypothesis classification

**Proved in this file:** G1a in full (`hrep` discharged, exact
normalization match); G1b arc-box phase bound, `L`-arithmetic,
pairwise `3/8` assembly, existential `Λ₀`/`L` packaging, and the
capstone `5N/16` theorem modulo the Stage-1 interfaces; G3 in full
(cast injectivity on intervals/sums, midpoint preservation both ways +
odd form, `energy`/`tripleAt`/`psiAt` preservation, `alphaMid`
preservation); G5 analytic chain (pointwise + eventual `(★)` under
explicit little-o).

**Imported from canonical oleans:** Sub573 (`boxCard`, `lossSum`,
`five_mul_card_div_sixteen_le_capacityW_of_osc/_of_log_star`,
`capacityW_ge_of_oscillation_err`, `zmodMid` API,
`exists_dissociated_span_and_chang_bound`, `card_le_128_mul_of_chang`);
Sub574 (`spectrumCoeff`, `psiCoeff`, `mainFun`, `tailFun`,
`norm_tailFun_le`, `norm_mainFun_sub_le_one_eighth_of_rep`,
`exists_Lambda0_rep_of_spectrum`); Sub572 (`energy`, `tripleAt`,
`psiAt`, `capacityW`, `energy_eq_quad_sum`, `energy_pos_of_minimizer`,
`one_le_psiAt_of_minimizer`); Sub571 (`convAt`, `alphaMid`,
`targetIndepFamily`, `doubleFinset`, `card_le_alphaMid`,
`exists_ne_zero_of_sum_eq_one`); Sub570
(`fourierCoeff_measureDensity_apply_general`); `FiniteFourier`
(`fourierCoeff`, `fourier_inversion`); Mathlib (`Complex.exp_ofReal_mul_I`,
`Real.cos_two_mul_eq_one_sub`, `Real.abs_sin_le_abs`, `Real.pi_le_four`,
`ZMod.intCast_eq_intCast_iff_dvd_sub`, …).

**Assumed interface (explicit):** `hcover` (arc-index existence from
real lifts), `hrec` in Sub573 shape for `arcBoxQ` boxes (Sub574's
`inArc`↔`inArcC` bridge pending), `hloss`/`(★)` inputs (`MP2 ≤ X_t`,
`t, log A = O(log λ)`, `Δ = o(λ/log λ)`). Everything else the Stage-2
assembly needed (`hrep`, `hbase`, `hsmall`, tail, `Λ₀` representation,
`L` choice) is discharged above.

## 6. Compile and axiom evidence

cwd `proofs/analytic`, fresh `lake env lean` per run, reusing
canonical/Mathlib oleans, **no `lake build`**, no canonical file modified:

```
lake env lean …\round7-retention3\RetentionStage3.lean → exit 0, no errors, no warnings (final timed run: 29.9 s wall, Lean 4.36.0)
```

The file ends with 30 `#print axioms` probes (output in
`compile-axioms.log`); every probed theorem — including
`fourierCoeff_psiAt_eq_psiCoeff`, `psiAt_sub_le_three_eighths_of_arcBox`,
`energy_pushProb_cast`, `alphaMid_cast_eq`, `hull_logLambda_le_half`,
`exists_eventually_hstar` — depends only on
`[propext, Classical.choice, Quot.sound]` (two on `[propext, Quot.sound]`).

SHA-256: see `SHA256SUMS.txt`.

## 7. Integration proposal (text only, NOT applied)

Canonical module `Sub575RetentionStage3` (name verified unused by grep in
the canonical tree at writing time). Copy `RetentionStage3.lean` →
`proofs/analytic/Erdos787Analytic/Sub575RetentionStage3.lean` unchanged
(namespace `Erdos787Analytic.RetentionStage3` kept). Imports
`Sub573Retention`, `Sub574RetentionStage2` — all canonical, no cycle.
Registration would need an import line in `Erdos787Analytic.lean`, a
`verify_all.py` entry, and axiom probes for
`fourierCoeff_psiAt_eq_psiCoeff`, `psiAt_sub_le_three_eighths_of_arcBox`,
`energy_pushProb_cast`, `alphaMid_cast_eq`, `exists_eventually_hstar`.
Do not register on the strength of this scratch run alone; re-run
single-file + probes in-tree. Note the scratch-vs-canonical duplication
trap from Stage 2 applies verbatim: the canonical `Sub574RetentionStage2`
is the integrated copy of Round-6's scratch file, and this Stage-3 file
imports the canonical name.
