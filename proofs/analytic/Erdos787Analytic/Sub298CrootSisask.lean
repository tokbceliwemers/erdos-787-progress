import Erdos787Analytic.Sub292Km85Dyadic
import Erdos787Analytic.SamplerAssembly

/-!
# Sub264: discharging `hcs263` (Croot--Sisask) for Sub292's KM Lemma 8.5

DRAFT ONLY (this round: no compilation; main agent compiles later).
Scratch only: `C:\Temp\opencode\sub264_crootSisask.lean`. No edits to
`proofs/`. Unproved inputs are isolated as the explicit proposition
`Ss51Output264` (Schoen--Sisask Thm 5.1 at tree normalization) and are
**not** proved in this file; every other lemma below is drafted from
the cited in-tree lemmas (see `sub264_crootSisask.md` for the per-lemma
audit: exists-in-tree / drafted / missing).

What is drafted here:
* tuple averaging: `L∞` invariance on `k`-tuples from `X` implies the
  `hcs263` smoothing bound for `μ_X^{(k)}`
  (`norm_convExp_iter_sub_le_of_tuple264`, `hcs_of_tuple_inv264`), via
  in-tree `convExp_iter_eq_tuple_avg`;
* translation invariance of `Spec(μ_X)`: `‖μ̂_{T-z}‖ = ‖μ̂_T‖`
  (`norm_fourierCoeff_densityOfSubset_image_sub264`), needed because
  Schoen--Sisask's `X = T - z` need not lie in the ambient Bohr set
  (see md §2.4: Sub292's literal `X_T ⊆ B` hypothesis);
* the spectrum/`‖f̂‖₂` card bound for the triple convolution
  (`spec_card_mul_sq_le264`) — the spectrum route, whose budget is
  computed (and shown to blow up) in the md §4;
* density ⟹ `hD263` log algebra (`log_two_mul_div_le_of_exp_density264`);
* assembly from `Ss51Output264` to the KM-shaped conclusion with the
  corrected `T`/`X = T - z` bookkeeping
  (`exists_km85_of_ss51_output264`), plus a literal corollary feeding
  Sub292's `exists_km85_budget_fixed263` under the extra hypothesis
  `T - z ⊆ B` (`exists_km85_budget_fixed263_of_tuple264`);
* budget algebra (`D263_le_two_mul_km_budget264`,
  `D263_le_ds_form264`) on top of Sub292's `km_budget263`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub292Km85Dyadic

namespace Erdos787Analytic.Sub298CrootSisask

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Tuple averaging: invariance on tuples ⟹ `hcs263` -/

/-- **Tuple averaging (drafted).** If `‖F(x - ∑ⱼ tt j) - F x‖ ≤ δ` for
every tuple `tt` with all coordinates in `X`, then smoothing by
`μ_X^{(k)}` moves `F` by at most `δ` pointwise. Via in-tree
`convExp_iter_eq_tuple_avg` (SamplerAssembly) and
`sum_productWeight_probDensity`. -/
theorem norm_convExp_iter_sub_le_of_tuple264 {X : Finset G} (hX : X.Nonempty)
    {F : G → ℂ} {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hinv : ∀ tt : Fin k → G, (∀ j, tt j ∈ X) →
      ∀ x : G, ‖F (x - ∑ j, tt j) - F x‖ ≤ δ) (x : G) :
    ‖convExp (iterConv (densityOfSubset X) k) F x - F x‖ ≤ δ := by
  classical
  rw [convExp_iter_eq_tuple_avg hX k x]
  set w : (Fin k → G) → ℝ := productWeight (fun _ : Fin k => probDensity X) with hwdef
  have hsum1 : (∑ tt : Fin k → G, w tt) = 1 :=
    sum_productWeight_probDensity hX k
  have hsumC : (∑ tt : Fin k → G, ((w tt : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hsum1]
    simp
  have hpw0 : ∀ tt : Fin k → G, ¬ (∀ j, tt j ∈ X) → w tt = 0 := by
    intro tt htt
    push_neg at htt
    obtain ⟨j, hj⟩ := htt
    show productWeight (fun _ : Fin k => probDensity X) tt = 0
    exact Finset.prod_eq_zero (Finset.mem_univ j) (probDensity_of_notMem hj)
  have hdiff : (∑ tt : Fin k → G, ((w tt : ℝ) : ℂ) * F (x - ∑ j, tt j)) - F x =
      ∑ tt : Fin k → G, ((w tt : ℝ) : ℂ) * (F (x - ∑ j, tt j) - F x) := by
    rw [Finset.sum_congr rfl (fun tt _ =>
      mul_sub (((w tt : ℝ) : ℂ)) (F (x - ∑ j, tt j)) (F x)),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsumC, one_mul]
  rw [hdiff]
  calc ‖∑ tt : Fin k → G, ((w tt : ℝ) : ℂ) * (F (x - ∑ j, tt j) - F x)‖
      ≤ ∑ tt : Fin k → G, ‖((w tt : ℝ) : ℂ) * (F (x - ∑ j, tt j) - F x)‖ :=
        norm_sum_le _ _
    _ = ∑ tt : Fin k → G, w tt * ‖F (x - ∑ j, tt j) - F x‖ := by
        refine Finset.sum_congr rfl fun tt _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (productWeight_probDensity_nonneg k tt)]
    _ ≤ ∑ tt : Fin k → G, w tt * δ := by
        refine Finset.sum_le_sum fun tt _ => ?_
        by_cases hall : ∀ j, tt j ∈ X
        · exact mul_le_mul_of_nonneg_left (hinv tt hall x)
            (productWeight_probDensity_nonneg k tt)
        · rw [hpw0 tt hall]
          simp
    _ = δ := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- **Tuple averaging after translation (drafted).** Schoen--Sisask
Thm 5.1 gives invariance under shifts `∑ⱼ (b j - a j)` with
`a, b` tuples from `T`. Fixing `b ≡ z ∈ T`, this is invariance under
k-tuples from `X = T - z` (with a sign), hence smoothing by
`μ_X^{(k)}` moves `F` by at most `δ`: exactly `hcs263` for `X`. -/
theorem hcs_of_tuple_inv264 {T : Finset G} {z : G} (hTne : T.Nonempty)
    (hzT : z ∈ T) {F : G → ℂ} {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hinv : ∀ a b : Fin k → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
      ∀ x : G, ‖F (x + ∑ j, (b j - a j)) - F x‖ ≤ δ) (x : G) :
    ‖convExp (iterConv (densityOfSubset (T.image (· - z))) k) F x - F x‖ ≤ δ := by
  classical
  refine norm_convExp_iter_sub_le_of_tuple264 (hTne.image _) hδ (δ := δ) ?_ x
  · intro tt htt y
    have hex : ∀ j, ∃ a ∈ T, a - z = tt j := by
      intro j
      obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp (htt j)
      exact ⟨a, ha, haeq⟩
    choose a haT haeq using hex
    have hsumtt : (∑ j, tt j) = ∑ j, (a j - z) :=
      Finset.sum_congr rfl fun j _ => (haeq j).symm
    have hsumneg : (∑ j, (z - a j)) = -∑ j, (a j - z) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => (neg_sub (a j) z).symm
    have hshift : y - ∑ j, tt j = y + ∑ j, (z - a j) := by
      rw [hsumtt]
      have hstep : y - ∑ j, (a j - z) = y + (-∑ j, (a j - z)) := sub_eq_add_neg _ _
      rw [hstep, ← hsumneg]
    rw [hshift]
    exact hinv a (fun _ => z) haT (fun _ => hzT) y

/-! ## §2. Spectrum invariance under translation -/

/-- **Translation invariance of the large spectrum (drafted).**
`densityOfSubset (T - z)` is the translate `x ↦ μ_T(x + z)`, whose
Fourier coefficients differ from `μ̂_T` by a character value of norm
`1` (in-tree `fourierCoeff_translate`). Hence the `δ`-large-spectrum
filters of `T` and `T - z` are equal. -/
theorem norm_fourierCoeff_densityOfSubset_image_sub264 {T : Finset G} {z : G}
    (ψ : AddChar G ℂ) :
    ‖fourierCoeff (densityOfSubset (T.image (· - z))) ψ‖ =
      ‖fourierCoeff (densityOfSubset T) ψ‖ := by
  classical
  have hmem : ∀ x : G, (x ∈ T.image (· - z)) ↔ x + z ∈ T := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hx
      have : x + z = t := by
        rw [← htx]
        abel
      rwa [this]
    · intro hx
      exact Finset.mem_image.mpr ⟨x + z, hx, by show x + z - z = x; abel⟩
  have hcard : (T.image (· - z)).card = T.card :=
    Finset.card_image_of_injective _
      (fun a b hab => by
        have h2 := congrArg (· + z) hab
        simpa using h2)
  have hfun : densityOfSubset (T.image (· - z)) =
      fun x => densityOfSubset T (x + z) := by
    funext x
    unfold densityOfSubset
    by_cases hx : x ∈ T.image (· - z)
    · rw [if_pos hx, if_pos ((hmem x).mp hx), hcard]
    · rw [if_neg hx, if_neg (fun h => hx ((hmem x).mpr h))]
  rw [hfun]
  have hfun2 : (fun x => densityOfSubset T (x + z)) =
      (fun x => densityOfSubset T (x - (-z))) :=
    funext fun x => by rw [sub_neg_eq_add]
  rw [hfun2, fourierCoeff_translate, norm_mul, Complex.norm_conj,
    AddChar.norm_apply, one_mul]

theorem filter_spec_image_sub264 {T : Finset G} {z : G} {δ : ℝ} :
    Finset.univ.filter
        (fun ψ : AddChar G ℂ =>
          δ ≤ ‖fourierCoeff (densityOfSubset (T.image (· - z))) ψ‖) =
      Finset.univ.filter
        (fun ψ : AddChar G ℂ =>
          δ ≤ ‖fourierCoeff (densityOfSubset T) ψ‖) := by
  ext ψ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [norm_fourierCoeff_densityOfSubset_image_sub264 ψ]

/-! ## §3. Spectrum card bound for the triple convolution -/

/-- **Spectrum card bound (drafted).** For
`F₀ = 1_A * 1_M * 1_L` (tree `convExp`, Sub292 `indFun263`),
`|Spec_{ηs}(F₀)| · ηs² ≤ Σ_ψ‖F̂₀ψ‖² ≤ a²m²l` where
`a = |A|/|G|`, `m = |M|/|G|`, `l = |L|/|G|`, via in-tree
`card_largeSpectrum_le`, `fourier_parseval`, Sub292's trivial
indicator bound and Parseval for `L`. -/
theorem spec_card_mul_sq_le264 {A M L : Finset G} {ηs : ℝ} (hηs : 0 < ηs) :
    ((Finset.univ.filter (fun ψ : AddChar G ℂ => ηs ≤
        ‖fourierCoeff
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) ψ‖)).card : ℝ) *
        ηs ^ 2 ≤
      (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
        ((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  have hcard := card_largeSpectrum_le
    (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) hηs
  rw [← fourier_parseval] at hcard
  have hterm : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) ψ‖ ^ 2 =
        ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
          ‖fourierCoeff (indFun263 M) ψ‖ ^ 2 *
          ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 := by
    intro ψ
    rw [fourierCoeff_convExp, fourierCoeff_convExp, norm_mul, norm_mul,
      mul_pow, mul_pow]
  have hsumle : (∑ ψ, ‖fourierCoeff
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) ψ‖ ^ 2) ≤
      (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
        ((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
    calc (∑ ψ, ‖fourierCoeff
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) ψ‖ ^ 2)
        = ∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 M) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 :=
          Finset.sum_congr rfl fun ψ _ => hterm ψ
      _ ≤ ∑ ψ, ((((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
              ((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2) := by
          refine Finset.sum_le_sum fun ψ _ => ?_
          have hA2 : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 ≤
              ((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_fourierCoeff_indFun263_le A ψ) 2
          have hM2 : ‖fourierCoeff (indFun263 M) ψ‖ ^ 2 ≤
              ((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_fourierCoeff_indFun263_le M ψ) 2
          have hprod : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
                ‖fourierCoeff (indFun263 M) ψ‖ ^ 2 ≤
              ((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
                ((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 :=
            mul_le_mul hA2 hM2 (sq_nonneg _) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
      _ = (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
              ((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
            ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
          rw [← Finset.mul_sum, sum_norm_sq_fourierCoeff_indFun263]
  exact le_trans hcard hsumle

/-! ## §4. Density ⟹ `hD263` log algebra -/

/-- **Density ⟹ `hD263` (drafted).** If
`|T| ≥ exp(-Dexp)·|B|` then
`2 log(2|B|/|T|) + 2 log 2 ≤ 2·Dexp + 4 log 2`. -/
theorem log_two_mul_div_le_of_exp_density264 {Bcard Tcard Dexp : ℝ}
    (hB : 0 < Bcard) (hT : 0 < Tcard)
    (hdens : Real.exp (-Dexp) * Bcard ≤ Tcard) :
    2 * Real.log ((2 * Bcard) / Tcard) + 2 * Real.log 2 ≤
      2 * Dexp + 4 * Real.log 2 := by
  have h1 : Bcard / Tcard ≤ Real.exp Dexp := by
    rw [div_le_iff₀ hT]
    calc Bcard = Real.exp Dexp * (Real.exp (-Dexp) * Bcard) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ ≤ Real.exp Dexp * Tcard :=
          mul_le_mul_of_nonneg_left hdens (Real.exp_pos _).le
  have h2 : (2 * Bcard) / Tcard ≤ 2 * Real.exp Dexp := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : Real.log ((2 * Bcard) / Tcard) ≤ Real.log 2 + Dexp := by
    calc Real.log ((2 * Bcard) / Tcard) ≤ Real.log (2 * Real.exp Dexp) :=
          Real.log_le_log (div_pos (mul_pos (by norm_num) hB) hT) h2
      _ = Real.log 2 + Dexp := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith [h3]

/-! ## §5. The missing Schoen--Sisask input, as an explicit proposition -/

/-- **SS Thm 5.1 at tree normalization (MISSING — flagged hypothesis, not
proved here and not in-tree).** For `F₀ = 1_A * 1_M * 1_L` in tree
`convExp` normalization, some `T ⊆ B` of relative density at least
`exp(-Dexp)` (in the application
`Dexp = C·ε⁻²k²log(2/η)log(2K)`, `η = |M|/|L|`, `|A+B| ≤ K|A|`) has
`L∞` tuple invariance: `‖F₀(· + ∑ⱼ(b j - a j)) - F₀‖∞ ≤ ε·scale` for
all tuples `a, b` from `T`, where `scale = (|A|/|G|)(|M|/|G|)`.
This is Schoen--Sisask Thm 2.1 (`L^p` sampling) + Hölder (Thm 5.1
proof, `p = 3 log(2/η)`); see the md report §3 for the sampler-route
attempt and the exact remaining sub-steps. -/
def Ss51Output264 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A M L : Finset G}
    (k : ℕ) (ε Dexp : ℝ) : Prop :=
  ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
    Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
    ∀ a b : Fin k → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) → ∀ x : G,
      ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)
            (x + ∑ j, (b j - a j)) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ)))

/-! ## §6. Assembly from `Ss51Output264` (corrected `T - z` bookkeeping) -/

set_option maxHeartbeats 800000 in
/-- **KM Lemma 8.5 form from SS Thm 5.1 output (drafted assembly).**
Same conclusion as Sub292's `exists_km85_budget_fixed263`, except:
the ambient density/rank bookkeeping uses `T` (Sanders applied to
`T ⊆ B`, spectrum transferred to `X = T - z` by §2), the radius floor
is stated with `D263` in place of the `T`-log (weaker, statable), and
the witnesses `T, X, z` are returned. Modulo `Ss51Output264` this is
proved here from in-tree inputs (Sanders clean at `δ = 1/2`, Sub292's
`norm_smoothed_triple_le263`, `sqrt_eta_mul_triple_bound263`,
`norm_translate_le_of_smoothed263`). -/
theorem exists_km85_of_ss51_output264 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    {A M L : Finset G} (hM : M.Nonempty) (hL : L.Nonempty)
    {ε ν η D263 Dexp : ℝ} (hε0 : 0 ≤ ε) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hνle : ν ≤ ε * Real.sqrt η)
    {k : ℕ} (hdecay2 : 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η)
    (hSS : Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L)
      k ε Dexp)
    (hD263bd : 2 * Dexp + 4 * Real.log 2 ≤ D263) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ) (T X : Finset G) (z : G),
      T ⊆ bohrSet Γ₀ ρ ∧ X = T.image (· - z) ∧ z ∈ T ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + 4 * D263 ∧
      (((ρ * ν * (1 / 2 : ℝ) ^ 2) /
          (1000000 * (Γ₀.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
      (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
      (∀ γ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
            ‖fourierCoeff (densityOfSubset X) ψ‖),
        ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          4 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      (∀ x : G,
        ‖convExp (iterConv (densityOfSubset X) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) +
        2 * Real.log 2 ≤ D263) := by
  classical
  obtain ⟨T, hTsub, hTne, hdens, hinv⟩ := hSS
  have hTne0 := hTne
  obtain ⟨z, hzT⟩ := hTne0
  have hXne : (T.image (· - z)).Nonempty := hTne.image _
  have hcsX : ∀ x : G,
      ‖convExp (iterConv (densityOfSubset (T.image (· - z))) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
        convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) :=
    fun x => hcs_of_tuple_inv264 hTne hzT (mul_nonneg hε0 (by positivity)) hinv x
  have hBpos : (0 : ℝ) < ((bohrSet Γ₀ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hD263T : 2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) +
        2 * Real.log 2 ≤ D263 :=
    le_trans (log_two_mul_div_le_of_exp_density264 hBpos hTpos hdens) hD263bd
  obtain ⟨Δ, _hΔsub, hΔcard, ρ'', hρ''pos, hρ''leρ, _hρ''ν, hfloor, hclose⟩ :=
    exists_dissociated_bohr_closeness_clean (Γ := Γ₀) (ρ := ρ)
      hρ0 hρ2 hreg hdpos hTsub hTne (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) hν0 hν1
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg'⟩ :=
    exists_isRegularBohr_dilate (Γ := Γ₀ ∪ Δ) (ρ := ρ'') hρ''pos
      (le_trans hρ''leρ hρ2)
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by linarith [hρ''pos] : (0 : ℝ) < ρ'' / 2) hρ'lo
  have hρ'leρ : ρ' ≤ ρ := le_trans hρ'hi hρ''leρ
  have hclose' : ∀ γ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
          ‖fourierCoeff (densityOfSubset (T.image (· - z))) ψ‖),
      ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν := by
    intro γ hγ t ht
    rw [filter_spec_image_sub264] at hγ
    exact hclose γ hγ t (bohrSet_mono hρ'hi ht)
  have hΔle : (Δ.card : ℝ) ≤
      4 * (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) +
        2 * Real.log 2) := by
    have h14 : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [h14] at hΔcard
    linarith
  have hcardunion : ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (Δ.card : ℝ) := by
    exact_mod_cast Finset.card_union_le Γ₀ Δ
  have hrank : ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + 4 * D263 := by
    linarith [hcardunion, hΔle, hD263T]
  -- Radius floor with `D263` in the denominator (weaker than the
  -- `T`-log floor from Sanders, by monotonicity in the denominator).
  have hTlognn : 0 ≤ 2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) +
        2 * Real.log 2 := by
    have hLnn : 0 ≤ Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hTpos]
      have h1 : (T.card : ℝ) ≤ ((bohrSet Γ₀ ρ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hTsub
      linarith [h1, hBpos.le]
    have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [hLnn, hlog2nn]
  have hfloorD : ((ρ * ν * (1 / 2 : ℝ) ^ 2) /
        (1000000 * (Γ₀.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ' := by
    have hnum_nn : (0 : ℝ) ≤ ρ * ν * (1 / 2 : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hρ0.le hν0.le) (by positivity)
    have hdenTpos : (0 : ℝ) < 1000000 * (Γ₀.card : ℝ) ^ 2 *
        (1 + (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) +
          2 * Real.log 2)) :=
      mul_pos (mul_pos (by norm_num) (pow_pos hdpos 2)) (by linarith [hTlognn])
    have hdenle : 1000000 * (Γ₀.card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) +
            2 * Real.log 2)) ≤
        1000000 * (Γ₀.card : ℝ) ^ 2 * (1 + D263) :=
      mul_le_mul_of_nonneg_left (by linarith [hD263T])
        (mul_nonneg (by norm_num) (sq_nonneg _))
    refine le_trans (div_le_div_of_nonneg_left hnum_nn hdenTpos hdenle) ?_
    exact le_trans hfloor (by linarith [hρ'lo])
  have hsize : (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) :=
    pow_card_mul_le_card_bohrSet hρ'pos.le (le_trans hρ'leρ hρ2)
  have hTBnn : (0 : ℝ) ≤ ((A.card : ℝ) / (Fintype.card G : ℝ)) *
      Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) := by positivity
  have hscale_eq : Real.sqrt η *
        (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
            ((L.card : ℝ) / (Fintype.card G : ℝ)))) =
      ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ((M.card : ℝ) / (Fintype.card G : ℝ)) := by
    rw [hηdef]
    exact sqrt_eta_mul_triple_bound263 hM hL
  have hinvar : ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
      ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
        convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        4 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
    intro t ht x
    have hclose_t : ∀ ψ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset (T.image (· - z))) ψ‖ →
        ‖ψ t - 1‖ ≤ ν := by
      intro ψ hψ
      exact hclose' ψ (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ.le⟩) t ht
    have hsm := norm_smoothed_triple_le263 (A := A) (M := M) (L := L)
      (X := T.image (· - z)) (k := k) hXne hν0.le hclose_t (t := t) (x := x)
    have hfactor : ν + 2 * (1 / 2 : ℝ) ^ k ≤ 2 * (ε * Real.sqrt η) := by
      linarith [hνle, hdecay2]
    have hsmle : ‖convExp (iterConv (densityOfSubset (T.image (· - z))) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t) -
        convExp (iterConv (densityOfSubset (T.image (· - z))) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x‖ ≤
        2 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
      calc ‖convExp (iterConv (densityOfSubset (T.image (· - z))) k)
              (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t) -
            convExp (iterConv (densityOfSubset (T.image (· - z))) k)
              (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x‖
          ≤ (2 * (ε * Real.sqrt η)) *
              (((A.card : ℝ) / (Fintype.card G : ℝ)) *
                Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
                  ((L.card : ℝ) / (Fintype.card G : ℝ)))) :=
            le_trans hsm (mul_le_mul_of_nonneg_right hfactor hTBnn)
        _ = 2 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
              ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
            rw [show (2 * (ε * Real.sqrt η)) *
                  (((A.card : ℝ) / (Fintype.card G : ℝ)) *
                    Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
                      ((L.card : ℝ) / (Fintype.card G : ℝ)))) =
                2 * ε * (Real.sqrt η *
                  (((A.card : ℝ) / (Fintype.card G : ℝ)) *
                    Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
                      ((L.card : ℝ) / (Fintype.card G : ℝ))))) by ring,
              hscale_eq]
        _ = 2 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
              ((M.card : ℝ) / (Fintype.card G : ℝ))) := by ring
    have h1 : ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (iterConv (densityOfSubset (T.image (· - z))) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t)‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
      rw [norm_sub_rev]
      exact hcsX (x + t)
    have h3 : ‖convExp (iterConv (densityOfSubset (T.image (· - z))) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
        convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := hcsX x
    have hdecomp : convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x =
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (iterConv (densityOfSubset (T.image (· - z))) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t)) +
        (convExp (iterConv (densityOfSubset (T.image (· - z))) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t) -
          convExp (iterConv (densityOfSubset (T.image (· - z))) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x) +
        (convExp (iterConv (densityOfSubset (T.image (· - z))) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x) := by ring
    have h1' := h1
    rw [norm_sub_rev] at h1'
    have hgen := norm_translate_le_of_smoothed263 h1' h3 hsmle
    refine le_trans hgen (le_of_eq ?_)
    ring
  exact ⟨Δ, ρ', T, T.image (· - z), z, hTsub, rfl, hzT, hρ'pos, hρ'leρ,
    hreg', hrank, hfloorD, hsize, hclose', hinvar, hcsX, hD263T⟩

/-- **Literal feed into Sub292 (drafted, conditional).** Under the
extra hypothesis `T - z ⊆ B` (not available from SS Thm 5.1 in
general; see md §2.4), the tuple invariance and density above supply
`hcs263`/`hD263` verbatim, and Sub292's
`exists_km85_budget_fixed263` applies with `X_T := T - z`. -/
theorem exists_km85_budget_fixed263_of_tuple264 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    {A M L T : Finset G} {z : G} (hzT : z ∈ T) (hTsub : T ⊆ bohrSet Γ₀ ρ)
    (hTne : T.Nonempty) (hXsubB : T.image (· - z) ⊆ bohrSet Γ₀ ρ)
    (hM : M.Nonempty) (hL : L.Nonempty)
    {ε ν η D263 Dexp : ℝ} (hε0 : 0 ≤ ε) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hνle : ν ≤ ε * Real.sqrt η)
    {k : ℕ} (hdecay2 : 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η)
    (hinv : ∀ a b : Fin k → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
      ∀ x : G,
        ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)
              (x + ∑ j, (b j - a j)) -
            convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ))))
    (hdens : Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ))
    (hD263bd : 2 * Dexp + 4 * Real.log 2 ≤ D263) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + 4 * D263 ∧
      (((ρ * ν * (1 / 2 : ℝ) ^ 2) /
          (1000000 * (Γ₀.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) /
              ((T.image (· - z)).card : ℝ)) +
              2 * Real.log 2)))) ≤ 2 * ρ') ∧
      (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
      (∀ γ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
            ‖fourierCoeff (densityOfSubset (T.image (· - z))) ψ‖),
        ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          4 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) := by
  classical
  have hXne : (T.image (· - z)).Nonempty := hTne.image _
  have hXcard : (T.image (· - z)).card = T.card :=
    Finset.card_image_of_injective _
      (fun a b hab => by
        have h2 := congrArg (· + z) hab
        simpa using h2)
  have hcsX : ∀ x : G,
      ‖convExp (iterConv (densityOfSubset (T.image (· - z))) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
        convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) :=
    fun x => hcs_of_tuple_inv264 hTne hzT (mul_nonneg hε0 (by positivity)) hinv x
  have hBpos : (0 : ℝ) < ((bohrSet Γ₀ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hD263X : 2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) /
        ((T.image (· - z)).card : ℝ)) + 2 * Real.log 2 ≤ D263 := by
    rw [hXcard]
    exact le_trans (log_two_mul_div_le_of_exp_density264 hBpos hTpos hdens) hD263bd
  exact exists_km85_budget_fixed263 hρ0 hρ2 hreg hdpos hXsubB hXne hM hL
    hε0 hν0 hν1 hηdef hνle hdecay2 hcsX hD263X

/-! ## §7. Budget algebra on top of Sub292's `km_budget263` -/

/-- **Budget: `D263` from the SS density exponent (drafted).** If
`Dexp ≤ ε⁻²k²log(2/η)log(2K)` (SS Thm 5.1 density, constants = 1) and
`D263 ≤ 2·Dexp + 4log2`, then `D263` is at most twice Sub292's
`km_budget263` bound plus `4log2`. -/
theorem D263_le_two_mul_km_budget264 {d s : ℕ} {ε η K kr Dexp D263 : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηlb : 1 / (2 : ℝ) ^ s ≤ η)
    (hK0 : 0 < K) (hK : K ≤ (2 : ℝ) ^ d) (hK1 : 1 ≤ K)
    (hkr0 : 0 ≤ kr) (hkr : kr ≤ Real.log (2 / (ε * η)) + 1)
    (hDexp : Dexp ≤ (1 / ε ^ 2) * kr ^ 2 * Real.log (2 / η) * Real.log (2 * K))
    (hD263 : D263 ≤ 2 * Dexp + 4 * Real.log 2) :
    D263 ≤ 2 * ((Real.log 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1) *
        (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 / ε ^ 2) +
      4 * Real.log 2 := by
  have hkm := km_budget263 hε hε1 hη hη1 hηlb hK0 hK hK1 hkr0 hkr hDexp
  linarith [hkm, hD263]

/-- **Budget in `O(ds³/ε² + ds·log²(1/ε)/ε²)` form (drafted).**
Young (`young_sq_add263`, Sub292) applied to `km_budget263`. -/
theorem D263_le_ds_form264 {d s : ℕ} {ε η K kr Dexp D263 : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηlb : 1 / (2 : ℝ) ^ s ≤ η)
    (hK0 : 0 < K) (hK : K ≤ (2 : ℝ) ^ d) (hK1 : 1 ≤ K)
    (hkr0 : 0 ≤ kr) (hkr : kr ≤ Real.log (2 / (ε * η)) + 1)
    (hDexp : Dexp ≤ (1 / ε ^ 2) * kr ^ 2 * Real.log (2 / η) * Real.log (2 * K))
    (hD263 : D263 ≤ 2 * Dexp + 4 * Real.log 2) :
    D263 ≤ 2 * (((Real.log 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1) / ε ^ 2) *
        (2 * (((s : ℝ) + 1) * Real.log 2) ^ 2 +
          2 * (Real.log (2 / ε) + 1) ^ 2)) +
      4 * Real.log 2 := by
  have hkm := km_budget263 hε hε1 hη hη1 hηlb hK0 hK hK1 hkr0 hkr hDexp
  have hyoung := young_sq_add263
    (S := ((s : ℝ) + 1) * Real.log 2) (L := Real.log (2 / ε) + 1)
  have hfactor_nn : (0 : ℝ) ≤
      (Real.log 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1) / ε ^ 2 :=
    div_nonneg (by positivity) (sq_nonneg ε)
  have hmul := mul_le_mul_of_nonneg_left hyoung hfactor_nn
  have heq : (Real.log 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1) *
        (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 / ε ^ 2 =
      ((Real.log 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1) / ε ^ 2) *
        (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 := by
    ring
  linarith [hkm, hmul, heq, hD263]

end Erdos787Analytic.Sub298CrootSisask
