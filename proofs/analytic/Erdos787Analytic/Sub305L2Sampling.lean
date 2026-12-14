import Erdos787Analytic.Sub299Ss51
import Erdos787Analytic.FourierSmoothing

/-!
# Sub266: `L2Sampling265` — disproof at the stated budget for small `C0`,
corrected spectrum-budget sampling, and the averaging/interpolation obstructions

Scratch only: `C:\Temp\opencode\sub266_l2sampling.lean`. No edits to
`proofs/`. Verify with `lake env lean C:\Temp\opencode\sub266_l2sampling.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`.

Target (verbatim, Sub299Ss51.lean:360-371): `L2Sampling265 eps2 K C0 Dexp`
is the implication
`0<C0 → 1≤K → 0<eps2≤1 → (bohrSet Γ₀ ρ).Nonempty →
 |A+bohrSet Γ₀ ρ| ≤ K|A| → 2·C0·log(2K)/eps2²+1 ≤ Dexp →
 ∃T⊆bohrSet Γ₀ ρ, … exp(-Dexp)|bohrSet Γ₀ ρ| ≤ |T| ∧
 ∀t∈T, l2sq262(τ_t(1_A*1_L)-1_A*1_L) ≤ (eps2·a·√l)²`
(single-shift p=2 Schoen–Sisask Thm 2.1, ss1408.tex:249-252).

What is proved here:

* §1 (assignment steps (1)–(3), quantified): the exact Fourier averaging
  identity over `t∈S`, its crude `4|S|·𝔼‖f‖²` bound, a Finset Markov
  counting lemma, the `L^m`-vs-`L²` interpolation inequality for natural
  `m≥2`, and the SS parameter factor `(1/η)^{1/p}≤e^{1/3}<2` at
  `p=3log(2/η)`. Together these show plain uniform averaging + Markov at
  `p=2` gives density `≥1-4/eps2²` (useless for `eps2≤1`), and the
  general-`p` Hölder factor is the *only* place `p≍3log(2/η)` helps; the
  Croot–Sisask sampling at general `p` is not proved by interpolation.
* §2 (corrected budget, proved): a spectrum-Bohr sampling theorem.
  Splitting at `Γ_δ=Spec_{eps2/4}(μ_A)`, `ν=eps2/2`, every
  `t∈T=Bohr(Γ₀∪Γ_δ, min(ρ,eps2/2))` satisfies the exact `L2Sampling265`
  shift bound, with density `exp(-Dcorr)|Bohr(Γ₀,ρ)|≤|T|` for the
  *explicit* `Dcorr = |Γ₀∪Γ_δ|·log(10/min(ρ,eps2/2))`, and crudely
  `Dcorr ≤ (|Γ₀| + 16/(a·eps2²))·log(10/min(ρ,eps2/2))`.
  This is a true corrected-budget version of `L2Sampling265` (extra
  hypotheses `A.Nonempty`, `0<ρ≤2`; doubling is not even needed).
* §3 (original budget is false for small C0, proved): for the product
  group `(ZMod 2)^r × (ZMod 2)^r` and the subgroup
  `A={0}×(ZMod 2)^r` (so `K=|G|/|A|=2^r`, `Γ₀=∅`, `ρ=0`, `eps2=1`),
  the good shifts for `1_A*1_A` are exactly `A`, of density `1/K`.
  Hence any valid `Dexp` must satisfy `Dexp≥log K`; with `C0=1/4` the
  Sub299 budget `2·C0·log(2K)+1` is `< log K` for `r≥5`. So
  `L2Sampling265` as stated (for *every* `C0>0`) is false; necessarily
  `2·C0≳1` already from this family, and Sub292's
  `D263 ≤ 2·Dexp+4log2` chain cannot be fed at KM scale by §2's
  corrected `Dcorr` either (`16/(a·eps2²)` with
  `eps2=ε√η/(2(2k+1))` is `≍k²/(aε²η)`, versus KM's
  `D263=O(ds³/ε²+ds·log²(1/ε)/ε²)`; see report).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub299Ss51

namespace Erdos787Analytic.Sub305L2Sampling

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Averaging identity, Markov, interpolation, the `p≍3log(2/η)` factor -/

/-- **Exact L² averaging identity** (assignment step (1)): averaging the
translation defect over `t∈S` diagonalises in Fourier:
`Σ_{t∈S} 𝔼‖τ_t f-f‖² = Σ_ψ‖f̂ψ‖²·Σ_{t∈S}‖ψ(t)-1‖²`
(in-tree `fourierCoeff_translate_sub262`, Parseval form `l2sq262_eq_sum`). -/
theorem sum_l2sq_translate_sub_eq266 {f : G → ℂ} (S : Finset G) :
    (∑ t ∈ S, l2sq262 (fun x => f (x + t) - f x)) =
      ∑ ψ, ‖fourierCoeff f ψ‖ ^ 2 * (∑ t ∈ S, ‖ψ t - 1‖ ^ 2) := by
  classical
  calc (∑ t ∈ S, l2sq262 (fun x => f (x + t) - f x))
      = ∑ t ∈ S, ∑ ψ, ‖fourierCoeff f ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [l2sq262_eq_sum]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [fourierCoeff_translate_sub262, norm_mul, mul_pow]
    _ = ∑ ψ, ∑ t ∈ S, ‖fourierCoeff f ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 :=
        Finset.sum_comm
    _ = ∑ ψ, ‖fourierCoeff f ψ‖ ^ 2 * (∑ t ∈ S, ‖ψ t - 1‖ ^ 2) := by
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [Finset.mul_sum]

/-- **Crude averaged bound**: since `‖ψ(t)-1‖≤2`, the average over any
`S` is at most `4|S|·𝔼‖f‖²`. At the `L2Sampling265` target
`eps2²·a²·l` with `𝔼‖P‖²≤a²l` this is `4/eps2²` times too large —
this is exactly why uniform averaging + Markov (next lemma) cannot
produce the good set at `p=2` (density `≥1-4/eps2²≤0`). -/
theorem sum_l2sq_translate_sub_le266 {f : G → ℂ} (S : Finset G) :
    (∑ t ∈ S, l2sq262 (fun x => f (x + t) - f x)) ≤
      (4 * (S.card : ℝ)) * l2sq262 f := by
  classical
  rw [sum_l2sq_translate_sub_eq266]
  calc (∑ ψ, ‖fourierCoeff f ψ‖ ^ 2 * (∑ t ∈ S, ‖ψ t - 1‖ ^ 2))
      ≤ ∑ ψ, ‖fourierCoeff f ψ‖ ^ 2 * (∑ _t ∈ S, (4 : ℝ)) := by
        refine Finset.sum_le_sum fun ψ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine Finset.sum_le_sum fun t _ => ?_
        have h := norm_char_sub_one_le_two ψ t
        nlinarith [norm_nonneg (ψ t - 1), h]
    _ = (4 * (S.card : ℝ)) * l2sq262 f := by
        rw [Finset.sum_const, nsmul_eq_mul, l2sq262_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ => by ring

/-- **Finset Markov counting**: the `α`-bad set (`α<u t`) satisfies
`|{t∈S : α<u t}|·α ≤ Σ_{t∈S} u t` for nonnegative `u`. -/
theorem card_filter_mul_le_sum266 {S : Finset G} {u : G → ℝ}
    (hu : ∀ t ∈ S, 0 ≤ u t) {α : ℝ} (_hα : 0 ≤ α) :
    ((S.filter (fun t => α < u t)).card : ℝ) * α ≤ ∑ t ∈ S, u t := by
  classical
  calc ((S.filter (fun t => α < u t)).card : ℝ) * α
      = ∑ _t ∈ S.filter (fun t => α < u t), α := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ S.filter (fun t => α < u t), u t := by
        refine Finset.sum_le_sum fun t ht => ?_
        exact (Finset.mem_filter.mp ht).2.le
    _ ≤ ∑ t ∈ S, u t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun t ht _ => hu t ht)

/-- **Interpolation** (assignment step (3), natural-exponent form): if
`‖h‖∞≤B` then for `m≥2`, `Σ‖h‖^m ≤ B^{m-2}·Σ‖h‖²`. This is the bound
`‖τ_t f-f‖_p^p ≤ (2‖f‖∞)^{p-2}‖τ_t f-f‖_2²` used to pass between
exponents; combined with the crude average above it only loses a
factor `(C/eps2)^p`, so it does **not** by itself give a good translate
set — the missing input remains Croot–Sisask sampling at general `p`. -/
theorem sum_norm_pow_le266 {h : G → ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ x, ‖h x‖ ≤ B) {m : ℕ} (hm : 2 ≤ m) :
    (∑ x, ‖h x‖ ^ m) ≤ B ^ (m - 2) * (∑ x, ‖h x‖ ^ 2) := by
  classical
  calc (∑ x, ‖h x‖ ^ m)
      ≤ ∑ x, B ^ (m - 2) * ‖h x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hpow : ‖h x‖ ^ m = ‖h x‖ ^ (m - 2) * ‖h x‖ ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        have hle : ‖h x‖ ^ (m - 2) ≤ B ^ (m - 2) :=
          pow_le_pow_left₀ (norm_nonneg _) (hbound x) _
        calc ‖h x‖ ^ (m - 2) * ‖h x‖ ^ 2
            ≤ B ^ (m - 2) * ‖h x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = B ^ (m - 2) * ‖h x‖ ^ 2 := rfl
    _ = B ^ (m - 2) * (∑ x, ‖h x‖ ^ 2) := by rw [Finset.mul_sum]

/-- **SS parameter factor at `p=3log(2/η)`**: for `0<η≤1`,
`(1/η)^{1/(3log(2/η))} ≤ exp(1/3)`. This is the estimate
`(|L|/|M|)^{1/p}≤e^{1/3}` in SS Thm 5.1's proof (ss1408.tex:522)
that replaces the `p=2` factor `η^{-1/2}`. -/
theorem rpow_inv_le_exp_third266 {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (η⁻¹) ^ ((3 * Real.log (2 / η))⁻¹) ≤ Real.exp (1 / 3) := by
  classical
  have h2η : (1 : ℝ) < 2 / η := by
    rw [lt_div_iff₀ hη0]
    linarith
  have hLpos : 0 < Real.log (2 / η) := Real.log_pos h2η
  have hlogle : Real.log η⁻¹ ≤ Real.log (2 / η) := by
    rw [Real.log_inv, Real.log_div (by norm_num) hη0.ne']
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have harg : Real.log η⁻¹ * (3 * Real.log (2 / η))⁻¹ ≤ 1 / 3 := by
    calc Real.log η⁻¹ * (3 * Real.log (2 / η))⁻¹
        ≤ Real.log (2 / η) * (3 * Real.log (2 / η))⁻¹ :=
          mul_le_mul_of_nonneg_right hlogle
            (inv_nonneg.mpr (by positivity))
      _ = 1 / 3 := by field_simp [hLpos.ne']
  rw [Real.rpow_def_of_pos (inv_pos.mpr hη0)]
  exact Real.exp_le_exp.mpr harg

/-- Corollary: the SS factor is `< 2` (since `1/3 < log 2`). -/
theorem rpow_inv_lt_two266 {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (η⁻¹) ^ ((3 * Real.log (2 / η))⁻¹) < 2 := by
  refine lt_of_le_of_lt (rpow_inv_le_exp_third266 hη0 hη1) ?_
  have h13 : (1 : ℝ) / 3 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  calc Real.exp (1 / 3) < Real.exp (Real.log 2) := Real.exp_strictMono h13
    _ = 2 := Real.exp_log (by norm_num)

/-! ## §2. Corrected-budget spectrum sampling -/

/-- Relation between the indicator and density normalisations:
`‖Âψ‖ = (|A|/|G|)·‖μ̂_A ψ‖` (since `μ_A = (|G|/|A|)·1_A`). -/
theorem norm_fourierCoeff_ind_eq266 {A : Finset G} (hA : A.Nonempty)
    (ψ : AddChar G ℂ) :
    ‖fourierCoeff (indFun263 A) ψ‖ =
      ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ‖fourierCoeff (densityOfSubset A) ψ‖ := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hcoeff : fourierCoeff (densityOfSubset A) ψ =
      ((Fintype.card G : ℂ) / (A.card : ℂ)) * fourierCoeff (indFun263 A) ψ := by
    have hpt : ∀ x : G, densityOfSubset A x =
        ((Fintype.card G : ℂ) / (A.card : ℂ)) * indFun263 A x := by
      intro x
      by_cases hx : x ∈ A <;> simp [densityOfSubset, indFun263, hx]
    unfold fourierCoeff
    have hterm : ∀ x ∈ Finset.univ,
        densityOfSubset A x * (starRingEnd ℂ) (ψ x) =
          ((Fintype.card G : ℂ) / (A.card : ℂ)) *
            (indFun263 A x * (starRingEnd ℂ) (ψ x)) := by
      intro x _
      rw [hpt x]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  have hnorm : ‖fourierCoeff (densityOfSubset A) ψ‖ =
      ((Fintype.card G : ℝ) / (A.card : ℝ)) *
        ‖fourierCoeff (indFun263 A) ψ‖ := by
    rw [hcoeff, norm_mul, norm_div]
    simp
  rw [hnorm]
  field_simp [hG.ne', hA0.ne']

/-- Large-spectrum size for `μ_A`: `|Spec_δ(μ_A)|·δ² ≤ |G|/|A| = 1/a`
(in-tree `card_largeSpectrum_le` + `parsevalRHS_densityOfSubset`). -/
theorem spec_card_mul_sq_le266 {A : Finset G} (hA : A.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ((specOf262 (densityOfSubset A) δ).card : ℝ) * δ ^ 2 ≤
      (Fintype.card G : ℝ) / (A.card : ℝ) := by
  classical
  have h := card_largeSpectrum_le (densityOfSubset A) hδ
  rw [parsevalRHS_densityOfSubset hA] at h
  simpa [specOf262] using h

/-- **Corrected-budget sampling (core, exact density exponent).**
Extra hypotheses vs `L2Sampling265`: `A.Nonempty`, `0<ρ≤2` (doubling
is not needed). With `δ=eps2/4`, `ν=eps2/2`,
`Γδ=Spec_δ(μ_A)`, `ρ''=min(ρ,ν)`, the set
`T=Bohr(Γ₀∪Γδ,ρ'')` satisfies the `L2Sampling265` shift bound for
every `t∈T` (split at `Γδ`: on-spectrum `‖ψt-1‖≤ν`, off-spectrum
`‖Âψ‖≤aδ`), and
`exp(-|Γ₀∪Γδ|·log(10/ρ''))·|Bohr(Γ₀,ρ)| ≤ |T|`
(in-tree `pow_card_mul_le_card_bohrSet` + `|Bohr(Γ₀,ρ)|≤|G|`). -/
theorem exists_good_corrected_core266 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {eps2 : ℝ} (he0 : 0 < eps2) (he1 : eps2 ≤ 1) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-(((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) *
        Real.log (10 / min ρ (eps2 / 2)))) *
        ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ t ∈ T, l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) ≤
        (eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  set l0 : ℝ := (L.card : ℝ) / (Fintype.card G : ℝ) with hl0def
  set δ : ℝ := eps2 / 4 with hδdef
  set ν : ℝ := eps2 / 2 with hνdef
  set Γδ : Finset (AddChar G ℂ) := specOf262 (densityOfSubset A) δ with hΓδdef
  set Γ' : Finset (AddChar G ℂ) := Γ₀ ∪ Γδ with hΓ'def
  set ρ'' : ℝ := min ρ ν with hρ''def
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have ha0nn : 0 ≤ a0 := by rw [ha0def]; positivity
  have hl0nn : 0 ≤ l0 := by rw [hl0def]; positivity
  have hρ''pos : 0 < ρ'' := lt_min hρ0 (by rw [hνdef]; positivity)
  have hρ''leρ : ρ'' ≤ ρ := min_le_left _ _
  have hρ''leν : ρ'' ≤ ν := min_le_right _ _
  have hρ''le2 : ρ'' ≤ 2 := le_trans hρ''leρ hρ2
  set T : Finset G := bohrSet Γ' ρ'' with hTdef
  have hTsub : T ⊆ bohrSet Γ₀ ρ := by
    intro t ht
    rw [mem_bohrSet] at ht ⊢
    intro γ hγ
    exact le_trans (ht γ (Finset.mem_union_left Γδ hγ)) hρ''leρ
  have hTne : T.Nonempty := ⟨0, zero_mem_bohrSet hρ''pos.le⟩
  -- Density.
  have hBcardle : ((bohrSet Γ₀ ρ).card : ℝ) ≤ (Fintype.card G : ℝ) := by
    have h := Finset.card_le_card (Finset.subset_univ (bohrSet Γ₀ ρ))
    rw [Finset.card_univ] at h
    exact_mod_cast h
  have hsize := pow_card_mul_le_card_bohrSet (Γ := Γ') (ρ := ρ'')
    hρ''pos.le hρ''le2
  have hexp_eq : Real.exp (-(((Γ'.card : ℝ)) * Real.log (10 / ρ''))) =
      (ρ'' / 10) ^ Γ'.card := by
    have hloginv : Real.log (ρ'' / 10) = -Real.log (10 / ρ'') := by
      rw [← Real.log_inv]
      congr 1
      rw [inv_div]
    have h1 : -(((Γ'.card : ℝ)) * Real.log (10 / ρ'')) =
        (Γ'.card : ℝ) * Real.log (ρ'' / 10) := by
      rw [hloginv]; ring
    rw [h1, Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < ρ'' / 10)]
  have hdens : Real.exp (-(((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) *
        Real.log (10 / min ρ (eps2 / 2)))) *
        ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) := by
    have hexp_eq' : Real.exp (-(((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) *
          Real.log (10 / min ρ (eps2 / 2)))) =
        (ρ'' / 10) ^ Γ'.card := hexp_eq
    calc Real.exp (-(((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) *
            Real.log (10 / min ρ (eps2 / 2)))) *
            ((bohrSet Γ₀ ρ).card : ℝ)
        ≤ Real.exp (-(((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) *
            Real.log (10 / min ρ (eps2 / 2)))) * (Fintype.card G : ℝ) :=
          mul_le_mul_of_nonneg_left hBcardle (Real.exp_pos _).le
      _ = (ρ'' / 10) ^ Γ'.card * (Fintype.card G : ℝ) := by rw [hexp_eq']
      _ ≤ (T.card : ℝ) := hsize
  -- Shift bound.
  have hbound : ∀ t ∈ T, l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) ≤
      (eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 := by
    intro t ht
    have htclose : ∀ ψ ∈ Γδ, ‖ψ t - 1‖ ≤ ν := by
      intro ψ hψ
      have hmem : ‖ψ t - 1‖ ≤ ρ'' := by
        rw [hTdef, mem_bohrSet] at ht
        exact ht ψ (Finset.mem_union_right Γ₀ hψ)
      exact le_trans hmem hρ''leν
    have hoffA : ∀ ψ ∉ Γδ, ‖fourierCoeff (indFun263 A) ψ‖ ≤ a0 * δ := by
      intro ψ hψ
      have hμlt : ‖fourierCoeff (densityOfSubset A) ψ‖ < δ := by
        by_contra hc
        exact hψ (hΓδdef ▸ mem_specOf262.mpr (le_of_not_gt hc))
      rw [norm_fourierCoeff_ind_eq266 hA ψ]
      exact mul_le_mul_of_nonneg_left hμlt.le ha0nn
    have hÂle : ∀ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ≤ a0 :=
      fun ψ => norm_fourierCoeff_indFun263_le A ψ
    have hPhat : ∀ ψ : AddChar G ℂ,
        ‖fourierCoeff (convExp (indFun263 A) (indFun263 L)) ψ‖ ^ 2 *
          ‖ψ t - 1‖ ^ 2 =
          ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 := by
      intro ψ
      rw [fourierCoeff_convExp, norm_mul, mul_pow]
    have hterm : ∀ ψ : AddChar G ℂ,
        ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 ≤
          (a0 ^ 2 * (ν ^ 2 + 4 * δ ^ 2)) * ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 := by
      intro ψ
      have hÂ2 : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 ≤ a0 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hÂle ψ) 2
      have hL2nn : (0 : ℝ) ≤ ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 := sq_nonneg _
      by_cases hψ : ψ ∈ Γδ
      · have hψ2 : ‖ψ t - 1‖ ^ 2 ≤ ν ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (htclose ψ hψ) 2
        have hprod : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
              ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 ≤
            a0 ^ 2 * ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ν ^ 2 := by
          refine mul_le_mul ?_ hψ2 (sq_nonneg _) (by positivity)
          exact mul_le_mul hÂ2 le_rfl hL2nn (sq_nonneg a0)
        refine le_trans hprod ?_
        have hνδ : (0 : ℝ) ≤ 4 * δ ^ 2 := by positivity
        nlinarith [hL2nn, sq_nonneg a0, hνδ,
          mul_nonneg (sq_nonneg a0) hL2nn]
      · have hÂ2δ : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 ≤ (a0 * δ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hoffA ψ hψ) 2
        have hψ2 : ‖ψ t - 1‖ ^ 2 ≤ (4 : ℝ) := by
          have h := norm_char_sub_one_le_two ψ t
          nlinarith [norm_nonneg (ψ t - 1), h]
        have hprod : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
              ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 ≤
            (a0 * δ) ^ 2 * ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * 4 := by
          refine mul_le_mul ?_ hψ2 (sq_nonneg _) (by positivity)
          exact mul_le_mul hÂ2δ le_rfl hL2nn (sq_nonneg (a0 * δ))
        refine le_trans hprod ?_
        have hν2 : (0 : ℝ) ≤ ν ^ 2 := sq_nonneg ν
        nlinarith [hL2nn, sq_nonneg a0, hν2, sq_nonneg δ,
          mul_nonneg (sq_nonneg a0) hL2nn]
    have hsumL : (∑ ψ, ‖fourierCoeff (indFun263 L) ψ‖ ^ 2) = l0 := by
      rw [hl0def, sum_norm_sq_fourierCoeff_indFun263]
    have hcoeffsum : l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) =
        ∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
          ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 := by
      rw [l2sq262_eq_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [fourierCoeff_translate_sub262, norm_mul, mul_pow, hPhat ψ]
    have htarget : (eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 =
        eps2 ^ 2 * a0 ^ 2 * l0 := by
      rw [ha0def, hl0def, mul_pow, mul_pow, Real.sq_sqrt hl0nn]
    rw [hcoeffsum, htarget]
    calc (∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2)
        ≤ ∑ ψ, (a0 ^ 2 * (ν ^ 2 + 4 * δ ^ 2)) *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 :=
          Finset.sum_le_sum fun ψ _ => hterm ψ
      _ = (a0 ^ 2 * (ν ^ 2 + 4 * δ ^ 2)) * l0 := by
          rw [← Finset.mul_sum, hsumL]
      _ ≤ eps2 ^ 2 * a0 ^ 2 * l0 := by
          have hcoef : ν ^ 2 + 4 * δ ^ 2 = eps2 ^ 2 / 2 := by
            rw [hνdef, hδdef]; ring
          rw [hcoef]
          have hnn : (0 : ℝ) ≤ a0 ^ 2 * l0 := by positivity
          nlinarith [sq_nonneg eps2, hnn]
  exact ⟨T, hTsub, hTne, hdens, hbound⟩

/-- **Corrected-budget `L2Sampling265` form**: same conclusion shape as
Sub299's `L2Sampling265`, but with the proved budget
`Dcorr = |Γ₀∪Spec_{eps2/4}(μ_A)|·log(10/min(ρ,eps2/2)) ≤ Dexp`
in place of `2·C0·log(2K)/eps2²+1 ≤ Dexp`, and the extra hypotheses
`A.Nonempty`, `0<ρ≤2`. -/
theorem l2Sampling266_corrected_budget266 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {eps2 Dexp : ℝ} (he0 : 0 < eps2) (he1 : eps2 ≤ 1)
    (hDexp : (((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) *
        Real.log (10 / min ρ (eps2 / 2))) ≤ Dexp) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ t ∈ T, l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) ≤
        (eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 := by
  obtain ⟨T, hTsub, hTne, hdens, hbound⟩ :=
    exists_good_corrected_core266 hA hρ0 hρ2 he0 he1
  refine ⟨T, hTsub, hTne, ?_, hbound⟩
  refine le_trans ?_ hdens
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.exp_le_exp.mpr (neg_le_neg hDexp)

/-- **Crude corrected budget**: the exact exponent of the core theorem
is at most `(|Γ₀| + 16/(a·eps2²))·log(10/min(ρ,eps2/2))`, using
`|Spec_{eps2/4}(μ_A)| ≤ 16/(a·eps2²)` (`spec_card_mul_sq_le266`).
Flagged mismatch: at KM scale `eps2=ε√η/(2(2k+1))` this is
`≍ k²log(10/min(ρ,eps2/2))/(a·ε²η)` — it carries `1/a` and `1/η`
factors absent from Sub292's `D263≍ε⁻²k²log(2/η)log(2K)`, so it does
not feed the `2·Dexp+4log2≤D263` chain. -/
theorem l2Sampling266_crude_budget266 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {eps2 Dexp : ℝ} (he0 : 0 < eps2) (he1 : eps2 ≤ 1)
    (hDexp : (((Γ₀.card : ℝ) +
        16 / (((A.card : ℝ) / (Fintype.card G : ℝ)) * eps2 ^ 2)) *
        Real.log (10 / min ρ (eps2 / 2))) ≤ Dexp) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ t ∈ T, l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) ≤
        (eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  have ha0pos : 0 < a0 := by rw [ha0def]; positivity
  have hδpos : (0 : ℝ) < eps2 / 4 := by positivity
  have hspec := spec_card_mul_sq_le266 hA hδpos
  have hspecle : ((specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) ≤
      16 / (a0 * eps2 ^ 2) := by
    have hle : ((specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) ≤
        ((Fintype.card G : ℝ) / (A.card : ℝ)) / (eps2 / 4) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (eps2 / 4) ^ 2)]
      exact hspec
    refine le_trans hle (le_of_eq ?_)
    rw [ha0def]
    field_simp [hG.ne', hA0.ne', he0.ne']
    ring
  have hminpos : (0 : ℝ) < min ρ (eps2 / 2) := lt_min hρ0 (by positivity)
  have hlognn : (0 : ℝ) ≤ Real.log (10 / min ρ (eps2 / 2)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hminpos]
    have h1 : min ρ (eps2 / 2) ≤ eps2 / 2 := min_le_right _ _
    linarith
  have hunionle : (((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ)) ≤
      (Γ₀.card : ℝ) + 16 / (a0 * eps2 ^ 2) := by
    have h := Finset.card_union_le Γ₀ (specOf262 (densityOfSubset A) (eps2 / 4))
    have hcast : ((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) ≤
        (Γ₀.card : ℝ) +
          ((specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) := by
      exact_mod_cast h
    refine le_trans hcast ?_
    rw [ha0def] at hspecle ⊢
    exact add_le_add le_rfl hspecle
  have hexactle : (((Γ₀ ∪ specOf262 (densityOfSubset A) (eps2 / 4)).card : ℝ) *
        Real.log (10 / min ρ (eps2 / 2))) ≤
      (((Γ₀.card : ℝ) + 16 / (a0 * eps2 ^ 2)) *
        Real.log (10 / min ρ (eps2 / 2))) :=
    mul_le_mul_of_nonneg_right hunionle hlognn
  refine l2Sampling266_corrected_budget266 hA hρ0 hρ2 he0 he1 ?_
  refine le_trans hexactle ?_
  rw [ha0def] at hDexp ⊢
  exact hDexp

/-! ## §3. `L2Sampling265` as stated is false for small `C0` -/

/-- **Subgroup counterexample (generic form).** Let `A` be a nonempty
finset closed under subtraction (a subgroup in finset form), `L=A`,
`Γ₀=∅`, `ρ=0` (so the ambient Bohr set is `G`), `eps2=1`,
`K=|G|/|A|`. Then `1_A*1_A` (tree) is `a·1_A`, its good shifts at
`eps2=1` are exactly `A` (for `t∉A` the defect is `2a³>a³`), so any
valid density exponent obeys `Dexp≥log K`. Consequently
`L2Sampling265 … 1 K C0 Dexp` is false whenever `0<C0`,
`Dexp = 2·C0·log(2K)/1²+1` **and** `Dexp < log K` (the last is the
instantiated numeric hypothesis). In particular no proof of the
Sub299 statement for *every* `C0>0` can exist: taking `2·C0<1` and
`K` large violates the necessary `Dexp≥log K`. -/
theorem not_l2Sampling265_of_subgroup266 {A : Finset G} (hAne : A.Nonempty)
    (hAsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A)
    {K C0 Dexp : ℝ}
    (hKdef : K = (Fintype.card G : ℝ) / (A.card : ℝ))
    (hC0 : 0 < C0)
    (hDexpdef : Dexp = 2 * C0 * Real.log (2 * K) / (1 : ℝ) ^ 2 + 1)
    (hlt : Dexp < Real.log K) :
    ¬ L2Sampling265 (Γ₀ := (∅ : Finset (AddChar G ℂ))) (ρ := 0)
        (A := A) (L := A) 1 K C0 Dexp := by
  classical
  intro hsub
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hAne
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  have ha0pos : 0 < a0 := by rw [ha0def]; positivity
  have ha0nn : 0 ≤ a0 := ha0pos.le
  have hKpos : 0 < K := by rw [hKdef]; positivity
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef]
    rw [one_le_div hA0]
    exact_mod_cast Finset.card_le_card (Finset.subset_univ A)
  have hB : bohrSet (∅ : Finset (AddChar G ℂ)) 0 = Finset.univ := by
    ext x
    simp [mem_bohrSet]
  have hBne : (bohrSet (∅ : Finset (AddChar G ℂ)) 0).Nonempty := by
    rw [hB]; exact ⟨0, Finset.mem_univ 0⟩
  have hsumset : sumset265 A (bohrSet (∅ : Finset (AddChar G ℂ)) 0) = Finset.univ := by
    rw [hB]
    ext z
    simp only [sumset265, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, iff_true]
    obtain ⟨a, ha⟩ := hAne
    exact ⟨(a, z - a), ha, by simp⟩
  have hdbl : ((sumset265 A (bohrSet (∅ : Finset (AddChar G ℂ)) 0)).card : ℝ) ≤
      K * (A.card : ℝ) := by
    rw [hsumset, Finset.card_univ, hKdef]
    rw [div_mul_cancel₀ _ hA0.ne']
  obtain ⟨T, _hTsub, _hTne, hdens, hbound⟩ :=
    hsub hC0 hK1 (by norm_num) (le_refl 1) hBne hdbl (by rw [hDexpdef])
  --`A` closed under subtraction also gives addition/negation closure.
  have h0A : (0 : G) ∈ A := by
    obtain ⟨a, ha⟩ := hAne
    simpa using hAsub a ha a ha
  have hAneg : ∀ x ∈ A, -x ∈ A := by
    intro x hx
    simpa using hAsub 0 h0A x hx
  have hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A := by
    intro x hx y hy
    have h := hAsub x hx (-y) (hAneg y hy)
    rwa [sub_neg_eq_add] at h
  -- The pair convolution for `L=A`.
  set P : G → ℂ := convExp (indFun263 A) (indFun263 A) with hPdef
  have hPval : ∀ z : G, P z = if z ∈ A then ((a0 : ℝ) : ℂ) else 0 := by
    intro z
    have hterm : ∀ y : G, indFun263 A y * indFun263 A (z - y) =
        if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0 := by
      intro y
      by_cases hy : y ∈ A
      · by_cases hz : z ∈ A
        · have hzy : z - y ∈ A := hAsub z hz y hy
          simp [indFun263, hy, hz, hzy]
        · have hzy : z - y ∉ A := by
            intro hzy
            apply hz
            have hmem : y + (z - y) ∈ A := hAadd y hy (z - y) hzy
            rwa [show y + (z - y) = z by abel] at hmem
          simp [indFun263, hy, hz, hzy]
      · simp [indFun263, hy]
    have hsum_eq : (∑ y, indFun263 A y * indFun263 A (z - y)) =
        ∑ y, if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun y _ => hterm y
    calc P z = ((Fintype.card G : ℂ))⁻¹ *
            (∑ y, indFun263 A y * indFun263 A (z - y)) := by
          rw [hPdef]
          rfl
      _ = ((Fintype.card G : ℂ))⁻¹ *
            (∑ y, if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0) := by
          rw [hsum_eq]
      _ = if z ∈ A then ((a0 : ℝ) : ℂ) else 0 := by
          by_cases hz : z ∈ A
          · rw [if_pos hz]
            have hsum : (∑ y, if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0) =
                (A.card : ℂ) := by
              simp [hz, Finset.sum_ite_mem, Finset.univ_inter]
            rw [hsum, ha0def]
            push_cast
            rw [div_eq_mul_inv, mul_comm]
          · rw [if_neg hz]
            simp [hz]
  -- Good shifts lie in `A`.
  have hTsubA : T ⊆ A := by
    intro t htT
    by_contra htA
    have hdiffnorm : ∀ x : G, ‖P (x + t) - P x‖ ^ 2 =
        a0 ^ 2 * ((if x ∈ A then (1 : ℝ) else 0) +
          (if x + t ∈ A then (1 : ℝ) else 0)) := by
      intro x
      have hnotboth : ¬ (x ∈ A ∧ x + t ∈ A) := by
        rintro ⟨hx, hxt⟩
        apply htA
        have hmem : (x + t) - x ∈ A := hAsub (x + t) hxt x hx
        rwa [show (x + t) - x = t by abel] at hmem
      by_cases hx : x ∈ A <;> by_cases hxt : x + t ∈ A
      · exact (hnotboth ⟨hx, hxt⟩).elim
      · rw [hPval, hPval, if_neg hxt, if_pos hx]
        simp [hx, hxt, Complex.norm_real, abs_of_nonneg ha0nn]
      · rw [hPval, hPval, if_pos hxt, if_neg hx]
        simp [hx, hxt, Complex.norm_real, abs_of_nonneg ha0nn]
      · rw [hPval, hPval, if_neg hxt, if_neg hx]
        simp [hx, hxt]
    have hl2eq : l2sq262 (fun x => P (x + t) - P x) = 2 * a0 ^ 3 := by
      have hsumind : (∑ x, ((if x ∈ A then (1 : ℝ) else 0) +
            (if x + t ∈ A then (1 : ℝ) else 0))) = 2 * (A.card : ℝ) := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ x, if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
          simp [Finset.sum_ite_mem, Finset.univ_inter]
        have h2 : (∑ x, if x + t ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
          have h := Fintype.sum_equiv (Equiv.addRight t)
            (fun x => if x + t ∈ A then (1 : ℝ) else 0)
            (fun z => if z ∈ A then (1 : ℝ) else 0) (fun x => rfl)
          rw [h]
          simp [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, h2]; ring
      calc l2sq262 (fun x => P (x + t) - P x)
          = (Fintype.card G : ℝ)⁻¹ *
              (∑ x, a0 ^ 2 * ((if x ∈ A then (1 : ℝ) else 0) +
                (if x + t ∈ A then (1 : ℝ) else 0))) := by
            rw [l2sq262]
            congr 1
            exact Finset.sum_congr rfl fun x _ => hdiffnorm x
        _ = (Fintype.card G : ℝ)⁻¹ * (a0 ^ 2 * (2 * (A.card : ℝ))) := by
            rw [← Finset.mul_sum, hsumind]
        _ = 2 * a0 ^ 3 := by
            rw [ha0def]
            field_simp [hG.ne']
    have hb := hbound t htT
    rw [hl2eq] at hb
    have htarget : (1 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((A.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 = a0 ^ 3 := by
      rw [← ha0def, mul_pow, mul_pow, Real.sq_sqrt ha0nn]
      ring
    rw [htarget] at hb
    have hpos3 : (0 : ℝ) < a0 ^ 3 := by positivity
    linarith
  -- Density contradiction: `exp(-Dexp)·|G| ≤ |T| ≤ |A|`.
  have hTcardle : (T.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hTsubA
  have hBcard : ((bohrSet (∅ : Finset (AddChar G ℂ)) 0).card : ℝ) =
      (Fintype.card G : ℝ) := by
    rw [hB, Finset.card_univ]
  rw [hBcard] at hdens
  have hexple : Real.exp (-Dexp) ≤ Real.exp (-Real.log K) := by
    have hle1 : Real.exp (-Dexp) ≤ (A.card : ℝ) / (Fintype.card G : ℝ) := by
      rw [le_div_iff₀ hG]
      exact le_trans hdens hTcardle
    refine le_trans hle1 (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log hKpos, hKdef, inv_div]
  have hle2 := Real.exp_le_exp.mp hexple
  linarith

/-- **Concrete counterexample**: `G=(Fin r→ZMod 2)×(Fin r→ZMod 2)`,
`A={0}×ˢuniv`, `C0=1/4`, `eps2=1`, `K=2^r`, `r≥5`. The Sub299 budget
`2·(1/4)·log(2·2^r)+1 = ((r+1)/2)log 2+1` is `< r·log 2 = log K`, so
`L2Sampling265` fails for these parameters. -/
theorem not_l2Sampling265_product_counterexample266 (r : ℕ) (hr : 5 ≤ r) :
    ¬ L2Sampling265
      (Γ₀ := (∅ : Finset (AddChar ((Fin r → ZMod 2) × (Fin r → ZMod 2)) ℂ)))
      (ρ := 0)
      (A := (({0} : Finset (Fin r → ZMod 2)) ×ˢ Finset.univ))
      (L := (({0} : Finset (Fin r → ZMod 2)) ×ˢ Finset.univ))
      1 ((2 : ℝ) ^ r) (1 / 4)
      (2 * (1 / 4) * Real.log (2 * ((2 : ℝ) ^ r)) / (1 : ℝ) ^ 2 + 1) := by
  classical
  set A : Finset ((Fin r → ZMod 2) × (Fin r → ZMod 2)) :=
    ({0} : Finset (Fin r → ZMod 2)) ×ˢ Finset.univ with hAdef
  have hcardG : Fintype.card ((Fin r → ZMod 2) × (Fin r → ZMod 2)) =
      2 ^ r * 2 ^ r := by
    simp [Fintype.card_prod, Fintype.card_fun]
  have hcardA : A.card = 2 ^ r := by
    rw [hAdef, Finset.card_product]
    simp [Fintype.card_fun]
  have hKdef : ((2 : ℝ) ^ r) =
      (Fintype.card ((Fin r → ZMod 2) × (Fin r → ZMod 2)) : ℝ) / (A.card : ℝ) := by
    rw [hcardG, hcardA]
    push_cast
    field_simp [pow_ne_zero r (show (2 : ℝ) ≠ 0 by norm_num)]
  have hAne : A.Nonempty := ⟨(0, 0), by simp [hAdef]⟩
  have hAsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A := by
    intro x hx y hy
    rw [hAdef, Finset.mem_product] at hx hy ⊢
    refine ⟨?_, Finset.mem_univ _⟩
    have hx1 : x.1 = 0 := by
      have := hx.1; simpa using this
    have hy1 : y.1 = 0 := by
      have := hy.1; simpa using this
    simp [hx1, hy1]
  have hlt : 2 * (1 / 4) * Real.log (2 * ((2 : ℝ) ^ r)) / (1 : ℝ) ^ 2 + 1 <
      Real.log ((2 : ℝ) ^ r) := by
    have hlogK : Real.log ((2 : ℝ) ^ r) = (r : ℝ) * Real.log 2 := Real.log_pow 2 r
    have hlog2K : Real.log (2 * ((2 : ℝ) ^ r)) = ((r : ℝ) + 1) * Real.log 2 := by
      have heq : (2 : ℝ) * ((2 : ℝ) ^ r) = (2 : ℝ) ^ (r + 1) := by
        rw [pow_succ]; ring
      rw [heq, Real.log_pow]
      push_cast
      ring
    rw [hlogK, hlog2K]
    have hL : (0 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h1 : (2 : ℝ) * Real.log 2 ≤ (((r : ℝ) - 1) / 2) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hL.le
    have h2 : (1 : ℝ) < 2 * Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    nlinarith [h1, h2]
  exact not_l2Sampling265_of_subgroup266 hAne hAsub hKdef (by norm_num) rfl hlt

end Erdos787Analytic.Sub305L2Sampling
