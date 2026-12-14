import Erdos787Analytic.Sub537Km492
import Erdos787Analytic.Sub540Moment2
import Erdos787Analytic.Sub485Prodcond
import Erdos787Analytic.Sub249ReachDense
import Erdos787Analytic.Sub312Bridges
import Erdos787Analytic.Sub303SuccMin

/-!
# Sub494 — the `L²` variance budget of Sub537: exact Fourier form, sufficient
interfaces, and an interval countermodel under the Fourier/Bohr data

Scratch only: `C:\Temp\opencode\sub494_variance.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub546Variance`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub494_variance.lean` (retry once). No `sorry`.

## Setup read in-tree

* Sub537 `bad_card_le_of_variance492` (:725) / `KM492_of_variance492` (:817) /
  `kept_mass_produced_of_variance492` (:846): the hypothesis consumed is
  `Σ_{x∈X0} (rowMeanZ491 X0 (W0of X0) γ0 x - 1)² ≤ V·|X0|` with
  `V ≤ 1/(20000·(9216k²)³)`, `η = eta492 k = 1/(10000·9216k²)`.
  Note the centre is `1`, not the mean.
* Sub519: `W0of X0 = 2·X0`, `gamma0of B X0 = |W0of X0|/|B|`,
  `rowCount489 X0 W0 c = #{y∈X0 : c+y∈W0}`, `rowMean = rowCount/(|X0|·γ0)`.
* Sub540 `avg_rowMean_eq_disc493`: `𝔼_{x∈X0} rowMean(x) = discNorm442 B0 (2X0) X0 X0`
  when `γ0 = |2X0|/|B0|`.
* Sub527 `discNorm442_fourier490` = Sub446 `discNorm442_eq442`:
  `disc = (|B|/|G|) Σ_χ rel_W(χ)·conj(rel_X(χ))²` (`T=X'=X0`).
* Sub505: `Γ ⊆ Spec_{1/2}(S)` dissociated, signed-spanning `Spec_{1/2}(S)`.
* Sub508 `maxRel2S487`: out-of-span `‖rel_{2S}(ψ)‖ ≤ 1/2` for GLOBAL `2S` only.
  The piece analogue for `2X0` is not in tree (interface `PieceMaxRel494` below).
* Sub511 §4: prescribed-Bohr equidistribution (`hpoint`) is supplied by neither
  the spectral route (shrinks the Bohr set) nor LpSampling (thin set).
  Sub525 refuted pointwise `Dens490` (Sub527).

## What is proved here

* §1 (`sum_sq_sub_mean494`, `budget_of_interfaces494`, `kept_of_interfaces494`):
  exact decomposition `Σ(R-1)² = Σ(R-disc)² + |X0|(disc-1)²` (mean `= disc` by
  Sub540), so `DiscClose494` (`(disc-1)²≤V/2`) + `CovBound494`
  (`Σ(R-disc)²≤(V/2)|X0|`) are *sufficient* for the Sub537 hypothesis, hence
  for kept mass via Sub537 `kept492_of_variance492`.
* §2 (`rowMeanZ_cast_eq494`, `sum_sq_rowMeanZ_cast494`, `sum_sq_univ494`,
  `varG_univ494`): EXACT Fourier formulas.  With
  `c_ψ = β·rel_{2X0}(ψ)·conj(rel_{X0}(ψ))`, `β=|B0|/|G|`:
  `R(x) = Σ_ψ c_ψ ψ(x)` for all `x∈G`;
  `Σ_{x∈X0} R² = |X0|·Σ_{ψ,φ} c_ψ c_φ conj(rel_{X0}(ψ+φ))` (double sum — the
  Sub537 second moment, covariance kernel over `X0`);
  `Σ_{x∈G}(R(x)-β)² = |G|·Σ_{ψ≠0} β²‖rel_{2X0}(ψ)‖²‖rel_{X0}(ψ)‖²`
  (diagonal — variance over the WHOLE group centred at `β`, *not* Sub537's
  variance over `X0` centred at `1`).  The diagonal formula suggested in the
  brief is the last one; conflating them is fatal (`.md`: subgroup coset has
  diagonal mass `2/9` but `Var_{X0}=0`, `disc=1`).
* §3 (`outspan_le494`): under `PieceMaxRel494` (`ψ∉span ⇒ ‖rel_{2X0}(ψ)‖≤1/2`)
  the out-of-span diagonal mass is `≤ β²(1/4)(|G|/|X0|) = β/(4γ0)` (odd `N`).
  So `max ≤ 1/2` does NOT give the `kf^{-6}` budget; it gives scale
  `α_{B0}/γ0`, which is `Θ(1)` in compatible data (subgroup model `1/3`, `.md`).
  An `ℓ²` average-case interface is needed for the diagonal, and it is not
  necessary for `Var_{X0}`.
* §4 (`paley23_countermodel494`): finite Paley `Q⊆ZMod 23` (Sub485), `Γ=∅`:
  `Spec_{1/2}(Q)={0}`, `B0=G`, `X0=Q`, `γ0=11/23`, `R≡115/121`, `disc=115/121`,
  `Σ(R-1)²=396/14641`, refuting `DiscClose494` at `kf=1` under
  `FourierCompat494`; but `log|X0|=log 11` fails the genuine size floor for
  `kf≥3` (`paley23_not_large494`, proved).  Scaled Paley (large prime) has
  deviation `≈2/p` and satisfies the budget (`.md` numerics, Gauss sums).
* §5 (`stanley_scaling_impossible494`): Stanley scaling impossible at genuine
  scale: `α=(2/3)^m`, `log α⁻¹≤724·log kf+2961` (Sub540 sharp bound) and
  `log 2^m ≥ kf¹³/2048` contradict `kf≥2⁸⁸`.
* §6 (`interval_countermodel494`, MAIN): for every `kf≥2`, `M=4t+3`,
  `S=[0,L)⊆ZMod M` (`L=t+1`, `α∈(1/4,1/3]`), `Γ={χ₁,2χ₁}` satisfying ALL
  Sub505 conclusions for `S`, `B0=Bohr(Γ,rho488 kf)`, good shift with
  `dens=1`, `γ0=1`, `α≥1/(17Dd⁴)`, `log|X0|≥kf¹³/4096`, `|Γ|` bound — and
  every row mean `R(x)≤9/10` (parity/halving obstruction), `disc≤9/10`,
  `Σ(R-1)²≥|X0|/100 > V·|X0|`, `V=1/(20000·(9216kf²)³)`.

## Verdict

**(B) under the Fourier/Bohr data; (A) conditional on the exact interfaces.**
The budget is false under `FourierCompat494` (Sub505 basis + Bohr(Γ,rho488) +
good shift + density/size floors), refuted at genuine scale by the interval
model via `disc≤9/10`.  Sub537's route therefore cannot be discharged from
Sub505/Sub508/Sub511 Fourier data alone; the missing input must use the full
produced ℤ-structure (evens/AP-free halving-closedness), i.e. the Sub511 §4 /
Sub525 gap.  `DiscClose494+CovBound494` are proved sufficient (§1);
`CovBound494` is not refuted by interval/subgroup/Paley models — the interval
obstruction is `disc≠1`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub505Basis
open Erdos787Analytic.Sub529Dens490
open Erdos787Analytic.Sub540Moment2
open Erdos787Analytic.Sub537Km492
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub249ReachDense
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub303SuccMin
open Erdos787Analytic.Sub485Prodcond

namespace Erdos787Analytic.Sub546Variance

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Elementary helpers -/

/-- `|sin x| ≤ |x|`. -/
theorem abs_sin_le494 (x : ℝ) : |Real.sin x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := by
    intro y hy
    by_cases hy1 : y ≤ 1
    · have hsin : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.pi_gt_three])
      rw [abs_of_nonneg hsin]
      exact Real.sin_le hy
    · have h1 : |Real.sin y| ≤ 1 :=
        abs_le.mpr ⟨Real.neg_one_le_sin y, Real.sin_le_one y⟩
      linarith
  by_cases hx : (0 : ℝ) ≤ x
  · rw [abs_of_nonneg hx]
    exact key x hx
  · have hxlt : x < 0 := lt_of_not_ge hx
    have h := key (-x) (by linarith)
    have e1 : |Real.sin x| = |Real.sin (-x)| := by
      rw [Real.sin_neg, abs_neg]
    rw [e1, abs_of_neg hxlt]
    exact h

/-- Conjugation of `exp(θI)`. -/
theorem conj_exp_mul_I494 (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  have hre : (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).im = -Real.sin θ := by
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [Complex.ext_iff]
  simp only [Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, hre, him]
  exact ⟨True.intro, True.intro⟩

/-- Powers of `exp(θI)`. -/
theorem exp_pow_form494 (θ : ℝ) (n : ℕ) :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
      Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `(-ψ) a = (ψ a)⁻¹`. -/
theorem neg_char_apply494 {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) (a : G) :
    (-ψ) a = (ψ a)⁻¹ := by
  have h1 : ψ a * ((-ψ) a) = 1 := by
    rw [← AddChar.add_apply, add_neg_cancel]
    simp
  exact eq_inv_of_mul_eq_one_right h1

/-- `rel_A(-ψ) = conj (rel_A ψ)`. -/
theorem rel_neg494 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (ψ : AddChar G ℂ) :
    relCoeff264 A (-ψ) = (starRingEnd ℂ) (relCoeff264 A ψ) := by
  rw [relCoeff264_apply442 hA (-ψ), conj_relCoeff442 hA ψ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : (starRingEnd ℂ) (ψ a) = (ψ a)⁻¹ :=
    (AddChar.inv_apply_eq_conj ψ a).symm
  rw [neg_char_apply494, map_inv₀, hc, inv_inv]

/-- `M ∣ d` and `|d| < M` imply `d = 0`. -/
theorem dvd_eq_zero_of_abs_lt494 {M d : ℤ} (hM : 0 < M) (hd : M ∣ d)
    (hlt : |d| < M) : d = 0 := by
  obtain ⟨k, rfl⟩ := hd
  by_cases hk : k = 0
  · simp [hk]
  · exfalso
    have hk1 : (1 : ℤ) ≤ |k| := abs_pos.mpr hk
    rw [abs_mul, abs_of_pos hM] at hlt
    have hge : M * 1 ≤ M * |k| :=
      mul_le_mul_of_nonneg_left hk1 hM.le
    linarith

/-! ## §1. Decomposition at the mean `disc`, interfaces, sufficiency -/

/-- If `Σ_s R = |s|·m` then `Σ_s(R-a)² = Σ_s(R-m)² + |s|(m-a)²`. -/
theorem sum_sq_sub_mean494 {ι : Type*} (s : Finset ι) (R : ι → ℝ) (a m : ℝ)
    (hm : (∑ x ∈ s, R x) = (s.card : ℝ) * m) :
    (∑ x ∈ s, (R x - a) ^ 2) =
      (∑ x ∈ s, (R x - m) ^ 2) + (s.card : ℝ) * (m - a) ^ 2 := by
  have hpoint : ∀ x ∈ s, (R x - a) ^ 2 =
      (R x - m) ^ 2 + 2 * (m - a) * (R x - m) + (m - a) ^ 2 := fun x _ => by ring
  have hsumRm : (∑ x ∈ s, (R x - m)) = 0 := by
    rw [Finset.sum_sub_distrib, hm, Finset.sum_const, nsmul_eq_mul]
    simp
  calc (∑ x ∈ s, (R x - a) ^ 2)
      = ∑ x ∈ s, ((R x - m) ^ 2 + 2 * (m - a) * (R x - m) + (m - a) ^ 2) :=
        Finset.sum_congr rfl hpoint
    _ = (∑ x ∈ s, (R x - m) ^ 2) + (∑ x ∈ s, 2 * (m - a) * (R x - m)) +
          ∑ _x ∈ s, (m - a) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ x ∈ s, (R x - m) ^ 2) + (s.card : ℝ) * (m - a) ^ 2 := by
        rw [← Finset.mul_sum, hsumRm, Finset.sum_const, nsmul_eq_mul]
        simp

/-- `Σ_{x∈X0} rowMeanZ = |X0| · discNorm442` (Sub540, converted to `rowMeanZ491`). -/
theorem sum_rowMeanZ_eq_card_mul_disc494 {N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) :
    (∑ x ∈ X0, rowMeanZ491 X0 (W0of X0) γ0 x) =
      (X0.card : ℝ) * discNorm442 B0 (W0of X0) X0 X0 := by
  classical
  have hcardpos : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hterm : ∀ x : ↥X0, rowMean493 X0 γ0 x =
      rowMeanZ491 X0 (W0of X0) γ0 (x : ZMod N) := by
    intro x
    unfold rowMean493 rowMeanZ491
    rw [weightedExpect_f0kernel489 hX0 x]
  have hsum1 : (∑ x ∈ X0, rowMeanZ491 X0 (W0of X0) γ0 x) =
      ∑ x : ↥X0, rowMean493 X0 γ0 x := by
    calc (∑ x ∈ X0, rowMeanZ491 X0 (W0of X0) γ0 x)
        = ∑ x : ↥X0, rowMeanZ491 X0 (W0of X0) γ0 (x : ZMod N) :=
          (Finset.sum_coe_sort X0
            (fun z => rowMeanZ491 X0 (W0of X0) γ0 z)).symm
      _ = ∑ x : ↥X0, rowMean493 X0 γ0 x :=
          Finset.sum_congr rfl fun x _ => (hterm x).symm
  have hsum2 : (∑ x : ↥X0, rowMean493 X0 γ0 x) =
      (X0.card : ℝ) * weightedExpect uniformWeight
        (fun x : ↥X0 => rowMean493 X0 γ0 x) := by
    unfold weightedExpect uniformWeight
    rw [Fintype.card_coe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_one_div_cancel hcardpos.ne', one_mul]
  rw [hsum1, hsum2, avg_rowMean_eq_disc493 hγ0eq hγ0 hX0]

/-- Interface 1: `(disc - 1)² ≤ V/2`. -/
def DiscClose494 {N : ℕ} (B0 X0 : Finset (ZMod N)) (V : ℝ) : Prop :=
  (discNorm442 B0 (W0of X0) X0 X0 - 1) ^ 2 ≤ V / 2

/-- Interface 2: `Σ_{x∈X0} (rowMean(x) - disc)² ≤ (V/2)|X0|`. -/
def CovBound494 {N : ℕ} (B0 X0 : Finset (ZMod N)) (γ0 V : ℝ) : Prop :=
  (∑ x ∈ X0, (rowMeanZ491 X0 (W0of X0) γ0 x -
      discNorm442 B0 (W0of X0) X0 X0) ^ 2) ≤ (V / 2) * (X0.card : ℝ)

/-- Interfaces ⇒ Sub537 hypothesis `Σ(R-1)² ≤ V|X0|`. -/
theorem budget_of_interfaces494 {N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 V : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hdisc : DiscClose494 B0 X0 V) (hcov : CovBound494 B0 X0 γ0 V) :
    (∑ x ∈ X0, (rowMeanZ491 X0 (W0of X0) γ0 x - 1) ^ 2) ≤
      V * (X0.card : ℝ) := by
  have hm := sum_rowMeanZ_eq_card_mul_disc494 hγ0eq hγ0 hX0
  have hdecomp := sum_sq_sub_mean494 X0
    (fun x => rowMeanZ491 X0 (W0of X0) γ0 x) 1
    (discNorm442 B0 (W0of X0) X0 X0) hm
  unfold DiscClose494 at hdisc
  unfold CovBound494 at hcov
  have hcardnn : (0 : ℝ) ≤ (X0.card : ℝ) := Nat.cast_nonneg _
  rw [hdecomp]
  have h1 : (X0.card : ℝ) * (discNorm442 B0 (W0of X0) X0 X0 - 1) ^ 2 ≤
      (V / 2) * (X0.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hdisc hcardnn
    calc (X0.card : ℝ) * (discNorm442 B0 (W0of X0) X0 X0 - 1) ^ 2
        = (discNorm442 B0 (W0of X0) X0 X0 - 1) ^ 2 * (X0.card : ℝ) := by ring
      _ ≤ (V / 2) * (X0.card : ℝ) := h
  linarith

/-- Interfaces ⇒ kept mass (Sub537 `kept492_of_variance492`). -/
theorem kept_of_interfaces494 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {B0 X0 : Finset (ZMod N)} {γ0 V : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hdisc : DiscClose494 B0 X0 V) (hcov : CovBound494 B0 X0 γ0 V)
    (hV : V ≤ 1 / (20000 * (9216 * (k : ℝ) ^ 2) ^ 3)) :
    (1 - eta492 k) * (X0.card : ℝ) ≤
        ((kept491 (k := k) X0 (W0of X0) γ0).card : ℝ) ∧
      ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) ≤
        (eta492 k / 2) * (X0.card : ℝ) :=
  kept492_of_variance492 hk hX0 hγ0
    (budget_of_interfaces494 hγ0eq hγ0 hX0 hdisc hcov) hV

/-! ## §2. Exact Fourier formulas -/

/-- `c_ψ = β·rel_W(ψ)·conj(rel_X(ψ))`, `β=|B|/|G|`. -/
noncomputable def coeff494 {N : ℕ} [NeZero N] (B W X : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) : ℂ :=
  (((B.card : ℂ) / (N : ℂ)) * relCoeff264 W ψ *
    (starRingEnd ℂ) (relCoeff264 X ψ))

/-- Convolution numerator at a singleton (Sub446 `sum_ind442_eq442`). -/
theorem sum_ind_singleton494 {N : ℕ} [NeZero N] {W X : Finset (ZMod N)}
    (x : ZMod N) :
    (∑ y ∈ X, ind442 W (x + y)) =
      ∑ χ, fourierCoeff (ind442 W) χ * χ x * (∑ y ∈ X, χ y) := by
  have h := sum_ind442_eq442 (W := W) (X' := X) (T := {x})
  simp only [Finset.sum_singleton] at h
  exact h

/-- **Expansion** `rowMean(x) = Σ_ψ c_ψ ψ(x)` for all `x∈G` (cast form). -/
theorem rowMeanZ_cast_eq494 {N : ℕ} [NeZero N]
    {B W X : Finset (ZMod N)} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX : X.Nonempty) {γ0 : ℝ} (hγeq : γ0 = (W.card : ℝ) / (B.card : ℝ))
    (x : ZMod N) :
    ((rowMeanZ491 X W γ0 x : ℝ) : ℂ) =
      ∑ ψ, coeff494 B W X ψ * ψ x := by
  classical
  have hBc : ((B.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hWc : ((W.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hW).ne'
  have hXc : ((X.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hX).ne'
  have hNc : ((N : ℂ)) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  have hγc : ((γ0 : ℝ) : ℂ) = (W.card : ℂ) / (B.card : ℂ) := by
    rw [hγeq]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  have hrowcast : ((rowCount489 X W x : ℝ) : ℂ) =
      ∑ y ∈ X, ind442 W (x + y) := by
    have hterm : ∀ y ∈ X, ind442 W (x + y) =
        (((if x + y ∈ W then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      intro y _
      by_cases h : x + y ∈ W <;> simp [ind442, h]
    have hreal : (∑ y ∈ X, (if x + y ∈ W then (1 : ℝ) else 0)) =
        ((rowCount489 X W x : ℕ) : ℝ) := by
      unfold rowCount489
      rw [Finset.sum_boole]
    calc ((rowCount489 X W x : ℝ) : ℂ)
        = (((∑ y ∈ X, (if x + y ∈ W then (1 : ℝ) else 0)) : ℝ) : ℂ) := by
          rw [hreal]
      _ = ∑ y ∈ X, ind442 W (x + y) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun y hy => (hterm y hy).symm
  have hmean : ((rowMeanZ491 X W γ0 x : ℝ) : ℂ) =
      ((rowCount489 X W x : ℝ) : ℂ) / (((X.card : ℝ) * γ0 : ℝ) : ℂ) := by
    unfold rowMeanZ491
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hmean, hrowcast, sum_ind_singleton494 x, Finset.sum_div]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hfour : fourierCoeff (ind442 W) ψ =
      ((W.card : ℂ) / (N : ℂ)) * relCoeff264 W ψ := by
    have h := fourierCoeff_ind442 hW ψ
    rw [ZMod.card N] at h
    exact h
  rw [hfour, sum_char_eq442 hX ψ]
  have hden : (((X.card : ℝ) * γ0 : ℝ) : ℂ) =
      (X.card : ℂ) * ((W.card : ℂ) / (B.card : ℂ)) := by
    push_cast
    rw [hγc]
  rw [hden]
  unfold coeff494
  field_simp [hBc, hWc, hXc, hNc] <;> ring

/-- Disc formula (Sub446 at `T=X'=X`). -/
theorem disc_fourier494 {N : ℕ} [NeZero N] {B W X : Finset (ZMod N)}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX : X.Nonempty) :
    ((discNorm442 B W X X : ℝ) : ℂ) =
      (((B.card : ℂ) / (N : ℂ))) *
        ∑ ψ, relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 X ψ) *
          (starRingEnd ℂ) (relCoeff264 X ψ) := by
  have h := discNorm442_eq442 hB hW hX hX
  rw [ZMod.card N] at h
  exact h

/-- **Second moment over `X0` (double sum).** -/
theorem sum_sq_rowMeanZ_cast494 {N : ℕ} [NeZero N]
    {B W X : Finset (ZMod N)} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX : X.Nonempty) {γ0 : ℝ} (hγeq : γ0 = (W.card : ℝ) / (B.card : ℝ)) :
    ((∑ x ∈ X, (rowMeanZ491 X W γ0 x) ^ 2 : ℝ) : ℂ) =
      (X.card : ℂ) * ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ *
        (starRingEnd ℂ) (relCoeff264 X (ψ + φ)) := by
  classical
  rw [Complex.ofReal_sum]
  have hexp : ∀ x : ZMod N, ((rowMeanZ491 X W γ0 x : ℝ) : ℂ) ^ 2 =
      ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ * (ψ + φ) x := by
    intro x
    rw [rowMeanZ_cast_eq494 hB hW hX hγeq x, pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
    rw [AddChar.add_apply]
    ring
  calc (∑ x ∈ X, (((rowMeanZ491 X W γ0 x) ^ 2 : ℝ) : ℂ))
      = ∑ x ∈ X, ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ *
          (ψ + φ) x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_pow, hexp x]
    _ = ∑ ψ, ∑ φ, ∑ x ∈ X, coeff494 B W X ψ * coeff494 B W X φ *
          (ψ + φ) x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ψ _ => Finset.sum_comm
    _ = ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ *
          ((X.card : ℂ) *
            (starRingEnd ℂ) (relCoeff264 X (ψ + φ))) := by
        refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
        rw [← Finset.mul_sum, sum_char_eq442 hX (ψ + φ)]
    _ = (X.card : ℂ) * ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ *
          (starRingEnd ℂ) (relCoeff264 X (ψ + φ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ _ => ?_
        ring

/-- Orthogonality over `G`. -/
theorem sum_addChar_apply494 {N : ℕ} [NeZero N] (ψ φ : AddChar (ZMod N) ℂ) :
    (∑ x : ZMod N, (ψ + φ) x) = if φ = -ψ then (N : ℂ) else 0 := by
  by_cases h : φ = -ψ
  · rw [if_pos h, h, add_neg_cancel]
    simp [ZMod.card N]
  · rw [if_neg h]
    have hne : ψ + φ ≠ 0 := by
      intro h0
      apply h
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h0
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hne

/-- `c_ψ c_{-ψ} = β²‖rel_W ψ‖²‖rel_X ψ‖²` (cast form). -/
theorem coeff_mul_neg494 {N : ℕ} [NeZero N] {B W X : Finset (ZMod N)}
    (hW : W.Nonempty) (hX : X.Nonempty) (ψ : AddChar (ZMod N) ℂ) :
    coeff494 B W X ψ * coeff494 B W X (-ψ) =
      ((((B.card : ℝ) / (N : ℝ)) ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 *
        ‖relCoeff264 X ψ‖ ^ 2 : ℝ) : ℂ) := by
  have eW : relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 W ψ) =
      ((‖relCoeff264 W ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm]
  have eX : (starRingEnd ℂ) (relCoeff264 X ψ) * relCoeff264 X ψ =
      ((‖relCoeff264 X ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
  have hβ : ((B.card : ℂ) / (N : ℂ)) = (((B.card : ℝ) / (N : ℝ)) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  calc coeff494 B W X ψ * coeff494 B W X (-ψ)
      = ((((B.card : ℝ) / (N : ℝ)) : ℂ)) ^ 2 *
          (relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 W ψ)) *
          ((starRingEnd ℂ) (relCoeff264 X ψ) * relCoeff264 X ψ) := by
        unfold coeff494
        rw [rel_neg494 hW ψ, rel_neg494 hX ψ, hβ]
        simp only [Complex.conj_conj]
        ring
    _ = ((((B.card : ℝ) / (N : ℝ)) ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 *
          ‖relCoeff264 X ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [eW, eX]; push_cast; ring

/-- **Variance over `G` (diagonal).** -/
theorem sum_sq_univ494 {N : ℕ} [NeZero N]
    {B W X : Finset (ZMod N)} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX : X.Nonempty) {γ0 : ℝ} (hγeq : γ0 = (W.card : ℝ) / (B.card : ℝ)) :
    (∑ x : ZMod N, (rowMeanZ491 X W γ0 x) ^ 2) =
      (N : ℝ) * ∑ ψ, ((B.card : ℝ) / (N : ℝ)) ^ 2 *
        ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2 := by
  classical
  have hcast : (((∑ x : ZMod N, (rowMeanZ491 X W γ0 x) ^ 2) : ℝ) : ℂ) =
      (((N : ℝ) * (∑ ψ, ((B.card : ℝ) / (N : ℝ)) ^ 2 *
        ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2) : ℝ) : ℂ) := by
    have hexp : ∀ x : ZMod N, ((rowMeanZ491 X W γ0 x : ℝ) : ℂ) ^ 2 =
        ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ * (ψ + φ) x := by
      intro x
      rw [rowMeanZ_cast_eq494 hB hW hX hγeq x, pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
      rw [AddChar.add_apply]
      ring
    calc (((∑ x : ZMod N, (rowMeanZ491 X W γ0 x) ^ 2) : ℝ) : ℂ)
        = ∑ x : ZMod N, ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ *
            (ψ + φ) x := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_pow, hexp x]
      _ = ∑ ψ, ∑ φ, coeff494 B W X ψ * coeff494 B W X φ *
            (∑ x : ZMod N, (ψ + φ) x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ ψ, coeff494 B W X ψ * coeff494 B W X (-ψ) * (N : ℂ) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.sum_eq_single (-ψ)]
          · rw [sum_addChar_apply494 ψ (-ψ), if_pos rfl]
          · intro φ _ hφ
            rw [sum_addChar_apply494 ψ φ, if_neg hφ, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ (-ψ)) hmem
      _ = ∑ ψ, (((((B.card : ℝ) / (N : ℝ)) ^ 2 *
            ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2 : ℝ) : ℂ)) *
            (N : ℂ) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [coeff_mul_neg494 hW hX ψ]
      _ = (((N : ℝ) * (∑ ψ, ((B.card : ℝ) / (N : ℝ)) ^ 2 *
            ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          push_cast
          ring
  exact_mod_cast hcast

/-- Mean over `G`: `Σ_{x∈G} R(x) = |B|`. -/
theorem sum_univ494 {N : ℕ} [NeZero N]
    {B W X : Finset (ZMod N)} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX : X.Nonempty) {γ0 : ℝ} (hγeq : γ0 = (W.card : ℝ) / (B.card : ℝ)) :
    (∑ x : ZMod N, rowMeanZ491 X W γ0 x) = (B.card : ℝ) := by
  classical
  have hNc : ((N : ℂ)) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  have hcast : ((∑ x : ZMod N, rowMeanZ491 X W γ0 x : ℝ) : ℂ) =
      ((B.card : ℝ) : ℂ) := by
    calc ((∑ x : ZMod N, rowMeanZ491 X W γ0 x : ℝ) : ℂ)
        = ∑ x : ZMod N, ∑ ψ, coeff494 B W X ψ * ψ x := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun x _ =>
            rowMeanZ_cast_eq494 hB hW hX hγeq x
      _ = ∑ ψ, coeff494 B W X ψ * (∑ x : ZMod N, ψ x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.mul_sum]
      _ = coeff494 B W X 0 * (N : ℂ) := by
          rw [Finset.sum_eq_single (0 : AddChar (ZMod N) ℂ)]
          · have hsum0 : (∑ x : ZMod N, (0 : AddChar (ZMod N) ℂ) x) = (N : ℂ) := by
              simp [ZMod.card N]
            rw [hsum0]
          · intro ψ _ hψ
            have h0 : (∑ x : ZMod N, ψ x) = 0 :=
              AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
            rw [h0, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ (0 : AddChar (ZMod N) ℂ)) hmem
      _ = ((B.card : ℝ) : ℂ) := by
          unfold coeff494
          rw [relCoeff264_zero hW, relCoeff264_zero hX]
          simp only [map_one, mul_one]
          push_cast
          field_simp [hNc]
  exact_mod_cast hcast

/-- **Centred variance over `G` (diagonal, `ψ≠0`).** -/
theorem varG_univ494 {N : ℕ} [NeZero N]
    {B W X : Finset (ZMod N)} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX : X.Nonempty) {γ0 : ℝ} (hγeq : γ0 = (W.card : ℝ) / (B.card : ℝ)) :
    (∑ x : ZMod N, (rowMeanZ491 X W γ0 x - (B.card : ℝ) / (N : ℝ)) ^ 2) =
      (N : ℝ) * ∑ ψ ∈ Finset.univ.erase (0 : AddChar (ZMod N) ℂ),
        ((B.card : ℝ) / (N : ℝ)) ^ 2 *
          ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcentred : (∑ x : ZMod N,
        (rowMeanZ491 X W γ0 x - (B.card : ℝ) / (N : ℝ)) ^ 2) =
      (∑ x : ZMod N, (rowMeanZ491 X W γ0 x) ^ 2) -
        (N : ℝ) * ((B.card : ℝ) / (N : ℝ)) ^ 2 := by
    have hexp : ∀ x : ZMod N, (rowMeanZ491 X W γ0 x - (B.card : ℝ) / (N : ℝ)) ^ 2 =
        (rowMeanZ491 X W γ0 x) ^ 2 -
          2 * ((B.card : ℝ) / (N : ℝ)) * rowMeanZ491 X W γ0 x +
          ((B.card : ℝ) / (N : ℝ)) ^ 2 := fun x => by ring
    calc (∑ x : ZMod N, (rowMeanZ491 X W γ0 x - (B.card : ℝ) / (N : ℝ)) ^ 2)
        = ∑ x : ZMod N, ((rowMeanZ491 X W γ0 x) ^ 2 -
            2 * ((B.card : ℝ) / (N : ℝ)) * rowMeanZ491 X W γ0 x +
            ((B.card : ℝ) / (N : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun x _ => hexp x
      _ = (∑ x : ZMod N, (rowMeanZ491 X W γ0 x) ^ 2) -
            2 * ((B.card : ℝ) / (N : ℝ)) *
              (∑ x : ZMod N, rowMeanZ491 X W γ0 x) +
            (N : ℝ) * ((B.card : ℝ) / (N : ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card N,
            nsmul_eq_mul]
      _ = (∑ x : ZMod N, (rowMeanZ491 X W γ0 x) ^ 2) -
            (N : ℝ) * ((B.card : ℝ) / (N : ℝ)) ^ 2 := by
          rw [sum_univ494 hB hW hX hγeq]; field_simp [hNpos.ne'] <;> ring
  rw [hcentred, sum_sq_univ494 hB hW hX hγeq]
  have h0mem : (0 : AddChar (ZMod N) ℂ) ∈ Finset.univ := Finset.mem_univ _
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun ψ => ((B.card : ℝ) / (N : ℝ)) ^ 2 *
      ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2) h0mem
  have hterm0 : ((B.card : ℝ) / (N : ℝ)) ^ 2 *
      ‖relCoeff264 W (0 : AddChar (ZMod N) ℂ)‖ ^ 2 *
      ‖relCoeff264 X (0 : AddChar (ZMod N) ℂ)‖ ^ 2 =
      ((B.card : ℝ) / (N : ℝ)) ^ 2 := by
    rw [relCoeff264_zero hW, relCoeff264_zero hX]
    simp
  rw [hterm0] at hsplit
  have hN : (N : ℝ) * (∑ ψ, ((B.card : ℝ) / (N : ℝ)) ^ 2 *
        ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2) =
      (N : ℝ) * (((B.card : ℝ) / (N : ℝ)) ^ 2 +
        ∑ ψ ∈ Finset.univ.erase (0 : AddChar (ZMod N) ℂ),
          ((B.card : ℝ) / (N : ℝ)) ^ 2 *
            ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2) := by
    rw [← hsplit]
  linarith [hN]

/-! ## §3. Piece max-relative interface and out-of-span diagonal bound -/

/-- Piece max-relative interface (piece analogue of Sub508 `maxRel2S487`). -/
def PieceMaxRel494 {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    (W : Finset (ZMod N)) : Prop :=
  ∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars486 Γ → ‖relCoeff264 W ψ‖ ≤ 1 / 2

/-- Out-of-span diagonal mass `≤ β²(1/4)(|G|/|X|)` under `PieceMaxRel494`. -/
theorem outspan_le494 {N : ℕ} [NeZero N]
    {B W X : Finset (ZMod N)} {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hX : X.Nonempty) (hpiece : PieceMaxRel494 Γ W) :
    (∑ ψ ∈ (spanChars486 Γ)ᶜ, ((B.card : ℝ) / (N : ℝ)) ^ 2 *
        ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2) ≤
      (((B.card : ℝ) / (N : ℝ)) ^ 2 / 4) * ((N : ℝ) / (X.card : ℝ)) := by
  classical
  have hterm : ∀ ψ ∈ (spanChars486 Γ)ᶜ,
      ((B.card : ℝ) / (N : ℝ)) ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 *
        ‖relCoeff264 X ψ‖ ^ 2 ≤
      (((B.card : ℝ) / (N : ℝ)) ^ 2 / 4) * ‖relCoeff264 X ψ‖ ^ 2 := by
    intro ψ hψ
    have hψout : ψ ∉ spanChars486 Γ := Finset.mem_compl.mp hψ
    have hW2 : ‖relCoeff264 W ψ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpiece ψ hψout) 2
    have hnn : (0 : ℝ) ≤ ‖relCoeff264 X ψ‖ ^ 2 := sq_nonneg _
    have hβnn : (0 : ℝ) ≤ ((B.card : ℝ) / (N : ℝ)) ^ 2 := by positivity
    calc ((B.card : ℝ) / (N : ℝ)) ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 *
          ‖relCoeff264 X ψ‖ ^ 2
        ≤ ((B.card : ℝ) / (N : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 *
            ‖relCoeff264 X ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hW2 hβnn) hnn
      _ = (((B.card : ℝ) / (N : ℝ)) ^ 2 / 4) * ‖relCoeff264 X ψ‖ ^ 2 := by
          ring
  calc (∑ ψ ∈ (spanChars486 Γ)ᶜ, ((B.card : ℝ) / (N : ℝ)) ^ 2 *
          ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X ψ‖ ^ 2)
      ≤ ∑ ψ ∈ (spanChars486 Γ)ᶜ,
          (((B.card : ℝ) / (N : ℝ)) ^ 2 / 4) * ‖relCoeff264 X ψ‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (((B.card : ℝ) / (N : ℝ)) ^ 2 / 4) *
          ∑ ψ ∈ (spanChars486 Γ)ᶜ, ‖relCoeff264 X ψ‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (((B.card : ℝ) / (N : ℝ)) ^ 2 / 4) *
          ∑ ψ, ‖relCoeff264 X ψ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun ψ _ _ => sq_nonneg _)
    _ = (((B.card : ℝ) / (N : ℝ)) ^ 2 / 4) * ((N : ℝ) / (X.card : ℝ)) := by
        rw [sum_relCoeff_sq442 hX, ZMod.card N]

/-! ## §4. Fourier-compatible package; Paley23 finite model -/

/-- Fourier-compatible data available to the Fourier route. -/
def FourierCompat494 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (Γ : Finset (AddChar (ZMod N) ℂ)) (B0 : Finset (ZMod N)) (x0 : ZMod N) :
    Prop :=
  DissociatedSet Γ ∧ Γ ⊆ spec486 S ∧
    (∀ χ ∈ spec486 S, SignedSum Γ χ) ∧
    ((Γ.card : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000) ∧
    B0 = bohrSet Γ (rho488 kf) ∧
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ alpha488 S) ∧
    alpha488 S / 2 ≤ dens488 S B0 x0 ∧
    ((kf : ℝ) ^ 13 / 4096 ≤
      Real.log (((piece488 S B0 x0).card : ℝ)))

/-- `Spec_{1/2}(Q) = {0}` for Paley `Q⊆ZMod 23`. -/
theorem spec_paley23_494 : spec486 QR23_482 = {0} := by
  classical
  ext χ
  rw [mem_spec486, Finset.mem_singleton]
  constructor
  · intro hχ
    by_contra hne
    have hnorm : (1 / 2 : ℝ) ≤ ‖relCoeff264 QR23_482 χ‖ := hχ
    have hsq := relQR23_482_norm_sq hne
    have hge : (1 / 4 : ℝ) ≤ ‖relCoeff264 QR23_482 χ‖ ^ 2 := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ ‖relCoeff264 QR23_482 χ‖ ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hnorm 2
    rw [hsq] at hge
    norm_num at hge
  · intro hχ
    subst hχ
    have h0 : ‖relCoeff264 QR23_482 (0 : AddChar (ZMod 23) ℂ)‖ = 1 := by
      rw [relCoeff264_zero QR23_482_nonempty]
      simp
    have hge : (1 / 2 : ℝ) ≤ ‖relCoeff264 QR23_482 (0 : AddChar (ZMod 23) ℂ)‖ := by
      rw [h0]; norm_num
    exact hge

/-- Paley row counts constantly `5`. -/
theorem rowCount_paley23_494 (x : ZMod 23) (hx : x ∈ QR23_482) :
    rowCount489 QR23_482 (W0of QR23_482) x = 5 := by
  have h : ∀ y ∈ QR23_482, rowCount489 QR23_482 (W0of QR23_482) y = 5 := by
    decide
  exact h x hx

/-- **Paley23 countermodel at `kf=1`** under `FourierCompat494`. -/
theorem paley23_countermodel494 :
    FourierCompat494 (kf := 1) QR23_482 ∅
        (bohrSet ∅ (rho488 1)) 0 ∧
      gamma0of (bohrSet ∅ (rho488 1)) QR23_482 = 11 / 23 ∧
      (∀ x ∈ QR23_482,
        rowMeanZ491 QR23_482 (W0of QR23_482)
          (gamma0of (bohrSet ∅ (rho488 1)) QR23_482) x = 115 / 121) ∧
      discNorm442 (bohrSet ∅ (rho488 1)) (W0of QR23_482) QR23_482 QR23_482 =
        115 / 121 ∧
      (∑ x ∈ QR23_482,
        (rowMeanZ491 QR23_482 (W0of QR23_482)
          (gamma0of (bohrSet ∅ (rho488 1)) QR23_482) x - 1) ^ 2) =
        396 / 14641 ∧
      ¬ ((∑ x ∈ QR23_482,
          (rowMeanZ491 QR23_482 (W0of QR23_482)
            (gamma0of (bohrSet ∅ (rho488 1)) QR23_482) x - 1) ^ 2) ≤
        (1 / (20000 * (9216 * ((1 : ℕ) : ℝ) ^ 2) ^ 3)) *
          (QR23_482.card : ℝ)) := by
  classical
  have hodd23 : Odd 23 := ⟨11, by norm_num⟩
  have hbohr : bohrSet (∅ : Finset (AddChar (ZMod 23) ℂ)) (rho488 1) =
      Finset.univ := by
    ext z
    simp [mem_bohrSet]
  have hγ : gamma0of (bohrSet ∅ (rho488 1)) QR23_482 = 11 / 23 := by
    rw [hbohr]
    unfold gamma0of
    rw [W0of_card489 hodd23 QR23_482, card_QR23_482, Finset.card_univ,
      ZMod.card 23]
    norm_num
  have hpiece : piece488 QR23_482 (bohrSet ∅ (rho488 1)) 0 = QR23_482 := by
    rw [hbohr]
    unfold piece488
    simp
  have hα : alpha488 QR23_482 = 11 / 23 := by
    unfold alpha488
    rw [card_QR23_482]
    norm_num
  have hR : ∀ x ∈ QR23_482,
      rowMeanZ491 QR23_482 (W0of QR23_482)
        (gamma0of (bohrSet ∅ (rho488 1)) QR23_482) x = 115 / 121 := by
    intro x hx
    unfold rowMeanZ491
    rw [rowCount_paley23_494 x hx, hγ, card_QR23_482]
    norm_num
  have hsum : (∑ x ∈ QR23_482,
        rowMeanZ491 QR23_482 (W0of QR23_482)
          (gamma0of (bohrSet ∅ (rho488 1)) QR23_482) x) =
      11 * (115 / 121) := by
    rw [Finset.sum_congr rfl (fun x hx => hR x hx), Finset.sum_const,
      card_QR23_482, nsmul_eq_mul]
    norm_num
  have hdisc : discNorm442 (bohrSet ∅ (rho488 1)) (W0of QR23_482)
      QR23_482 QR23_482 = 115 / 121 := by
    have hm := sum_rowMeanZ_eq_card_mul_disc494
      (B0 := bohrSet ∅ (rho488 1)) (X0 := QR23_482)
      (γ0 := gamma0of (bohrSet ∅ (rho488 1)) QR23_482) rfl
      (by rw [hγ]; norm_num) QR23_482_nonempty
    rw [hsum, card_QR23_482] at hm
    push_cast at hm
    linarith
  have hsum2 : (∑ x ∈ QR23_482,
        (rowMeanZ491 QR23_482 (W0of QR23_482)
          (gamma0of (bohrSet ∅ (rho488 1)) QR23_482) x - 1) ^ 2) =
      396 / 14641 := by
    calc (∑ x ∈ QR23_482,
          (rowMeanZ491 QR23_482 (W0of QR23_482)
            (gamma0of (bohrSet ∅ (rho488 1)) QR23_482) x - 1) ^ 2)
        = ∑ _x ∈ QR23_482, ((115 / 121 : ℝ) - 1) ^ 2 :=
          Finset.sum_congr rfl fun x hx => by rw [hR x hx]
      _ = 396 / 14641 := by
          rw [Finset.sum_const, card_QR23_482, nsmul_eq_mul]
          norm_num
  refine ⟨?_, hγ, hR, hdisc, hsum2, ?_⟩
  · refine ⟨?_, Finset.empty_subset _, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · intro S hS T hT _
      have hS' : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hS)
      have hT' : T = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hT)
      rw [hS', hT']
    · intro χ hχ
      rw [spec_paley23_494] at hχ
      have hχ0 : χ = 0 := Finset.mem_singleton.mp hχ
      subst hχ0
      exact ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, by simp, by simp⟩
    · simp only [Finset.card_empty, Nat.cast_zero, Nat.cast_one, Real.log_one]
      norm_num
    · have hDd : (1 : ℝ) ≤ Sub69MdblBound.Dd 1 :=
        Sub69MdblBound.one_le_Dd (by norm_num)
      have h17 : (17 : ℝ) ≤ 17 * (Sub69MdblBound.Dd 1) ^ 4 := by
        calc (17 : ℝ) = 17 * 1 := by norm_num
          _ ≤ 17 * (Sub69MdblBound.Dd 1) ^ 4 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hDd) (by norm_num)
      have hle1 : 1 / (17 * (Sub69MdblBound.Dd 1) ^ 4) ≤ 1 / 17 :=
        one_div_le_one_div_of_le (by norm_num) h17
      rw [hα]
      refine le_trans hle1 (by norm_num)
    · have hdens23 : dens488 QR23_482 (bohrSet ∅ (rho488 1)) 0 = 11 / 23 := by
        unfold dens488
        rw [hpiece, hbohr, card_QR23_482, Finset.card_univ, ZMod.card 23]
        norm_num
      rw [hdens23, hα]
      norm_num
    · rw [hpiece, card_QR23_482]
      have h1lead : (1 : ℝ) ≤ Real.log 11 := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 11 :=
              Real.log_le_log (Real.exp_pos 1)
                (le_trans Real.exp_one_lt_three.le (by norm_num))
      simp only [Nat.cast_ofNat, Nat.cast_one, one_pow]
      norm_num
      linarith
  · intro hle
    rw [hsum2, card_QR23_482] at hle
    norm_num at hle

/-- Paley23 fails genuine size for `kf≥3`. -/
theorem paley23_not_large494 {kf : ℕ} (hkf : 3 ≤ kf) :
    ¬ ((kf : ℝ) ^ 13 / 4096 ≤ Real.log (11 : ℝ)) := by
  have hkfR : (3 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hpow : (3 : ℝ) ^ 13 ≤ (kf : ℝ) ^ 13 :=
    pow_le_pow_left₀ (by norm_num) hkfR 13
  have hlog11 : Real.log (11 : ℝ) ≤ 3 := by
    have hexp3 : (11 : ℝ) ≤ Real.exp 3 := by
      have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
      have h2 : (2.7182818283 : ℝ) * 2.7182818283 ≤
          Real.exp 1 * Real.exp 1 :=
        mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le
      have h4 : ((2.7182818283 : ℝ) * 2.7182818283) * 2.7182818283 ≤
          (Real.exp 1 * Real.exp 1) * Real.exp 1 :=
        mul_le_mul h2 he1 (by norm_num)
          (mul_nonneg (Real.exp_pos 1).le (Real.exp_pos 1).le)
      have e3 : Real.exp (3 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      rw [e3]
      norm_num at h4
      linarith [h4]
    calc Real.log (11 : ℝ) ≤ Real.log (Real.exp 3) :=
          Real.log_le_log (by norm_num) hexp3
      _ = 3 := Real.log_exp 3
  intro hle
  norm_num at hpow
  linarith

/-! ## §5. Stanley scaling impossibility -/

/-- `log (3/2) ≥ 1/3`. -/
theorem log_three_half_ge494 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    by_contra h
    push_neg at h
    have hcube : ((3 / 2 : ℝ)) ^ 3 < (Real.exp (1 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    have e3 : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [e3] at hcube
    have hlt := Real.exp_one_lt_d9
    norm_num at hcube ⊢
    linarith
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact hexp13

/-- Stanley density/size cannot satisfy produced floors at `kf≥2⁸⁸`. -/
theorem stanley_scaling_impossible494 {kf m : ℕ}
    (hkf88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ))
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ ((2 : ℝ) / 3) ^ m)
    (hlogcard : (kf : ℝ) ^ 13 / 2048 ≤ Real.log (((2 ^ m : ℕ)) : ℝ)) : False := by
  have hkfR : (0 : ℝ) < (kf : ℝ) :=
    lt_of_lt_of_le (by positivity) hkf88
  have hkf1R : (1 : ℝ) ≤ (kf : ℝ) :=
    le_trans (by
      calc (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
        _ ≤ (2 : ℝ) ^ 88 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hkf88
  have hk1 : 1 ≤ kf := by exact_mod_cast hkf1R
  set α : ℝ := ((2 : ℝ) / 3) ^ m with hαdef
  have hαpos : 0 < α := by rw [hαdef]; positivity
  have hlogα := log_inv_alpha_le_sharp493 hk1 hαpos hαlow
  have hαinv : α⁻¹ = ((3 : ℝ) / 2) ^ m := by
    rw [hαdef, ← inv_pow]
    congr 1
    norm_num
  have hlogαinv_eq : Real.log α⁻¹ = (m : ℝ) * Real.log (3 / 2) := by
    rw [hαinv, Real.log_pow]
  have hlog2m : Real.log (((2 ^ m : ℕ)) : ℝ) = (m : ℝ) * Real.log 2 := by
    have hcast : (((2 ^ m : ℕ)) : ℝ) = (2 : ℝ) ^ m := by push_cast; ring
    rw [hcast, Real.log_pow]
  rw [hlog2m] at hlogcard
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := Sub447Scales.log_two_le_one442
  have hmge : (kf : ℝ) ^ 13 / 2048 ≤ (m : ℝ) := by
    have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hle : (m : ℝ) * Real.log 2 ≤ (m : ℝ) :=
      mul_le_of_le_one_right hnn hlog2le
    linarith
  have hlogkf : Real.log (kf : ℝ) ≤ (kf : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hkfR
    linarith
  have hkf2961 : (2961 : ℝ) ≤ (kf : ℝ) := by
    refine le_trans ?_ hkf88
    norm_num
  have hmle : (m : ℝ) ≤ 2175 * (kf : ℝ) := by
    have h13 : (m : ℝ) / 3 ≤ Real.log α⁻¹ := by
      rw [hlogαinv_eq]
      have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have h := mul_le_mul_of_nonneg_left log_three_half_ge494 hnn
      linarith [h]
    linarith [hlogα, hlogkf, hkf2961, h13]
  have hpow12 : (kf : ℝ) ^ 13 / 2048 ≤ (kf : ℝ) * 2175 := by
    calc (kf : ℝ) ^ 13 / 2048 ≤ (m : ℝ) := hmge
      _ ≤ 2175 * (kf : ℝ) := hmle
      _ = (kf : ℝ) * 2175 := by ring
  have hkf13 : (kf : ℝ) ^ 13 = (kf : ℝ) ^ 12 * (kf : ℝ) := by
    rw [show (13 : ℕ) = 12 + 1 by norm_num, pow_succ]
  have hkle : (kf : ℝ) ^ 12 ≤ 4454400 := by
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2048)).mp hpow12
    rw [hkf13] at h
    have h2 : (kf : ℝ) ^ 12 * (kf : ℝ) ≤ 4454400 * (kf : ℝ) := by
      calc (kf : ℝ) ^ 12 * (kf : ℝ) ≤ (kf : ℝ) * 2175 * 2048 := h
        _ = 4454400 * (kf : ℝ) := by ring
    exact le_of_mul_le_mul_right h2 hkfR
  have hkf12ge : (kf : ℝ) ≤ (kf : ℝ) ^ 12 := by
    calc (kf : ℝ) = (kf : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (kf : ℝ) ^ 12 := pow_le_pow_right₀ hkf1R (by norm_num)
  have hgt : (4454400 : ℝ) < (kf : ℝ) := by
    refine lt_of_lt_of_le ?_ hkf88
    norm_num
  linarith

/-! ## §6. Interval countermodel helpers -/

/-- Characters of `ZMod M` as multiples of `stdAddChar`. -/
theorem eq_nsmul_stdAddChar494 {M : ℕ} [NeZero M] (χ : AddChar (ZMod M) ℂ) :
    χ = (freq265 χ) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
  ext t
  have hχ1t : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) t =
      (zeta265 M) ^ (ZMod.val t) := by
    have hcast : (((ZMod.val t : ℤ)) : ZMod M) = t := by
      rw [Int.cast_natCast, ZMod.natCast_val]
      exact ZMod.cast_id M t
    have h := ZMod.stdAddChar_coe (N := M) ((ZMod.val t : ℕ) : ℤ)
    rw [hcast] at h
    have hzpow : (zeta265 M) ^ (ZMod.val t) =
        Complex.exp (2 * Real.pi * Complex.I * (((ZMod.val t : ℕ) : ℤ) : ℂ) /
          (M : ℂ)) := by
      unfold zeta265
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h, hzpow]
  calc χ t = (χ 1) ^ (ZMod.val t) := char_apply_eq_pow χ t
    _ = ((zeta265 M) ^ (freq265 χ)) ^ (ZMod.val t) := by
        rw [char_one_eq_zeta_pow]
    _ = ((zeta265 M) ^ (ZMod.val t)) ^ (freq265 χ) := by
        rw [← pow_mul, mul_comm, pow_mul]
    _ = ((freq265 χ) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)) t := by
        rw [addChar_nsmul_apply267, hχ1t]

/-- Norm of `(j•χ₁)(b·1) - 1`. -/
theorem norm_nsmul_stdAddChar_sub_one494 {M : ℕ} [NeZero M] (j : ℕ) (b : ℤ) :
    ‖((j • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)) ((b : ZMod M))) - 1‖ =
      2 * |Real.sin (Real.pi * (j : ℝ) * (b : ℝ) / (M : ℝ))| := by
  have hχ1 : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ((b : ZMod M)) =
      Complex.exp ((((2 * Real.pi * (b : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
    have h := ZMod.stdAddChar_coe (N := M) b
    rw [h]
    congr 1
    push_cast
    ring
  rw [addChar_nsmul_apply267, hχ1, exp_pow_form494, norm_exp_sub_one249]
  have harg : ((j : ℝ) * (2 * Real.pi * (b : ℝ) / (M : ℝ))) / 2 =
      Real.pi * (j : ℝ) * (b : ℝ) / (M : ℝ) := by ring
  rw [harg]

/-- Signed representative. -/
theorem exists_signed_rep494 {M : ℕ} [NeZero M] (z : ZMod M) :
    ∃ b : ℤ, ((b : ZMod M) = z) ∧ (|b| : ℝ) ≤ (M : ℝ) / 2 := by
  have hMpos : 0 < M := NeZero.pos M
  have hcast : (((ZMod.val z : ℤ)) : ZMod M) = z := by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ZMod.cast_id M z
  by_cases h : 2 * ZMod.val z ≤ M
  · refine ⟨(ZMod.val z : ℤ), hcast, ?_⟩
    have hnnR : (0 : ℝ) ≤ (((ZMod.val z : ℤ)) : ℝ) := by
      exact_mod_cast Int.natCast_nonneg (ZMod.val z)
    rw [abs_of_nonneg hnnR]
    have h' : ((2 * ZMod.val z : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hvR : (((ZMod.val z : ℤ)) : ℝ) = (ZMod.val z : ℝ) := by push_cast; ring
    rw [hvR]
    linarith
  · refine ⟨(ZMod.val z : ℤ) - (M : ℤ), ?_, ?_⟩
    · have eM : (((M : ℤ)) : ZMod M) = 0 := by
        rw [Int.cast_natCast, ZMod.natCast_self]
      push_cast only [Int.cast_sub]
      rw [eM, sub_zero]
      exact hcast
    · have hvlt : ZMod.val z < M := ZMod.val_lt z
      have h' : (M : ℝ) < 2 * (ZMod.val z : ℝ) := by
        have hh : M < 2 * ZMod.val z := by omega
        exact_mod_cast hh
      have hcastsub : ((((ZMod.val z : ℤ) - (M : ℤ)) : ℤ) : ℝ) =
          (ZMod.val z : ℝ) - (M : ℝ) := by
        push_cast; ring
      have hnnR : ((((ZMod.val z : ℤ) - (M : ℤ)) : ℤ) : ℝ) ≤ 0 := by
        rw [hcastsub]
        have hvltR : (ZMod.val z : ℝ) ≤ (M : ℝ) := by exact_mod_cast hvlt.le
        linarith [hvltR]
      rw [abs_of_nonpos hnnR, hcastsub]
      linarith [h']

/-- `|sin(πb/M)| = sin(π|b|/M)` for `|b|≤M/2`. -/
theorem abs_sin_pi_div494 {M : ℕ} (hM : 0 < M) {b : ℤ}
    (hb : (|b| : ℝ) ≤ (M : ℝ) / 2) :
    |Real.sin (Real.pi * (b : ℝ) / (M : ℝ))| =
      Real.sin (Real.pi * (|b| : ℝ) / (M : ℝ)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hnn : 0 ≤ Real.sin (Real.pi * (|b| : ℝ) / (M : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_le_iff₀ hMR]
    have h := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    nlinarith [h, Real.pi_pos]
  by_cases hb0 : (0 : ℤ) ≤ b
  · have hb0R : (0 : ℝ) ≤ ((b : ℤ) : ℝ) := by exact_mod_cast hb0
    have habs : (|b| : ℝ) = (b : ℝ) := abs_of_nonneg hb0R
    have hnn2 : (0 : ℝ) ≤ Real.sin (Real.pi * (b : ℝ) / (M : ℝ)) := by
      rw [← habs]
      exact hnn
    rw [habs, abs_of_nonneg hnn2]
  · have hbneg : b ≤ 0 := le_of_not_ge hb0
    have hbnegR : ((b : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hbneg
    have habsneg : |(b : ℝ)| = -(b : ℝ) := abs_of_nonpos hbnegR
    have h1 : Real.pi * (|b| : ℝ) / (M : ℝ) = -(Real.pi * (b : ℝ) / (M : ℝ)) := by
      rw [habsneg]
      ring
    have hsinneg : Real.sin (Real.pi * (|b| : ℝ) / (M : ℝ)) =
        -Real.sin (Real.pi * (b : ℝ) / (M : ℝ)) := by
      rw [h1, Real.sin_neg]
    rw [h1, Real.sin_neg]
    exact abs_of_nonpos (by linarith [hnn, hsinneg])

/-- Injectivity of `i ↦ i•χ₁` for `i≤3`, `M≥7`. -/
theorem nsmul_stdAddChar_inj494 {M : ℕ} [NeZero M] (hM : 7 ≤ M)
    {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
    (h : i • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) =
      j • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → b ≤ 3 →
      a • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ≠
        b • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
    intro a b hab hb2 heq
    have h0 : (b - a) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) = 0 := by
      have e : (b - a) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
            a • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) =
          b • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
        rw [← add_nsmul, Nat.sub_add_cancel hab.le]
      rw [heq] at e
      exact add_right_cancel
        (a := (b - a) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))
        (b := a • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)) (c := 0) (by simpa using e)
    have hdvd : addOrderOf (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ∣ (b - a) :=
      (addOrderOf_dvd_iff_nsmul_eq_zero).mpr h0
    rw [addOrderOf_stdAddChar267] at hdvd
    have hle : M ≤ b - a := Nat.le_of_dvd (by omega) hdvd
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key hlt hj h
  · exact key hlt hi h.symm

/-- Dirichlet norm for interval `S=[0,L)`. -/
theorem norm_rel_interval494 {M L : ℕ} [NeZero M] (hL0 : 0 < L) (hLM : L ≤ M)
    {k : ℕ} (hk0 : 0 < k) (hkM : k < M) :
    ‖relCoeff264 ((Finset.range L).image (fun j : ℕ => ((j : ZMod M))))
      (k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))‖ =
      |Real.sin (Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ))| /
        ((L : ℝ) * Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) := by
  classical
  set S : Finset (ZMod M) :=
    (Finset.range L).image (fun j : ℕ => ((j : ZMod M))) with hSdef
  have hMpos : 0 < M := NeZero.pos M
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
  have hinj : Set.InjOn (fun j : ℕ => ((j : ZMod M))) ↑(Finset.range L) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hva : ZMod.val ((a : ZMod M)) = a :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hLM)
    have hvb : ZMod.val ((b : ZMod M)) = b :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le hb hLM)
    have hvv : ZMod.val ((a : ZMod M)) = ZMod.val ((b : ZMod M)) :=
      congrArg ZMod.val hab
    omega
  have hcardS : S.card = L := by
    rw [hSdef, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcardS]; exact hL0)
  have hχ1expform : ∀ j : ℕ,
      (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ((j : ZMod M)) =
        Complex.exp ((((2 * Real.pi * (j : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          Complex.I) := by
    intro j
    have hcast : (((j : ℤ)) : ZMod M) = ((j : ZMod M)) := by norm_cast
    have h := ZMod.stdAddChar_coe (N := M) ((j : ℕ) : ℤ)
    rw [hcast] at h
    rw [h]
    congr 1
    push_cast
    ring
  set z : ℂ := Complex.exp (((-2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ) *
    Complex.I) with hzdef
  have hzpow : ∀ j : ℕ,
      (starRingEnd ℂ) (((k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)))
        ((j : ZMod M))) = z ^ j := by
    intro j
    have hval : ((k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))) ((j : ZMod M)) =
        Complex.exp ((((2 * Real.pi * (k : ℝ) * (j : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          Complex.I) := by
      rw [addChar_nsmul_apply267, hχ1expform j, exp_pow_form494]
      have harg : (k : ℝ) * (2 * Real.pi * (j : ℝ) / (M : ℝ)) =
          2 * Real.pi * (k : ℝ) * (j : ℝ) / (M : ℝ) := by ring
      rw [harg]
    rw [hval, conj_exp_mul_I494, hzdef, exp_pow_form494]
    have harg2 : (j : ℝ) * (-2 * Real.pi * (k : ℝ) / (M : ℝ)) =
        -(2 * Real.pi * (k : ℝ) * (j : ℝ) / (M : ℝ)) := by ring
    rw [harg2]
  have hz1 : z ≠ 1 := by
    intro hz
    have hζkexp : (zeta265 M) ^ k =
        Complex.exp ((((2 * Real.pi * (k : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          Complex.I) := by
      have hζform : zeta265 M =
          Complex.exp ((((2 * Real.pi / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        unfold zeta265
        congr 1
        push_cast
        ring
      rw [hζform, exp_pow_form494]
      have harg : (k : ℝ) * (2 * Real.pi / (M : ℝ)) =
          2 * Real.pi * (k : ℝ) / (M : ℝ) := by ring
      rw [harg]
    have hz2 : z = ((zeta265 M) ^ k)⁻¹ := by
      rw [hzdef, hζkexp, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    have hζk : (zeta265 M) ^ k = 1 := by
      have h1 : ((zeta265 M) ^ k)⁻¹ = 1 := by rw [← hz2]; exact hz
      exact inv_eq_one.mp h1
    have hdvd : M ∣ k := ((zeta265_prim M).pow_eq_one_iff_dvd k).mp hζk
    have hle : M ≤ k := Nat.le_of_dvd hk0 hdvd
    omega
  have hsum : (∑ s ∈ S,
        (starRingEnd ℂ) (((k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))) s)) =
      (z ^ L - 1) / (z - 1) := by
    calc (∑ s ∈ S,
          (starRingEnd ℂ) (((k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))) s))
        = ∑ j ∈ Finset.range L,
            (starRingEnd ℂ) (((k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)))
              ((j : ZMod M))) := by
          rw [hSdef, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ = ∑ j ∈ Finset.range L, z ^ j :=
          Finset.sum_congr rfl fun j _ => hzpow j
      _ = (z ^ L - 1) / (z - 1) := geom_sum_eq hz1 L
  have hsinpos : (0 : ℝ) < Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hMR]
      have hkR : (k : ℝ) < (M : ℝ) := by exact_mod_cast hkM
      have hpos : (0 : ℝ) < Real.pi * ((M : ℝ) - (k : ℝ)) :=
        mul_pos Real.pi_pos (sub_pos.mpr hkR)
      linarith [hpos]
  have hnormzL : ‖z ^ L - 1‖ =
      2 * |Real.sin (Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ))| := by
    have e : z ^ L = Complex.exp
        (((-2 * Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hzdef, exp_pow_form494]
      have harg : (L : ℝ) * (-2 * Real.pi * (k : ℝ) / (M : ℝ)) =
          -2 * Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ) := by ring
      rw [harg]
    rw [e, norm_exp_sub_one249]
    have harg2 : (-2 * Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ)) / 2 =
        -(Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ)) := by ring
    rw [harg2, Real.sin_neg, abs_neg]
  have hnormz : ‖z - 1‖ = 2 * Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) := by
    rw [hzdef, norm_exp_sub_one249]
    have e : (-2 * Real.pi * (k : ℝ) / (M : ℝ)) / 2 =
        -(Real.pi * (k : ℝ) / (M : ℝ)) := by ring
    rw [e, Real.sin_neg, abs_neg, abs_of_pos hsinpos]
  rw [relCoeff264_apply442 hSne, hcardS, hsum, norm_mul, norm_inv,
    Complex.norm_natCast, norm_div, hnormzL, hnormz]
  field_simp [hLR.ne', hsinpos.ne'] <;> ring

/-! ## §7. Interval countermodel (main) -/

set_option maxHeartbeats 16000000 in
/-- **Interval countermodel:** for every `kf≥2` there is `FourierCompat494`
data with `γ0=1`, all row means `≤9/10`, `disc≤9/10`, refuting the budget. -/
theorem interval_countermodel494 {kf : ℕ} (hkf : 2 ≤ kf) :
    ∃ (M : ℕ) (hMne : NeZero M) (S : Finset (ZMod M)) (Γ : Finset (AddChar (ZMod M) ℂ))
      (B0 : Finset (ZMod M)) (x0 : ZMod M),
      @FourierCompat494 kf M hMne S Γ B0 x0 ∧
      gamma0of B0 (piece488 S B0 x0) = 1 ∧
      (∀ x ∈ piece488 S B0 x0,
        rowMeanZ491 (piece488 S B0 x0) (W0of (piece488 S B0 x0))
          (gamma0of B0 (piece488 S B0 x0)) x ≤ 9 / 10) ∧
      discNorm442 B0 (W0of (piece488 S B0 x0)) (piece488 S B0 x0)
          (piece488 S B0 x0) ≤ 9 / 10 ∧
      ¬ ((∑ x ∈ piece488 S B0 x0,
          (rowMeanZ491 (piece488 S B0 x0) (W0of (piece488 S B0 x0))
            (gamma0of B0 (piece488 S B0 x0)) x - 1) ^ 2) ≤
        (1 / (20000 * (9216 * (kf : ℝ) ^ 2) ^ 3)) *
          ((piece488 S B0 x0).card : ℝ)) := by
  classical
  have hkf1 : 1 ≤ kf := by omega
  have hkfR : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hkfposR : (0 : ℝ) < (kf : ℝ) := by linarith
  obtain ⟨t, ht10000, htrho88, htexp⟩ :
      ∃ t : ℕ, 10000 ≤ t ∧ (88 : ℝ) ≤ rho488 kf * (4 * (t : ℝ) + 3) ∧
        Real.exp ((kf : ℝ) ^ 13 / 4096) ≤ rho488 kf * (4 * (t : ℝ) + 3) / 8 - 1 := by
    set K : ℝ := (kf : ℝ) ^ 13 / 4096 with hKdef
    have hKnn : (0 : ℝ) ≤ K := by rw [hKdef]; positivity
    set T0 : ℝ := max (Real.exp (K + 3) * (kf : ℝ) ^ 10)
      (22 * (kf : ℝ) ^ 10) + 10000 with hT0def
    have hk10 : (0 : ℝ) < (kf : ℝ) ^ 10 := by positivity
    have hrho : rho488 kf = ((kf : ℝ) ^ 10)⁻¹ := rfl
    refine ⟨⌈T0⌉₊, ?_, ?_, ?_⟩
    · have hceil : T0 ≤ ((⌈T0⌉₊ : ℕ) : ℝ) := Nat.le_ceil T0
      have h10000 : (10000 : ℝ) ≤ ((⌈T0⌉₊ : ℕ) : ℝ) := by
        refine le_trans ?_ hceil
        rw [hT0def]
        have hnn : (0 : ℝ) ≤ max (Real.exp (K + 3) * (kf : ℝ) ^ 10)
            (22 * (kf : ℝ) ^ 10) :=
          le_max_of_le_left (by positivity)
        linarith
      exact_mod_cast h10000
    · have hceil : T0 ≤ ((⌈T0⌉₊ : ℕ) : ℝ) := Nat.le_ceil T0
      have htge2 : 22 * (kf : ℝ) ^ 10 ≤ ((⌈T0⌉₊ : ℕ) : ℝ) := by
        refine le_trans ?_ hceil
        rw [hT0def]
        have h1 := le_max_right (Real.exp (K + 3) * (kf : ℝ) ^ 10)
          (22 * (kf : ℝ) ^ 10)
        linarith
      have hdiv : ∀ C : ℝ, C * (kf : ℝ) ^ 10 ≤
            4 * ((⌈T0⌉₊ : ℕ) : ℝ) + 3 →
          C ≤ rho488 kf * (4 * ((⌈T0⌉₊ : ℕ) : ℝ) + 3) := by
        intro C hC
        rw [hrho, inv_mul_eq_div, le_div_iff₀ hk10]
        exact hC
      refine hdiv 88 ?_
      linarith [htge2]
    · have hceil : T0 ≤ ((⌈T0⌉₊ : ℕ) : ℝ) := Nat.le_ceil T0
      have htge1 : Real.exp (K + 3) * (kf : ℝ) ^ 10 ≤
          ((⌈T0⌉₊ : ℕ) : ℝ) := by
        refine le_trans ?_ hceil
        rw [hT0def]
        have h1 := le_max_left (Real.exp (K + 3) * (kf : ℝ) ^ 10)
          (22 * (kf : ℝ) ^ 10)
        have hnn : (0 : ℝ) ≤ Real.exp (K + 3) * (kf : ℝ) ^ 10 := by positivity
        linarith
      have hk10' : (0 : ℝ) < (kf : ℝ) ^ 10 := hk10
      have hdiv : ∀ C : ℝ, C * (kf : ℝ) ^ 10 ≤
            4 * ((⌈T0⌉₊ : ℕ) : ℝ) + 3 →
          C ≤ rho488 kf * (4 * ((⌈T0⌉₊ : ℕ) : ℝ) + 3) := by
        intro C hC
        rw [hrho, inv_mul_eq_div, le_div_iff₀ hk10']
        exact hC
      have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
        have h2 : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 :=
          mul_le_mul he1 he1 (by norm_num) (by linarith [Real.exp_pos 1])
        have h4 : (2 * 2 : ℝ) * 2 ≤ (Real.exp 1 * Real.exp 1) * Real.exp 1 :=
          mul_le_mul h2 he1 (by norm_num)
            (by linarith [mul_nonneg (Real.exp_pos 1).le (Real.exp_pos 1).le])
        have e3 : Real.exp (3 : ℝ) =
            Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
        rw [e3]
        linarith
      have hexpK1 : (1 : ℝ) ≤ Real.exp K := by
        calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
          _ ≤ Real.exp K := Real.exp_le_exp.mpr hKnn
      have h4 : (4 * Real.exp (K + 3)) * (kf : ℝ) ^ 10 ≤
          4 * ((⌈T0⌉₊ : ℕ) : ℝ) + 3 := by
        linarith [htge1]
      have hrhoM : 4 * Real.exp (K + 3) ≤
          rho488 kf * (4 * ((⌈T0⌉₊ : ℕ) : ℝ) + 3) := hdiv _ h4
      rw [Real.exp_add] at hrhoM
      have h32 : 32 * Real.exp K ≤
          rho488 kf * (4 * ((⌈T0⌉₊ : ℕ) : ℝ) + 3) := by
        have hmul : (4 * Real.exp K) * 8 ≤ (4 * Real.exp K) * Real.exp 3 :=
          mul_le_mul_of_nonneg_left hexp3 (by positivity)
        linarith [hmul, hrhoM]
      linarith [h32, hexpK1]
  -- Parameters.
  set M : ℕ := 4 * t + 3 with hMdef
  haveI : NeZero M := ⟨by omega⟩
  set L : ℕ := t + 1 with hLdef
  set ρ : ℝ := rho488 kf with hρdef
  set Γ : Finset (AddChar (ZMod M) ℂ) :=
    {ZMod.stdAddChar, 2 • ZMod.stdAddChar} with hΓdef
  set S : Finset (ZMod M) :=
    (Finset.range L).image (fun j : ℕ => ((j : ZMod M))) with hSdef
  set B0 : Finset (ZMod M) := bohrSet Γ ρ with hB0def
  set x0int : ℕ := (t + 1) / 2 with hx0def
  set x0 : ZMod M := ((x0int : ℕ) : ZMod M) with hx0def2
  set X0 : Finset (ZMod M) := piece488 S B0 x0 with hX0def
  set A : ℕ := ⌊ρ * (M : ℝ) / 4⌋₊ with hAdef
  set a0 : ℕ := ⌊ρ * (M : ℝ) / (4 * Real.pi)⌋₊ with ha0def
  have ht2 : 2 ≤ t := by omega
  have hM7 : 7 ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hMR : (M : ℝ) = 4 * (t : ℝ) + 3 := by rw [hMdef]; push_cast; ring
  have hLR : (L : ℝ) = (t : ℝ) + 1 := by rw [hLdef]; push_cast; ring
  have hL0 : 0 < L := by omega
  have hLM : L ≤ M := by omega
  have h4L : 4 * L = M + 1 := by omega
  have h4LR : (M : ℝ) + 1 = 4 * (L : ℝ) := by
    exact_mod_cast h4L.symm
  have hρpos : 0 < ρ := rho488_pos (by omega)
  have hρle : ρ ≤ 1 / 1024 := by
    have hpow : ((2 : ℝ)) ^ 10 ≤ (kf : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hkfR 10
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 10) hpow
    have e : ((2 : ℝ) ^ 10)⁻¹ = 1 / 1024 := by norm_num
    rw [hρdef]
    unfold rho488
    rwa [e] at h
  have hρM88 : (88 : ℝ) ≤ ρ * (M : ℝ) := by
    rw [hρdef, hMR]
    exact htrho88
  have hρMexp : Real.exp ((kf : ℝ) ^ 13 / 4096) ≤ ρ * (M : ℝ) / 8 - 1 := by
    rw [hρdef, hMR]
    exact htexp
  -- Cardinalities / densities of S.
  have hinjS : Set.InjOn (fun j : ℕ => ((j : ZMod M))) ↑(Finset.range L) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hva : ZMod.val ((a : ZMod M)) = a :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hLM)
    have hvb : ZMod.val ((b : ZMod M)) = b :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le hb hLM)
    have hvv : ZMod.val ((a : ZMod M)) = ZMod.val ((b : ZMod M)) :=
      congrArg ZMod.val hab
    omega
  have hcardS : S.card = L := by
    rw [hSdef, Finset.card_image_of_injOn hinjS, Finset.card_range]
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcardS]; exact hL0)
  have hαeq : alpha488 S = (L : ℝ) / (M : ℝ) := by
    unfold alpha488
    rw [hcardS]
  have hαgt : (1 : ℝ) / 4 < alpha488 S := by
    rw [hαeq, lt_div_iff₀ (by exact_mod_cast hMpos : (0 : ℝ) < (M : ℝ))]
    have hLlt : (M : ℝ) < 4 * (L : ℝ) := by linarith [h4LR]
    linarith [hLlt]
  have hαle1 : alpha488 S ≤ 1 := by
    rw [hαeq]
    exact div_le_one_of_le₀ (by exact_mod_cast hLM) (Nat.cast_nonneg _)
  -- Radius bounds.
  have hAupper : (A : ℝ) ≤ ρ * (M : ℝ) / 4 :=
    Nat.floor_le (by positivity)
  have ha0upper : (a0 : ℝ) ≤ ρ * (M : ℝ) / (4 * Real.pi) :=
    Nat.floor_le (by positivity)
  have ha0lower : ρ * (M : ℝ) / (4 * Real.pi) - 1 < (a0 : ℝ) := by
    have h := Nat.lt_floor_add_one (ρ * (M : ℝ) / (4 * Real.pi))
    rw [← ha0def] at h
    linarith
  have ha0_le_A : a0 ≤ A := by
    rw [ha0def, hAdef]
    apply Nat.floor_mono
    have hπ1 : (4 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ1
  have hA_le_t : A ≤ t := by
    have h1 : (A : ℝ) ≤ (t : ℝ) + 3 / 4 := by
      refine le_trans hAupper ?_
      have hρ1 : ρ ≤ 1 := by linarith [hρle]
      have hMR' : (0 : ℝ) ≤ (M : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_right hρ1 hMR'
      rw [hMR] at h ⊢
      linarith [h]
    have h2 : (A : ℝ) < ((t + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h3 : A < t + 1 := by exact_mod_cast h2
    omega
  have hA500 : 500 * A ≤ t := by
    have h1 : (A : ℝ) ≤ (t : ℝ) / 500 := by
      refine le_trans hAupper ?_
      have hρM : ρ * (M : ℝ) / 4 ≤ (t : ℝ) / 500 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), hMR]
        have hmul := mul_le_mul_of_nonneg_right hρle
          (show (0 : ℝ) ≤ 4 * (t : ℝ) + 3 by positivity)
        have ht10000R : (10000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht10000
        linarith [hmul, ht10000R]
      exact hρM
    have h2 : ((500 * A : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      linarith [h1]
    exact_mod_cast h2
  have hmargin1 : A ≤ x0int := by omega
  have hmargin2 : x0int + A < L := by omega
  have ha0gt : (9 : ℝ) / 2 < (a0 : ℝ) := by
    have h1 : ρ * (M : ℝ) / 16 ≤ ρ * (M : ℝ) / (4 * Real.pi) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hπ : Real.pi < 4 := Real.pi_lt_four
      linarith [hπ, Real.pi_pos]
    linarith [ha0lower, h1, hρM88]
  have ha0ge1 : 1 ≤ a0 := by
    have h : ((1 : ℕ) : ℝ) ≤ (a0 : ℝ) := by
      push_cast
      linarith [ha0gt]
    exact_mod_cast h
  have hΓmem : ∀ γ ∈ Γ, γ = (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ∨
      γ = 2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
    intro γ hγ
    rw [hΓdef] at hγ
    simpa using hγ
  have hχ1mem : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ∈ Γ := by
    rw [hΓdef]; exact Finset.mem_insert_self _ _
  have hχ2mem : (2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)) ∈ Γ := by
    rw [hΓdef]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- Bohr upper bound: B0 ⊆ interval radius A.
  have hBohrUpper : ∀ z ∈ B0, ∃ b : ℤ, ((b : ZMod M) = z) ∧ |b| ≤ (A : ℤ) := by
    intro z hz
    obtain ⟨b, hbcast, hbhalf⟩ := exists_signed_rep494 z
    refine ⟨b, hbcast, ?_⟩
    have hzB : z ∈ bohrSet Γ ρ := hz
    have hnormle : ‖(ZMod.stdAddChar : AddChar (ZMod M) ℂ) z - 1‖ ≤ ρ :=
      mem_bohrSet.mp hzB _ hχ1mem
    have hnorm1 := norm_nsmul_stdAddChar_sub_one494 (M := M) 1 b
    simp only [Nat.cast_one, mul_one, one_nsmul] at hnorm1
    rw [← hbcast] at hnormle
    rw [hnorm1] at hnormle
    rw [abs_sin_pi_div494 hMpos hbhalf] at hnormle
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hJ : (2 : ℝ) * (|b| : ℝ) / (M : ℝ) ≤
        Real.sin (Real.pi * (|b| : ℝ) / (M : ℝ)) := by
      have hJ0 := Real.mul_le_sin (x := Real.pi * (|b| : ℝ) / (M : ℝ))
        (by positivity) (by
          rw [div_le_iff₀ hMR]
          have hh := mul_le_mul_of_nonneg_left hbhalf Real.pi_pos.le
          linarith [hh])
      have heq : (2 : ℝ) / Real.pi * (Real.pi * (|b| : ℝ) / (M : ℝ)) =
          2 * (|b| : ℝ) / (M : ℝ) := by
        field_simp [Real.pi_ne_zero] <;> ring
      rwa [heq] at hJ0
    have h4b : 4 * (|b| : ℝ) / (M : ℝ) ≤ ρ := by
      calc 4 * (|b| : ℝ) / (M : ℝ) = 2 * (2 * (|b| : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2 * Real.sin (Real.pi * (|b| : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hJ (by norm_num)
        _ ≤ ρ := hnormle
    have hbR : (|b| : ℝ) ≤ ρ * (M : ℝ) / 4 := by
      have h := (div_le_iff₀ hMR).mp (by
        calc 4 * (|b| : ℝ) / (M : ℝ) ≤ ρ := h4b)
      linarith [h]
    have hcast : ((|b|.toNat : ℝ)) = (|b| : ℝ) := by
      rw [← Int.cast_natCast (|b|.toNat), Int.toNat_of_nonneg (abs_nonneg b),
        Int.cast_abs]
    have htoNat : |b|.toNat ≤ A := by
      rw [hAdef]
      apply Nat.le_floor
      rw [hcast]
      exact hbR
    omega
  -- Bohr lower bound: interval radius a0 ⊆ B0.
  have hBohrLower : ∀ b : ℤ, |b| ≤ (a0 : ℤ) → ((b : ZMod M) ∈ B0) := by
    intro b hb
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hbR : (|b| : ℝ) ≤ ρ * (M : ℝ) / (4 * Real.pi) := by
      refine le_trans ?_ ha0upper
      have h : (|b| : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast hb
      exact h
    have hbnn : (0 : ℝ) ≤ (|b| : ℝ) := by exact_mod_cast abs_nonneg b
    have htarget : ((b : ZMod M) ∈ bohrSet Γ ρ) := by
      rw [mem_bohrSet]
      intro γ hγ
      rcases hΓmem γ hγ with rfl | rfl
      · -- γ = χ₁ (j=1)
        have hnorm1 := norm_nsmul_stdAddChar_sub_one494 (M := M) 1 b
        simp only [Nat.cast_one, mul_one, one_nsmul] at hnorm1
        rw [hnorm1]
        have heq1 : |Real.pi * (b : ℝ) / (M : ℝ)| =
            Real.pi * (|b| : ℝ) / (M : ℝ) := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hMR]
        have hle1 : |Real.sin (Real.pi * (b : ℝ) / (M : ℝ))| ≤
            Real.pi * (|b| : ℝ) / (M : ℝ) :=
          le_trans (abs_sin_le494 _) (le_of_eq heq1)
        have hπb : Real.pi * (|b| : ℝ) ≤ ρ * (M : ℝ) / 4 := by
          have h4 : (|b| : ℝ) * (4 * Real.pi) ≤ ρ * (M : ℝ) :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hbR
          linarith [h4, Real.pi_pos]
        have hfin : 2 * (Real.pi * (|b| : ℝ) / (M : ℝ)) ≤ ρ := by
          calc 2 * (Real.pi * (|b| : ℝ) / (M : ℝ))
              = 2 * (Real.pi * (|b| : ℝ)) / (M : ℝ) := by ring
            _ ≤ ρ := by
                rw [div_le_iff₀ hMR]
                linarith [hπb]
        exact le_trans (mul_le_mul_of_nonneg_left hle1 (by norm_num)) hfin
      · -- γ = 2•χ₁ (j=2)
        have hnorm2 := norm_nsmul_stdAddChar_sub_one494 (M := M) 2 b
        simp only [Nat.cast_ofNat] at hnorm2
        rw [hnorm2]
        have heq2 : |Real.pi * (2 : ℝ) * (b : ℝ) / (M : ℝ)| =
            Real.pi * (2 : ℝ) * (|b| : ℝ) / (M : ℝ) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_pos hMR, show |(2 : ℝ)| = 2 by norm_num]
        have hle2 : |Real.sin (Real.pi * (2 : ℝ) * (b : ℝ) / (M : ℝ))| ≤
            Real.pi * (2 : ℝ) * (|b| : ℝ) / (M : ℝ) :=
          le_trans (abs_sin_le494 _) (le_of_eq heq2)
        have hπb : Real.pi * (2 : ℝ) * (|b| : ℝ) ≤ ρ * (M : ℝ) / 2 := by
          have h4 : (|b| : ℝ) * (4 * Real.pi) ≤ ρ * (M : ℝ) :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hbR
          linarith [h4, Real.pi_pos]
        have hfin : 2 * (Real.pi * (2 : ℝ) * (|b| : ℝ) / (M : ℝ)) ≤ ρ := by
          calc 2 * (Real.pi * (2 : ℝ) * (|b| : ℝ) / (M : ℝ))
              = 2 * (Real.pi * (2 : ℝ) * (|b| : ℝ)) / (M : ℝ) := by ring
            _ ≤ ρ := by
                rw [div_le_iff₀ hMR]
                linarith [hπb, hρpos]
        exact le_trans (mul_le_mul_of_nonneg_left hle2 (by norm_num)) hfin
    exact htarget
  -- x0 + B0 ⊆ S, hence X0 = x0 + B0 and γ0 = 1.
  have hsubset : ∀ z ∈ B0, x0 + z ∈ S := by
    intro z hz
    obtain ⟨b, hbcast, hbA⟩ := hBohrUpper z hz
    have hA1 : (A : ℤ) ≤ (x0int : ℤ) := by exact_mod_cast hmargin1
    have hA2 : (x0int : ℤ) + (A : ℤ) < (L : ℤ) := by
      have h : x0int + A < L := hmargin2
      exact_mod_cast h
    have hbounds := abs_le.mp hbA
    have hnn : (0 : ℤ) ≤ (x0int : ℤ) + b := by linarith [hbounds.1, hA1]
    have hlt : (x0int : ℤ) + b < (L : ℤ) := by linarith [hbounds.2, hA2]
    have hcast : x0 + z = (((x0int + b : ℤ)).toNat : ZMod M) := by
      have e1 : ((x0int : ℤ) + b : ZMod M) = x0 + z := by
        push_cast
        rw [hx0def2, hbcast]
      have e2 : (((x0int + b : ℤ)).toNat : ZMod M) =
          ((x0int : ℤ) : ZMod M) + ((b : ℤ) : ZMod M) := by
        rw [← Int.cast_natCast ((x0int + b : ℤ).toNat),
          Int.toNat_of_nonneg hnn]
        simp only [Int.cast_add, Int.cast_natCast]
      exact e1.symm.trans e2.symm
    rw [hcast]
    have hjL : ((x0int + b : ℤ)).toNat < L := by
      have e : (((x0int + b : ℤ)).toNat : ℤ) = (x0int : ℤ) + b :=
        Int.toNat_of_nonneg hnn
      have : (((x0int + b : ℤ)).toNat : ℤ) < (L : ℤ) := by rw [e]; exact hlt
      exact_mod_cast this
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hjL, rfl⟩
  have hX0eq : X0 = B0.image (fun z => x0 + z) := by
    ext s
    simp only [hX0def, piece488, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hsB⟩
      exact ⟨s - x0, hsB, by abel⟩
    · rintro ⟨w, hwB, rfl⟩
      exact ⟨hsubset w hwB, by rw [add_sub_cancel_left]; exact hwB⟩
  have hcardX0 : X0.card = B0.card := by
    rw [hX0eq]
    exact Finset.card_image_of_injective _
      (fun a b h => by
        have h2 := congrArg (fun z : ZMod M => z - x0) h
        simpa using h2)
  have hB0cardpos : 0 < B0.card :=
    Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hγ0eq1 : gamma0of B0 X0 = 1 := by
    unfold gamma0of
    rw [W0of_card489 ⟨2 * t + 1, by omega⟩ X0, hcardX0]
    exact div_self (by exact_mod_cast hB0cardpos.ne')
  have hX0ne : X0.Nonempty := Finset.card_pos.mp (by rw [hcardX0]; exact hB0cardpos)
  have hγ0pos : (0 : ℝ) < gamma0of B0 X0 := by rw [hγ0eq1]; norm_num
  -- Representatives.
  set Rep : Finset ℤ :=
    (Finset.Icc ((x0int : ℤ) - (A : ℤ)) ((x0int : ℤ) + (A : ℤ))).filter
      (fun b => ((b : ZMod M)) ∈ X0) with hRepdef
  have hcastinj : ∀ {b₁ b₂ : ℤ}, (x0int : ℤ) - (A : ℤ) ≤ b₁ →
      b₁ ≤ (x0int : ℤ) + (A : ℤ) → (x0int : ℤ) - (A : ℤ) ≤ b₂ →
      b₂ ≤ (x0int : ℤ) + (A : ℤ) → ((b₁ : ZMod M) = (b₂ : ZMod M)) → b₁ = b₂ := by
    intro b₁ b₂ h1 h2 h3 h4 hcast
    have hmod : b₁ ≡ b₂ [ZMOD (M : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff b₁ b₂ M).mp hcast
    have hdvd : ((M : ℤ)) ∣ (b₂ - b₁) := (Int.modEq_iff_dvd).mp hmod
    have hlt : |b₂ - b₁| < (M : ℤ) := by
      have h2A : (2 * (A : ℤ)) < ((M : ℕ) : ℤ) := by
        have hAt : A ≤ t := hA_le_t
        omega
      have hle : |b₂ - b₁| ≤ 2 * (A : ℤ) := by
        rw [abs_le]
        constructor <;> linarith
      have hMcast : ((M : ℕ) : ℤ) = (M : ℤ) := by norm_cast
      linarith [hle, h2A]
    have h0 : b₂ - b₁ = 0 :=
      dvd_eq_zero_of_abs_lt494 (M := (M : ℤ)) (by exact_mod_cast hMpos) hdvd hlt
    omega
  have hinjRep : Set.InjOn (fun b : ℤ => ((b : ZMod M))) ↑Rep := by
    intro b₁ hb₁ b₂ hb₂ hcast
    have hb₁' : b₁ ∈ Rep := hb₁
    have hb₂' : b₂ ∈ Rep := hb₂
    rw [hRepdef] at hb₁' hb₂'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₁').1
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₂').1
    exact hcastinj h1 h2 h3 h4 hcast
  have hX0imageRep : X0 = Rep.image (fun b : ℤ => ((b : ZMod M))) := by
    ext z
    constructor
    · intro hz
      rw [hX0eq] at hz
      obtain ⟨w, hwB, hwz⟩ := Finset.mem_image.mp hz
      obtain ⟨b0, hb0cast, hb0A⟩ := hBohrUpper w hwB
      refine Finset.mem_image.mpr ⟨(x0int : ℤ) + b0, ?_, ?_⟩
      · have hbIcc : (x0int : ℤ) + b0 ∈
            Finset.Icc ((x0int : ℤ) - (A : ℤ)) ((x0int : ℤ) + (A : ℤ)) := by
          rw [Finset.mem_Icc]
          have hb2 := abs_le.mp hb0A
          constructor <;> linarith
        have hcastmem : (((x0int : ℤ) + b0 : ℤ) : ZMod M) ∈ X0 := by
          have e : (((x0int : ℤ) + b0 : ℤ) : ZMod M) = x0 + w := by
            push_cast
            rw [hx0def2, hb0cast]
          rw [e, hX0eq]
          exact Finset.mem_image.mpr ⟨w, hwB, rfl⟩
        exact Finset.mem_filter.mpr ⟨hbIcc, hcastmem⟩
      · have e : (((x0int : ℤ) + b0 : ℤ) : ZMod M) = x0 + w := by
          push_cast
          rw [hx0def2, hb0cast]
        rw [e]
        exact hwz
    · intro hz
      obtain ⟨b, hbRep, hbz⟩ := Finset.mem_image.mp hz
      rw [← hbz]
      exact (Finset.mem_filter.mp hbRep).2
  have hcardRep : Rep.card = X0.card := by
    rw [hX0imageRep]
    exact (Finset.card_image_of_injOn hinjRep).symm
  -- Row count bound via parity.
  have hrowcard : ∀ x ∈ X0, rowCount489 X0 (W0of X0) x + a0 ≤ X0.card := by
    intro x hx
    obtain ⟨Xr, hXrRep, hXcast⟩ : ∃ b ∈ Rep, ((b : ZMod M)) = x := by
      rw [hX0imageRep] at hx
      exact Finset.mem_image.mp hx
    have hXrIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hXrRep).1
    -- opposite-parity interval injection
    set s : ℤ := if Even ((x0int : ℤ) - (a0 : ℤ) - Xr) then
      (x0int : ℤ) - (a0 : ℤ) + 1 else (x0int : ℤ) - (a0 : ℤ) with hsdef
    have hs_lo : (x0int : ℤ) - (a0 : ℤ) ≤ s := by
      rw [hsdef]; split_ifs <;> omega
    have hs_hi : s ≤ (x0int : ℤ) - (a0 : ℤ) + 1 := by
      rw [hsdef]; split_ifs <;> omega
    have hsXmod : (s - Xr) % 2 = 1 := by
      by_cases hev : Even ((x0int : ℤ) - (a0 : ℤ) - Xr)
      · have hevmod : ((x0int : ℤ) - (a0 : ℤ) - Xr) % 2 = 0 :=
          Int.even_iff.mp hev
        have hs_eq : s = (x0int : ℤ) - (a0 : ℤ) + 1 := by rw [hsdef, if_pos hev]
        omega
      · have hs_eq : s = (x0int : ℤ) - (a0 : ℤ) := by rw [hsdef, if_neg hev]
        have hne0 : ¬ (((x0int : ℤ) - (a0 : ℤ) - Xr) % 2 = 0) := by
          rwa [Int.even_iff] at hev
        have hbound1 : (0 : ℤ) ≤ ((x0int : ℤ) - (a0 : ℤ) - Xr) % 2 :=
          Int.emod_nonneg _ (by norm_num)
        have hbound2 : ((x0int : ℤ) - (a0 : ℤ) - Xr) % 2 < 2 :=
          Int.emod_lt _ (by norm_num)
        omega
    set OppLo : Finset ℤ :=
      (Finset.Icc ((x0int : ℤ) - (a0 : ℤ)) ((x0int : ℤ) + (a0 : ℤ))).filter
        (fun b => ¬Even (b - Xr)) with hOppdef
    have ha0leOpp : a0 ≤ OppLo.card := by
      have hmaps : ∀ j ∈ Finset.range a0,
          s + 2 * (j : ℤ) ∈ OppLo := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjZ : (j : ℤ) < (a0 : ℤ) := by exact_mod_cast hj
        rw [hOppdef]
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_Icc]
          constructor <;> linarith [hs_lo, hs_hi, hjZ,
            show (0 : ℤ) ≤ (j : ℤ) from Int.natCast_nonneg j]
        · rw [Int.even_iff]
          have hmod : (s + 2 * (j : ℤ) - Xr) % 2 = 1 := by omega
          omega
      have hinjφ : Set.InjOn (fun j : ℕ => s + 2 * (j : ℤ))
          ↑(Finset.range a0) := by
        intro j1 _ j2 _ h
        have h' : s + 2 * (j1 : ℤ) = s + 2 * (j2 : ℤ) := h
        have hZ : (j1 : ℤ) = (j2 : ℤ) := by omega
        exact_mod_cast hZ
      have hle := Finset.card_le_card_of_injOn
        (fun j : ℕ => s + 2 * (j : ℤ)) hmaps hinjφ
      rwa [Finset.card_range] at hle
    have hOppSub : OppLo ⊆ Rep.filter (fun b => ¬Even (b - Xr)) := by
      intro b hb
      rw [hOppdef] at hb
      obtain ⟨hbIcc, hbodd⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hbIcc
      have hbcastX0 : ((b : ZMod M)) ∈ X0 := by
        have hb0le : |b - (x0int : ℤ)| ≤ (a0 : ℤ) := by
          rw [abs_le]
          constructor <;> linarith
        have hmemB : (((b - (x0int : ℤ)) : ℤ) : ZMod M) ∈ B0 :=
          hBohrLower (b - (x0int : ℤ)) hb0le
        have e : ((b : ZMod M)) = x0 + (((b - (x0int : ℤ)) : ℤ) : ZMod M) := by
          rw [hx0def2]
          push_cast
          ring
        rw [e, hX0eq]
        exact Finset.mem_image.mpr ⟨_, hmemB, rfl⟩
      have hbRep : b ∈ Rep := by
        refine Finset.mem_filter.mpr ⟨?_, hbcastX0⟩
        rw [Finset.mem_Icc]
        have haA : (a0 : ℤ) ≤ (A : ℤ) := by exact_mod_cast ha0_le_A
        constructor <;> linarith
      exact Finset.mem_filter.mpr ⟨hbRep, hbodd⟩
    -- rowCount ≤ same-parity count
    have hrowEq : rowCount489 X0 (W0of X0) x =
        (Rep.filter (fun b : ℤ => x + ((b : ZMod M)) ∈ W0of X0)).card := by
      unfold rowCount489
      symm
      refine Finset.card_bij (fun b _ => ((b : ZMod M))) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbRep, hbP⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbRep).2, hbP⟩
      · intro b1 hb1 b2 hb2 h
        exact hinjRep (Finset.mem_filter.mp hb1).1 (Finset.mem_filter.mp hb2).1 h
      · intro y hy
        obtain ⟨hyX0, hyP⟩ := Finset.mem_filter.mp hy
        rw [hX0imageRep] at hyX0
        obtain ⟨b, hbRep, hbz⟩ := Finset.mem_image.mp hyX0
        exact ⟨b, Finset.mem_filter.mpr ⟨hbRep, by rw [hbz]; exact hyP⟩, hbz⟩
    have hleSame : (Rep.filter (fun b : ℤ => x + ((b : ZMod M)) ∈ W0of X0)).card ≤
        (Rep.filter (fun b => Even (b - Xr))).card := by
      apply Finset.card_le_card
      intro b hb
      obtain ⟨hbRep, hbW⟩ := Finset.mem_filter.mp hb
      obtain ⟨hZRep, hZW⟩ := Finset.mem_filter.mp hbRep
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hZRep
      obtain ⟨z, hzX0, hzz⟩ := Finset.mem_image.mp hbW
      obtain ⟨Zr, hZrRep, hZcast⟩ : ∃ b ∈ Rep, ((b : ZMod M)) = z := by
        rw [hX0imageRep] at hzX0
        exact Finset.mem_image.mp hzX0
      obtain ⟨hZ1, hZ2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hZrRep).1
      have hcast_eq : (((Xr + b : ℤ)) : ZMod M) = (((2 * Zr : ℤ)) : ZMod M) := by
        push_cast
        rw [hXcast, hZcast]
        linear_combination -hzz
      have hmod : Xr + b ≡ 2 * Zr [ZMOD (M : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff (Xr + b) (2 * Zr) M).mp hcast_eq
      have hdvd : ((M : ℤ)) ∣ (2 * Zr - (Xr + b)) :=
        (Int.modEq_iff_dvd).mp hmod
      have hlt : |2 * Zr - (Xr + b)| < (M : ℤ) := by
        have h2A : (4 * (A : ℤ)) < ((M : ℕ) : ℤ) := by
          have hAt : A ≤ t := hA_le_t
          omega
        have hle : |2 * Zr - (Xr + b)| ≤ 4 * (A : ℤ) := by
          rw [abs_le]
          constructor <;> linarith [hXrIcc.1, hXrIcc.2, hb1, hb2, hZ1, hZ2]
        have hMcast : ((M : ℕ) : ℤ) = (M : ℤ) := by norm_cast
        linarith [hle, h2A]
      have h0 : 2 * Zr - (Xr + b) = 0 :=
        dvd_eq_zero_of_abs_lt494 (M := (M : ℤ)) (by exact_mod_cast hMpos) hdvd hlt
      exact Finset.mem_filter.mpr ⟨hbRep, ⟨Zr - Xr, by linarith⟩⟩
    have hpart : (Rep.filter (fun b => Even (b - Xr))).card +
        (Rep.filter (fun b => ¬Even (b - Xr))).card = Rep.card :=
      Finset.card_filter_add_card_filter_not (s := Rep) (fun b => Even (b - Xr))
    have ha0leOppRep : a0 ≤ (Rep.filter (fun b => ¬Even (b - Xr))).card :=
      le_trans ha0leOpp (Finset.card_le_card hOppSub)
    omega
  have hRle : ∀ x ∈ X0,
      rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x ≤ 9 / 10 := by
    intro x hx
    have hcardpos : (0 : ℝ) < (X0.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hX0ne
    have hrowR : (rowCount489 X0 (W0of X0) x : ℝ) ≤
        (X0.card : ℝ) - (a0 : ℝ) := by
      have h := hrowcard x hx
      have h' : ((rowCount489 X0 (W0of X0) x + a0 : ℕ) : ℝ) ≤
          ((X0.card : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    have h10a0 : (X0.card : ℝ) ≤ 10 * (a0 : ℝ) := by
      have hcardB0le : ((B0.card : ℕ) : ℝ) ≤ ρ * (M : ℝ) / 2 + 1 := by
        have hsub : B0 ⊆ (Finset.Icc (-(A : ℤ)) (A : ℤ)).image
            (fun b : ℤ => ((b : ZMod M))) := by
          intro z hz
          obtain ⟨b, hbcast, hbA⟩ := hBohrUpper z hz
          exact Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr (abs_le.mp hbA), hbcast⟩
        have hle1 : B0.card ≤ (Finset.Icc (-(A : ℤ)) (A : ℤ)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hIcc : (Finset.Icc (-(A : ℤ)) (A : ℤ)).card = 2 * A + 1 := by
          rw [Int.card_Icc]
          omega
        rw [hIcc] at hle1
        have hleR : (B0.card : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) := by exact_mod_cast hle1
        push_cast at hleR
        have hA3 : (A : ℝ) ≤ ρ * (M : ℝ) / 4 := hAupper
        linarith [hleR, hA3]
      have hcardX0R : (X0.card : ℝ) = (B0.card : ℝ) := by exact_mod_cast hcardX0
      have ha0R : ρ * (M : ℝ) / 16 - 1 < (a0 : ℝ) := by
        have h1 : ρ * (M : ℝ) / 16 ≤ ρ * (M : ℝ) / (4 * Real.pi) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have hπ : Real.pi < 4 := Real.pi_lt_four
          linarith [hπ, Real.pi_pos]
        linarith [ha0lower, h1]
      have hMnn : (0 : ℝ) ≤ ρ * (M : ℝ) := by positivity
      rw [hcardX0R]
      linarith [hcardB0le, ha0R, hρM88]
    unfold rowMeanZ491
    rw [hγ0eq1, div_le_iff₀ (mul_pos hcardpos one_pos)]
    linarith [hrowR, h10a0, hcardpos]
  have hsumlb : (X0.card : ℝ) / 100 ≤
      ∑ x ∈ X0, (rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x - 1) ^ 2 := by
    have hterm : ∀ x ∈ X0, (1 : ℝ) / 100 ≤
        (rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x - 1) ^ 2 := by
      intro x hx
      have hRnn : (0 : ℝ) ≤ rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x := by
        unfold rowMeanZ491
        rw [hγ0eq1]
        exact div_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      have hR9 := hRle x hx
      have h19 : (1 : ℝ) / 10 ≤ 1 -
          rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x := by linarith
      have hsq : ((1 : ℝ) / 10) ^ 2 ≤
          (1 - rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h19 2
      have esq : (rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x - 1) ^ 2 =
          (1 - rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x) ^ 2 := by ring
      calc (1 : ℝ) / 100 = ((1 : ℝ) / 10) ^ 2 := by norm_num
        _ ≤ (1 - rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x) ^ 2 := hsq
        _ = (rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x - 1) ^ 2 := by ring
    calc (X0.card : ℝ) / 100
        = ∑ _x ∈ X0, (1 : ℝ) / 100 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ x ∈ X0,
            (rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x - 1) ^ 2 :=
          Finset.sum_le_sum hterm
  have hbudgetfail : ¬ ((∑ x ∈ X0,
        (rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x - 1) ^ 2) ≤
      (1 / (20000 * (9216 * (kf : ℝ) ^ 2) ^ 3)) * (X0.card : ℝ)) := by
    intro hle
    have hVle : (1 / (20000 * (9216 * (kf : ℝ) ^ 2) ^ 3) : ℝ) ≤ 1 / 20000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have h1 : (1 : ℝ) ≤ (9216 * (kf : ℝ) ^ 2) ^ 3 := by
        apply one_le_pow₀
        have hk2 : (1 : ℝ) ≤ (kf : ℝ) ^ 2 := one_le_pow₀ (by linarith [hkfR])
        linarith [hk2]
      calc (20000 : ℝ) = 20000 * 1 := by norm_num
        _ ≤ 20000 * (9216 * (kf : ℝ) ^ 2) ^ 3 :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hcardpos : (0 : ℝ) < (X0.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hX0ne
    have hle2 : (∑ x ∈ X0,
          (rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x - 1) ^ 2) ≤
        (X0.card : ℝ) / 20000 := by
      refine le_trans hle ?_
      have h := mul_le_mul_of_nonneg_right hVle hcardpos.le
      calc (1 / (20000 * (9216 * (kf : ℝ) ^ 2) ^ 3)) * (X0.card : ℝ)
          ≤ (1 / 20000) * (X0.card : ℝ) := h
        _ = (X0.card : ℝ) / 20000 := by ring
    linarith [hsumlb, hle2, hcardpos]
  have hdiscle : discNorm442 B0 (W0of X0) X0 X0 ≤ 9 / 10 := by
    have hm := sum_rowMeanZ_eq_card_mul_disc494 (B0 := B0) (X0 := X0)
      (γ0 := gamma0of B0 X0) rfl hγ0pos hX0ne
    have hsumle : (∑ x ∈ X0, rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x) ≤
        (X0.card : ℝ) * (9 / 10) := by
      calc (∑ x ∈ X0, rowMeanZ491 X0 (W0of X0) (gamma0of B0 X0) x)
          ≤ ∑ _x ∈ X0, (9 / 10 : ℝ) := Finset.sum_le_sum hRle
        _ = (X0.card : ℝ) * (9 / 10) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hm] at hsumle
    have hcardpos : (0 : ℝ) < (X0.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hX0ne
    exact le_of_mul_le_mul_left hsumle hcardpos
  -- Spectral clauses for Γ.
  have hne12 : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ≠
      2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
    intro h
    have hinj := nsmul_stdAddChar_inj494 hM7 (i := 1) (j := 2)
      (by norm_num) (by norm_num) (by rw [one_nsmul]; exact h)
    norm_num at hinj
  have hχ1ne0 : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ≠ 0 := by
    intro h
    have hinj := nsmul_stdAddChar_inj494 hM7 (i := 0) (j := 1)
      (by norm_num) (by norm_num) (by simp only [zero_nsmul, one_nsmul]; exact h.symm)
    norm_num at hinj
  have hnormrel : ∀ k : ℕ, 0 < k → k < M →
      ‖relCoeff264 S (k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))‖ =
        |Real.sin (Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ))| /
          ((L : ℝ) * Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) :=
    fun k hk0 hkM => norm_rel_interval494 hL0 hLM hk0 hkM
  have hMRpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hLRpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
  have hrel1 : (1 : ℝ) / 2 ≤
      ‖relCoeff264 S (ZMod.stdAddChar : AddChar (ZMod M) ℂ)‖ := by
    have hf := hnormrel 1 (by norm_num) (by omega)
    simp only [Nat.cast_one, mul_one, one_nsmul] at hf
    rw [hf]
    have hsinpos : (0 : ℝ) < Real.sin (Real.pi / (M : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hMRpos]
      have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
      linarith [mul_pos Real.pi_pos (sub_pos.mpr hM1)]
    have hsinθ : (0 : ℝ) < Real.sin (Real.pi * (L : ℝ) / (M : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hMRpos]
      have hLM' : (L : ℝ) < (M : ℝ) := by
        rw [hLR, hMR]
        have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        linarith
      linarith [mul_pos Real.pi_pos (sub_pos.mpr hLM')]
    rw [abs_of_pos hsinθ, le_div_iff₀ (mul_pos hLRpos hsinpos)]
    have hJ : 2 * (L : ℝ) / (M : ℝ) ≤ Real.sin (Real.pi * (L : ℝ) / (M : ℝ)) := by
      have hJ0 := Real.mul_le_sin (x := Real.pi * (L : ℝ) / (M : ℝ))
        (by positivity) (by
          rw [div_le_iff₀ hMRpos]
          have h2L : 2 * (L : ℝ) ≤ (M : ℝ) := by
            rw [hLR, hMR]
            have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
            linarith
          linarith [mul_le_mul_of_nonneg_left h2L Real.pi_pos.le])
      have heq : (2 : ℝ) / Real.pi * (Real.pi * (L : ℝ) / (M : ℝ)) =
          2 * (L : ℝ) / (M : ℝ) := by
        field_simp [Real.pi_ne_zero] <;> ring
      rwa [heq] at hJ0
    have hsinle : Real.sin (Real.pi / (M : ℝ)) ≤ Real.pi / (M : ℝ) :=
      Real.sin_le (by positivity)
    have hLMnn : (0 : ℝ) ≤ (L : ℝ) / (M : ℝ) := by positivity
    have hprod := mul_le_mul_of_nonneg_left hsinle (a := (L : ℝ) / 2) (by positivity)
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hkey : Real.pi * ((L : ℝ) / (M : ℝ)) / 2 ≤ 2 * (L : ℝ) / (M : ℝ) := by
      have hle : (Real.pi / 2) * ((L : ℝ) / (M : ℝ)) ≤
          2 * ((L : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [hpi4]) hLMnn
      have e1 : Real.pi * ((L : ℝ) / (M : ℝ)) / 2 =
          (Real.pi / 2) * ((L : ℝ) / (M : ℝ)) := by ring
      have e2 : 2 * (L : ℝ) / (M : ℝ) = 2 * ((L : ℝ) / (M : ℝ)) := by ring
      rw [e1, e2]
      exact hle
    calc (1 / 2 : ℝ) * ((L : ℝ) * Real.sin (Real.pi / (M : ℝ)))
        = ((L : ℝ) / 2) * Real.sin (Real.pi / (M : ℝ)) := by ring
      _ ≤ ((L : ℝ) / 2) * (Real.pi / (M : ℝ)) := hprod
      _ = Real.pi * ((L : ℝ) / (M : ℝ)) / 2 := by ring
      _ ≤ 2 * (L : ℝ) / (M : ℝ) := hkey
      _ ≤ Real.sin (Real.pi * (L : ℝ) / (M : ℝ)) := hJ
  have hrel2 : (1 : ℝ) / 2 ≤
      ‖relCoeff264 S (2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))‖ := by
    have hf := hnormrel 2 (by norm_num) (by omega)
    simp only [Nat.cast_ofNat] at hf
    rw [hf]
    have hM2R : (2 : ℝ) < (M : ℝ) := by exact_mod_cast (show 2 < M by omega)
    have hsinpos2 : (0 : ℝ) < Real.sin (2 * Real.pi / (M : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hMRpos]
      linarith [mul_pos Real.pi_pos (sub_pos.mpr hM2R)]
    have e2 : Real.pi * (2 : ℝ) / (M : ℝ) = 2 * Real.pi / (M : ℝ) := by ring
    have hsinpos : (0 : ℝ) < Real.sin (Real.pi * (2 : ℝ) / (M : ℝ)) := by
      rw [e2]; exact hsinpos2
    have hsinθ : (0 : ℝ) < Real.sin (Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hMRpos]
      have h2LM : 2 * (L : ℝ) < (M : ℝ) := by
        rw [hLR, hMR]
        have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        linarith
      linarith [mul_pos Real.pi_pos (sub_pos.mpr h2LM)]
    rw [abs_of_pos hsinθ, le_div_iff₀ (mul_pos hLRpos hsinpos)]
    have hJ : 2 * ((M : ℝ) - 2 * (L : ℝ)) / (M : ℝ) ≤
        Real.sin (Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ)) := by
      have hy_eq : Real.sin (Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ)) =
          Real.sin (Real.pi - Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ)) := by
        rw [Real.sin_pi_sub]
      rw [hy_eq]
      have hJ0 := Real.mul_le_sin
        (x := Real.pi - Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ))
        (by
          rw [sub_nonneg, div_le_iff₀ hMRpos]
          have h2LM : 2 * (L : ℝ) ≤ (M : ℝ) := by
            rw [hLR, hMR]
            have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
            linarith
          linarith [mul_le_mul_of_nonneg_left h2LM Real.pi_pos.le])
        (by
          have hge : Real.pi / 2 ≤ Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ) := by
            rw [le_div_iff₀ hMRpos]
            have h4L' : (M : ℝ) ≤ 4 * (L : ℝ) := by linarith [h4LR]
            linarith [mul_le_mul_of_nonneg_left h4L'
              (show (0 : ℝ) ≤ Real.pi / 2 by linarith [Real.pi_pos])]
          linarith [hge, Real.pi_pos])
      have heq : (2 : ℝ) / Real.pi *
            (Real.pi - Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ)) =
          2 * ((M : ℝ) - 2 * (L : ℝ)) / (M : ℝ) := by
        field_simp [Real.pi_ne_zero, hMRpos.ne'] <;> ring
      rwa [heq] at hJ0
    have hsinle : Real.sin (Real.pi * (2 : ℝ) / (M : ℝ)) ≤
        Real.pi * (2 : ℝ) / (M : ℝ) := by
      rw [e2]
      exact Real.sin_le (by positivity)
    have hprod := mul_le_mul_of_nonneg_left hsinle (a := (L : ℝ) / 2) (by positivity)
    have hkey : Real.pi * (L : ℝ) / (M : ℝ) ≤
        2 * ((M : ℝ) - 2 * (L : ℝ)) / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hMRpos]
      have hpi315 : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
      have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hmul2 := mul_le_mul_of_nonneg_right hpi315
        (show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity)
      rw [hLR, hMR]
      linarith [hmul2, htR]
    calc (1 / 2 : ℝ) * ((L : ℝ) * Real.sin (Real.pi * (2 : ℝ) / (M : ℝ)))
        = ((L : ℝ) / 2) * Real.sin (Real.pi * (2 : ℝ) / (M : ℝ)) := by ring
      _ ≤ ((L : ℝ) / 2) * (Real.pi * (2 : ℝ) / (M : ℝ)) := hprod
      _ = Real.pi * (L : ℝ) / (M : ℝ) := by ring
      _ ≤ 2 * ((M : ℝ) - 2 * (L : ℝ)) / (M : ℝ) := hkey
      _ ≤ Real.sin (Real.pi * (2 : ℝ) * (L : ℝ) / (M : ℝ)) := hJ
  have hΓsub : Γ ⊆ spec486 S := by
    intro γ hγ
    rcases hΓmem γ hγ with rfl | rfl
    · rw [mem_spec486]
      show (1 : ℝ) / 2 ≤ ‖relCoeff264 S (ZMod.stdAddChar : AddChar (ZMod M) ℂ)‖
      exact hrel1
    · rw [mem_spec486]
      show (1 : ℝ) / 2 ≤
        ‖relCoeff264 S (2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))‖
      exact hrel2
  have hupper : ∀ k : ℕ, 0 < k → k < M → 4 ≤ min k (M - k) →
      ‖relCoeff264 S (k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))‖ < 1 / 2 := by
    intro k hk0 hkM hd4
    set d : ℕ := min k (M - k) with hddef
    have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    have h2dM : 2 * d ≤ M := by omega
    have hdM : d < M := by omega
    have hf := hnormrel k hk0 hkM
    have hsineq : Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) =
        Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
      rcases le_total k (M - k) with hle | hle
      · have hdeq : d = k := by rw [hddef, min_eq_left hle]
        rw [hdeq]
      · have hdeq : d = M - k := by rw [hddef, min_eq_right hle]
        have harg : Real.pi * (k : ℝ) / (M : ℝ) =
            Real.pi - Real.pi * (d : ℝ) / (M : ℝ) := by
          rw [hdeq, Nat.cast_sub hkM.le]
          field_simp [hMRpos.ne']; ring
        rw [harg, Real.sin_pi_sub]
    have hsinlb : 2 * (d : ℝ) / (M : ℝ) ≤
        Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
      have hJ0 := Real.mul_le_sin (x := Real.pi * (d : ℝ) / (M : ℝ))
        (by positivity) (by
          rw [div_le_iff₀ hMRpos]
          have h2dR : 2 * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2dM
          linarith [mul_le_mul_of_nonneg_left h2dR Real.pi_pos.le])
      have heq : (2 : ℝ) / Real.pi * (Real.pi * (d : ℝ) / (M : ℝ)) =
          2 * (d : ℝ) / (M : ℝ) := by
        field_simp [Real.pi_ne_zero] <;> ring
      rwa [heq] at hJ0
    have hsinpos : (0 : ℝ) < Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hMRpos]
      have hdMR : (d : ℝ) < (M : ℝ) := by exact_mod_cast hdM
      linarith [mul_pos Real.pi_pos (sub_pos.mpr hdMR)]
    have habs1 : |Real.sin (Real.pi * (k : ℝ) * (L : ℝ) / (M : ℝ))| ≤ 1 :=
      abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    have step1 : ‖relCoeff264 S
          (k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ))‖ ≤
        1 / ((L : ℝ) * Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) := by
      rw [hf, hsineq]
      exact (div_le_div_iff_of_pos_right (mul_pos hLRpos hsinpos)).mpr habs1
    have step2 : 1 / ((L : ℝ) * Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ≤
        (M : ℝ) / (8 * (L : ℝ)) := by
      have hden1 : (L : ℝ) * (2 * (d : ℝ) / (M : ℝ)) ≤
          (L : ℝ) * Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hsinlb hLRpos.le
      have hpos1 : (0 : ℝ) < (L : ℝ) * (2 * (d : ℝ) / (M : ℝ)) := by positivity
      have hle1 : 1 / ((L : ℝ) * Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ≤
          1 / ((L : ℝ) * (2 * (d : ℝ) / (M : ℝ))) :=
        one_div_le_one_div_of_le hpos1 hden1
      have heq : (1 : ℝ) / ((L : ℝ) * (2 * (d : ℝ) / (M : ℝ))) =
          (M : ℝ) / (2 * (d : ℝ) * (L : ℝ)) := by
        field_simp [hMRpos.ne', hLRpos.ne', hdpos.ne'] <;> ring
      have hle2 : (M : ℝ) / (2 * (d : ℝ) * (L : ℝ)) ≤
          (M : ℝ) / (8 * (L : ℝ)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hh := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 2 * (d : ℝ) by
          linarith [hdR]) hLRpos.le
        linarith [hh]
      refine le_trans hle1 ?_
      rw [heq]
      exact hle2
    have step3 : (M : ℝ) / (8 * (L : ℝ)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (L : ℝ))]
      have hMlt : (M : ℝ) < 4 * (L : ℝ) := by linarith [h4LR]
      linarith [hMlt]
    exact lt_of_le_of_lt step1 (lt_of_le_of_lt step2 step3)
  have hΓsigned : ∀ χ ∈ spec486 S, SignedSum Γ χ := by
    intro χ hχ
    have hnormχ : (1 : ℝ) / 2 ≤ ‖relCoeff264 S χ‖ := mem_spec486.mp hχ
    set k : ℕ := freq265 χ with hkdef
    have hkM : k < M := freq265_lt χ
    have hχeq : χ = k • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) :=
      eq_nsmul_stdAddChar494 χ
    have hdle : min k (M - k) ≤ 3 := by
      by_contra hd
      have hd4 : 4 ≤ min k (M - k) := by omega
      have hk0 : 0 < k := by
        by_contra hk0
        push_neg at hk0
        have hk_eq : k = 0 := by omega
        omega
      have hup := hupper k hk0 hkM hd4
      rw [hχeq] at hnormχ
      linarith [hnormχ, hup]
    have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨
        k = M - 3 ∨ k = M - 2 ∨ k = M - 1 := by omega
    have hM0 : (M : ℕ) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) = 0 := by
      apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      rw [addOrderOf_stdAddChar267]
    have h3eq : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
        2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) =
        3 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
      rw [show (3 : ℕ) = 1 + 2 by norm_num, add_nsmul, one_nsmul]
    clear_value k
    rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hχeq]
      simp only [zero_nsmul]
      exact ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, by simp, by simp⟩
    · rw [hχeq, one_nsmul]
      exact ⟨{ZMod.stdAddChar}, Finset.singleton_subset_iff.mpr hχ1mem,
        ∅, Finset.empty_subset _, by simp, by simp⟩
    · rw [hχeq]
      exact ⟨{2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)},
        Finset.singleton_subset_iff.mpr hχ2mem,
        ∅, Finset.empty_subset _, by simp, by simp⟩
    · rw [hχeq]
      refine ⟨Γ, Finset.Subset.refl _, ∅, Finset.empty_subset _, by simp, ?_⟩
      rw [hΓdef]
      simp only [Finset.sum_pair hne12, Finset.sum_empty, sub_zero]
      exact h3eq.symm
    · -- k = M-3
      have hsum0 : (M - 3) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
          ((ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
            2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)) = 0 := by
        rw [h3eq, ← add_nsmul]
        have e : (M - 3) + 3 = M := by omega
        rw [e]
        exact hM0
      rw [hχeq, eq_neg_of_add_eq_zero_left hsum0]
      refine ⟨∅, Finset.empty_subset _, Γ, Finset.Subset.refl _, by simp, ?_⟩
      rw [hΓdef]
      simp only [Finset.sum_empty, Finset.sum_pair hne12]
      simp
    · -- k = M-2
      have hsum0 : (M - 2) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
          2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) = 0 := by
        rw [← add_nsmul]
        have e : (M - 2) + 2 = M := by omega
        rw [e]
        exact hM0
      rw [hχeq, eq_neg_of_add_eq_zero_left hsum0]
      exact ⟨∅, Finset.empty_subset _,
        {2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)},
        Finset.singleton_subset_iff.mpr hχ2mem, by simp, by simp⟩
    · -- k = M-1
      have hsum0 : (M - 1) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
          (ZMod.stdAddChar : AddChar (ZMod M) ℂ) = 0 := by
        calc (M - 1) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
              (ZMod.stdAddChar : AddChar (ZMod M) ℂ)
            = ((M - 1) + 1) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
              rw [add_nsmul, one_nsmul]
          _ = (M : ℕ) • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
              congr 1
          _ = 0 := hM0
      rw [hχeq, eq_neg_of_add_eq_zero_left hsum0]
      exact ⟨∅, Finset.empty_subset _, {ZMod.stdAddChar},
        Finset.singleton_subset_iff.mpr hχ1mem, by simp, by simp⟩
  have hΓdis : DissociatedSet Γ := by
    have hne01 : (0 : AddChar (ZMod M) ℂ) ≠
        (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
      intro h
      have hinj := nsmul_stdAddChar_inj494 hM7 (i := 0) (j := 1)
        (by norm_num) (by norm_num)
        (by simp only [zero_nsmul, one_nsmul]; exact h)
      norm_num at hinj
    have hne02 : (0 : AddChar (ZMod M) ℂ) ≠
        2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
      intro h
      have hinj := nsmul_stdAddChar_inj494 hM7 (i := 0) (j := 2)
        (by norm_num) (by norm_num)
        (by simp only [zero_nsmul]; exact h)
      norm_num at hinj
    have hne03 : (0 : AddChar (ZMod M) ℂ) ≠
        3 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
      intro h
      have hinj := nsmul_stdAddChar_inj494 hM7 (i := 0) (j := 3)
        (by norm_num) (by norm_num)
        (by simp only [zero_nsmul]; exact h)
      norm_num at hinj
    have hne13 : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ≠
        3 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
      intro h
      have hinj := nsmul_stdAddChar_inj494 hM7 (i := 1) (j := 3)
        (by norm_num) (by norm_num) (by rw [one_nsmul]; exact h)
      norm_num at hinj
    have hne23 : 2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ≠
        3 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
      intro h
      have hinj := nsmul_stdAddChar_inj494 hM7 (i := 2) (j := 3)
        (by norm_num) (by norm_num) h
      norm_num at hinj
    have h3eq : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) +
        2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) =
        3 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) := by
      rw [show (3 : ℕ) = 1 + 2 by norm_num, add_nsmul, one_nsmul]
    have hclass : ∀ U : Finset (AddChar (ZMod M) ℂ), U ⊆ Γ →
        U = ∅ ∨ U = {ZMod.stdAddChar} ∨
          U = {2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)} ∨
          U = {ZMod.stdAddChar, 2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ)} := by
      intro U hU
      by_cases ha : (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ∈ U <;>
        by_cases hb : 2 • (ZMod.stdAddChar : AddChar (ZMod M) ℂ) ∈ U
      · refine Or.inr (Or.inr (Or.inr ?_))
        ext γ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hγ
          rcases hΓmem γ (hU hγ) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ha
          · exact hb
      · refine Or.inr (Or.inl ?_)
        ext γ
        simp only [Finset.mem_singleton]
        constructor
        · intro hγ
          rcases hΓmem γ (hU hγ) with rfl | rfl
          · rfl
          · exact absurd hγ hb
        · intro hγ
          rw [hγ]
          exact ha
      · refine Or.inr (Or.inr (Or.inl ?_))
        ext γ
        simp only [Finset.mem_singleton]
        constructor
        · intro hγ
          rcases hΓmem γ (hU hγ) with rfl | rfl
          · exact absurd hγ ha
          · rfl
        · intro hγ
          rw [hγ]
          exact hb
      · refine Or.inl ?_
        ext γ
        simp only [Finset.notMem_empty, iff_false]
        intro hγ
        rcases hΓmem γ (hU hγ) with rfl | rfl
        · exact ha hγ
        · exact hb hγ
    intro S hS T hT hsum
    rcases hclass S (Finset.mem_powerset.mp hS) with rfl | rfl | rfl | rfl <;>
      rcases hclass T (Finset.mem_powerset.mp hT) with rfl | rfl | rfl | rfl <;>
      simp only [Finset.sum_empty, Finset.sum_singleton,
        Finset.sum_pair hne12, h3eq] at hsum
    all_goals first
      | rfl
      | exact absurd hsum hne01
      | exact absurd hsum hne01.symm
      | exact absurd hsum hne02
      | exact absurd hsum hne02.symm
      | exact absurd hsum hne03
      | exact absurd hsum hne03.symm
      | exact absurd hsum hne12
      | exact absurd hsum hne12.symm
      | exact absurd hsum hne13
      | exact absurd hsum hne13.symm
      | exact absurd hsum hne23
      | exact absurd hsum hne23.symm
  have hΓcard : Γ.card = 2 := by
    rw [hΓdef]
    exact Finset.card_pair_eq_two_iff.mpr hne12
  have hFourier : FourierCompat494 (kf := kf) S Γ B0 x0 := by
    refine ⟨hΓdis, hΓsub, hΓsigned, ?_, rfl, ?_, ?_, ?_⟩
    · rw [hΓcard]
      push_cast
      have hlognn : (0 : ℝ) ≤ Real.log (kf : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hkf1)
      linarith [hlognn]
    · have hDd : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
        Sub69MdblBound.one_le_Dd hkf1
      have h17 : (17 : ℝ) ≤ 17 * (Sub69MdblBound.Dd kf) ^ 4 := by
        calc (17 : ℝ) = 17 * 1 := by norm_num
          _ ≤ 17 * (Sub69MdblBound.Dd kf) ^ 4 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hDd) (by norm_num)
      have hle1 : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ 1 / 17 :=
        one_div_le_one_div_of_le (by norm_num) h17
      refine le_trans hle1 ?_
      linarith [hαgt]
    · have hdens488 : dens488 S B0 x0 = 1 := by
        unfold dens488
        rw [← hX0def, hcardX0]
        exact div_self (by exact_mod_cast hB0cardpos.ne')
      rw [hdens488]
      linarith [hαle1]
    · have hcardge : ((2 * a0 + 1 : ℕ) : ℝ) ≤ (X0.card : ℝ) := by
        have hsub : (Finset.Icc (-(a0 : ℤ)) (a0 : ℤ)).image
            (fun b : ℤ => ((b : ZMod M))) ⊆ B0 := by
          intro z hz
          obtain ⟨b, hbIcc, hbz⟩ := Finset.mem_image.mp hz
          rw [← hbz]
          exact hBohrLower b (abs_le.mpr (Finset.mem_Icc.mp hbIcc))
        have hinjIcc : Set.InjOn (fun b : ℤ => ((b : ZMod M)))
            ↑(Finset.Icc (-(a0 : ℤ)) (a0 : ℤ)) := by
          intro b₁ hb₁ b₂ hb₂ hcast
          simp only [Finset.coe_Icc, Set.mem_Icc] at hb₁ hb₂
          have hA2 : (2 * (A : ℤ)) < ((M : ℕ) : ℤ) := by
            have hAt : A ≤ t := hA_le_t
            omega
          have hmod : b₁ ≡ b₂ [ZMOD (M : ℤ)] :=
            (ZMod.intCast_eq_intCast_iff b₁ b₂ M).mp hcast
          have hdvd : ((M : ℤ)) ∣ (b₂ - b₁) := (Int.modEq_iff_dvd).mp hmod
          have hlt : |b₂ - b₁| < (M : ℤ) := by
            have hle : |b₂ - b₁| ≤ 2 * (a0 : ℤ) := by
              rw [abs_le]
              constructor <;> linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]
            have hle2 : (2 * (a0 : ℤ)) ≤ 2 * (A : ℤ) := by
              have hcast2 : (a0 : ℤ) ≤ (A : ℤ) := by exact_mod_cast ha0_le_A
              linarith
            have hMcast : ((M : ℕ) : ℤ) = (M : ℤ) := by norm_cast
            linarith [hle, hle2, hA2]
          have h0 : b₂ - b₁ = 0 :=
            dvd_eq_zero_of_abs_lt494 (M := (M : ℤ)) (by exact_mod_cast hMpos) hdvd hlt
          omega
        have hcardle : (Finset.Icc (-(a0 : ℤ)) (a0 : ℤ)).card ≤ B0.card := by
          calc (Finset.Icc (-(a0 : ℤ)) (a0 : ℤ)).card
              = ((Finset.Icc (-(a0 : ℤ)) (a0 : ℤ)).image
                  (fun b : ℤ => ((b : ZMod M)))).card :=
                (Finset.card_image_of_injOn hinjIcc).symm
            _ ≤ B0.card := Finset.card_le_card hsub
        have hIcccard : (Finset.Icc (-(a0 : ℤ)) (a0 : ℤ)).card = 2 * a0 + 1 := by
          rw [Int.card_Icc]
          omega
        rw [hIcccard] at hcardle
        rw [hcardX0]
        exact_mod_cast hcardle
      have hexple : Real.exp ((kf : ℝ) ^ 13 / 4096) ≤ (X0.card : ℝ) := by
        have h1 : ρ * (M : ℝ) / 8 - 1 ≤ ((2 * a0 + 1 : ℕ) : ℝ) := by
          push_cast
          have hdiv8 : ρ * (M : ℝ) / 8 ≤ ρ * (M : ℝ) / (2 * Real.pi) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            linarith [Real.pi_lt_four, Real.pi_pos]
          have h2a0 : ρ * (M : ℝ) / (2 * Real.pi) - 1 ≤ 2 * (a0 : ℝ) + 1 := by
            have h := ha0lower
            have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
            have e : ρ * (M : ℝ) / (2 * Real.pi) =
                2 * (ρ * (M : ℝ) / (4 * Real.pi)) := by
              field_simp [hpi.ne'] <;> ring
            rw [e]
            linarith [h]
          have hMnn : (0 : ℝ) ≤ ρ * (M : ℝ) := by positivity
          linarith [hdiv8, h2a0]
        refine le_trans hρMexp (le_trans h1 hcardge)
      calc ((kf : ℝ) ^ 13 / 4096)
          = Real.log (Real.exp ((kf : ℝ) ^ 13 / 4096)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log ((X0.card : ℝ)) :=
            Real.log_le_log (Real.exp_pos _) hexple
        _ = Real.log (((piece488 S B0 x0).card : ℝ)) := rfl
  exact ⟨M, ⟨by omega⟩, S, Γ, B0, x0, hFourier, hγ0eq1, hRle, hdiscle, hbudgetfail⟩

#print axioms budget_of_interfaces494
#print axioms kept_of_interfaces494
#print axioms varG_univ494
#print axioms outspan_le494
#print axioms paley23_countermodel494
#print axioms stanley_scaling_impossible494
#print axioms interval_countermodel494

end
end Erdos787Analytic.Sub546Variance
