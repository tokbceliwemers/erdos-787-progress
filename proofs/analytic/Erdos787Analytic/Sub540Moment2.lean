import Erdos787Analytic.Sub536Moment
import Erdos787Analytic.Sub481Ledger
import Erdos787Analytic.Sub501Ytransfer
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub447Scales

/-!
# Sub493Moment2 — diagonal (constant-tuple) lower bound for MomentKM492avg:
proved, and numerically far too small at genuine produced scale

Scratch only: `C:\Temp\opencode\sub493_moment2.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub540Moment2`. No edits to `proofs/`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub493_moment2.lean` (retry once). No `sorry`.

## Verdict (details in the `.md`)

Route (B) — refutation of the averaged Gram bound at the Mom489 exponents
by the diagonal/constant-tuple contribution — **fails at genuine scale**,
by an enormous margin, and this is proved in Lean here:

* §1 proves the diagonal lower bound in the form requested:
  `𝔼_xs Gram_m(xs)^{p'} ≥ (discNorm/γ0^{m-1})^{p'} / |X0|^{m-1}`,
  where `discNorm = discNorm442 B0 (W0of X0) X0 X0 = 𝔼_x rowMean(x)`
  exactly (Sub527 `discNorm442_eq_avg490`), via Sub536
  `gram492_const` (constant tuples), a restriction of the tuple sum to
  the diagonal, and Jensen (`convexOn_pow` + `ConvexOn.map_sum_le`).
  For `m = 2` this is `(𝔼 rowMean)^{p'}/(|X0|·γ0^{p'})` after rewriting
  with `discNorm`; for `m = 2k` it is the analogous `γ0^{-(2k-1)p'}`,
  `|X0|^{-(2k-1)}` form.
* §4–§5 prove the produced-scale numerics: with `kf ≥ 2^88` (Sub501
  `two_le_and_two_pow88_of_hkbig485`), `α ≥ 1/(17·Dd^4)` (Sub503
  `density17_of_produced486`), `γ0 ≥ α/2` (Sub519 good shift),
  `log|X0| ≥ kf^13/4096` (Sub501 threshold + Sub515 Bohr/exp bounds,
  reproved for the single piece in §4), and a minimal even `p` with
  `((4·2/α)^kf)^3 ≤ 2^p` and `(p:ℝ) ≤ 300000·kf²` (§2), the diagonal
  lower bound is `< 1`, hence `< (1+εeq)^{p'}` and `< 2^{p+1}` resp.
  `< 2^{kf·p}` at both Mom exponents (`p' = 9216k²(p+1)`, `p' = kp`).
  The log of the diagonal bound is at most
  `(m-1)·[2·p'·log(2/α) − kf^13/4096]`-scale: polynomial
  `O(kf^5)` (in fact `O(kf^3 (log kf)^2)` with the sharp
  `Dd ≤ 2^739·kf^181` bound, §2 `log_inv_alpha_le_sharp493`)
  against `kf^13`. Diagonal does **not** refute.

* §6 proves the literal `∀ p'` version of Sub536 `MomentKM492avg` is
  false *whenever* `γ0(1+εeq) < discNorm` (choose `p'` large): the
  obstruction is real but only at exponents far beyond the Mom489
  ones (or when `γ0` is bounded away from `discNorm/(1+εeq)`, which
  the in-tree good-shift estimate `γ0 ≥ α/2` does not give — it is
  the wrong direction; no `γ0 ≤ Cα` upper bound at a good shift is
  in-tree).

So: truth of the Mom-exponent averaged bound is **not** settled by
the diagonal. A proof (route A) still needs the in-span fibre
equidistribution at the prescribed `Γ` (not in-tree: Sub511 §4) on
top of Sub508 out-span `≤ 1/2` and Sub478 Parseval; see the `.md`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub536Moment
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub446Cor

namespace Erdos787Analytic.Sub540Moment2

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §1. Row means, discNorm = average row mean, diagonal lower bound -/

/-- Row mean at `x ∈ X0`: `𝔼_y f0(x,y)` (named here). -/
noncomputable def rowMean493 {N : ℕ} (X0 : Finset (ZMod N)) (γ0 : ℝ) (x : ↥X0) : ℝ :=
  weightedExpect uniformWeight (f0kernel489 X0 (W0of X0) γ0 x)

/-- Every row count is `≥ 1`: `x + x ∈ 2X0`. -/
theorem rowCount_ge_one493 {N : ℕ} {X0 : Finset (ZMod N)} {x : ZMod N} (hx : x ∈ X0) :
    1 ≤ rowCount489 X0 (W0of X0) x := by
  unfold rowCount489
  exact Finset.card_pos.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩⟩

theorem rowMean493_nonneg493 {N : ℕ} {X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (x : ↥X0) :
    0 ≤ rowMean493 X0 γ0 x := by
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  unfold rowMean493
  rw [weightedExpect_f0kernel489 hX0 x]
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hcpos.le hγ0.le)

/-- Row mean `≤ γ0⁻¹` (row count `≤ |X0|`). -/
theorem rowMean493_le_inv493 {N : ℕ} {X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (x : ↥X0) :
    rowMean493 X0 γ0 x ≤ γ0⁻¹ := by
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  unfold rowMean493
  rw [weightedExpect_f0kernel489 hX0 x, div_le_iff₀ (mul_pos hcpos hγ0)]
  have hle : (rowCount489 X0 (W0of X0) (x : ZMod N) : ℝ) ≤ (X0.card : ℝ) := by
    unfold rowCount489
    exact_mod_cast Finset.card_filter_le _ _
  have he : γ0⁻¹ * ((X0.card : ℝ) * γ0) = (X0.card : ℝ) := by field_simp
  rw [he]
  exact hle

/-- **Average row mean = discNorm442 exactly** (Sub527
`discNorm442_eq_avg490`): `𝔼_x rowMean(x) = discNorm442 B0 (2X0) X0 X0`
when `γ0 = |2X0|/|B0|`. -/
theorem avg_rowMean_eq_disc493 {N : ℕ} [NeZero N] {B0 X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) :
    weightedExpect uniformWeight (fun x : ↥X0 => rowMean493 X0 γ0 x) =
      discNorm442 B0 (W0of X0) X0 X0 := by
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  have hterm : ∀ x : ↥X0, rowMean493 X0 γ0 x =
      (rowCount489 X0 (W0of X0) (x : ZMod N) : ℝ) / ((X0.card : ℝ) * γ0) := by
    intro x
    unfold rowMean493
    exact weightedExpect_f0kernel489 hX0 x
  unfold weightedExpect
  simp_rw [hterm]
  simp only [uniformWeight, Fintype.card_coe]
  rw [← Finset.mul_sum,
    Finset.sum_coe_sort X0 (fun z => (rowCount489 X0 (W0of X0) z : ℝ) /
      ((X0.card : ℝ) * γ0)), ← Finset.sum_div,
    discNorm442_eq_avg490 hγ0eq hγ0 hX0]
  calc (1 / (X0.card : ℝ)) *
        ((∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ)) /
          ((X0.card : ℝ) * γ0))
      = (∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ)) /
          ((X0.card : ℝ) * ((X0.card : ℝ) * γ0)) := by
        rw [one_div, ← mul_div_assoc, inv_mul_eq_div, div_div]
    _ = (∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ)) /
          (γ0 * (X0.card : ℝ) * (X0.card : ℝ)) := by
        congr 1; ring

/-- `discNorm442 > 0` at the same-centre data (each row count `≥ 1`). -/
theorem disc_pos493 {N : ℕ} [NeZero N] {B0 X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) :
    0 < discNorm442 B0 (W0of X0) X0 X0 := by
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  rw [discNorm442_eq_avg490 hγ0eq hγ0 hX0]
  apply div_pos _ (by positivity)
  calc (0 : ℝ) < (X0.card : ℝ) := hcpos
    _ = ∑ _x ∈ X0, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) :=
        Finset.sum_le_sum fun x hx => by exact_mod_cast rowCount_ge_one493 hx

/-- `discNorm ≤ γ0⁻¹` (average of row means `≤ γ0⁻¹`). -/
theorem disc_le_inv493 {N : ℕ} [NeZero N] {B0 X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) :
    discNorm442 B0 (W0of X0) X0 X0 ≤ γ0⁻¹ := by
  have hX0' := hX0
  obtain ⟨x9, hx9⟩ := hX0'
  haveI : Nonempty ↥X0 := ⟨⟨x9, hx9⟩⟩
  rw [← avg_rowMean_eq_disc493 hγ0eq hγ0 hX0]
  calc weightedExpect uniformWeight (fun x : ↥X0 => rowMean493 X0 γ0 x)
      ≤ weightedExpect uniformWeight (fun _ : ↥X0 => γ0⁻¹) := by
        unfold weightedExpect
        exact Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (rowMean493_le_inv493 hγ0 hX0 x)
            (uniformWeight_nonneg x)
    _ = γ0⁻¹ := weightedExpect_const _ uniformWeight_sum_eq_one _

/-- **Jensen for a uniform average**: `(𝔼 t)^{p'} ≤ 𝔼 (t^{p'})`
for `t ≥ 0` (`convexOn_pow` + `ConvexOn.map_sum_le`). -/
theorem pow_weightedExpect_le493 {Ω : Type*} [Fintype Ω] [Nonempty Ω] {t : Ω → ℝ}
    (ht : ∀ x, 0 ≤ t x) (p' : ℕ) :
    (weightedExpect uniformWeight t) ^ p' ≤
      weightedExpect uniformWeight (fun x => t x ^ p') := by
  have hJ := (convexOn_pow (𝕜 := ℝ) p').map_sum_le (w := uniformWeight) (p := t)
    (t := Finset.univ) (fun i _ => uniformWeight_nonneg i) uniformWeight_sum_eq_one
    (fun i _ => ht i)
  simpa [weightedExpect, smul_eq_mul] using hJ

/-- Constant-tuple Gram in row-mean form, general order `m ≥ 1`:
`Gram_m(const x) = rowMean(x) / γ0^{m-1}` (Sub536 `gram492_const`). -/
theorem gram492_const_eq_rowMean493 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    {m : ℕ} (hm : 0 < m) (x : ↥X0) :
    gram492 X0 (W0of X0) γ0 (fun _ : Fin m => x) =
      rowMean493 X0 γ0 x / γ0 ^ (m - 1) := by
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  rcases m with _ | m'
  · exact (lt_irrefl (0 : ℕ) hm).elim
  · rw [gram492_const hNodd hγ0 hX0 (Nat.succ_pos m') x]
    unfold rowMean493
    rw [weightedExpect_f0kernel489 hX0 x]
    simp only [Nat.add_sub_cancel]
    field_simp [hγ0.ne', hcpos.ne']
    simp only [Nat.succ_eq_add_one, pow_succ]
    ring

/-- **Diagonal restriction**: the tuple average of `Gram^{p'}` is at
least the constant-tuple contribution
`|X0|^{-(m-1)} · 𝔼_x Gram(const x)^{p'}`. -/
theorem diag_le493 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    {m : ℕ} (hm : 0 < m) (p' : ℕ) :
    (1 / (X0.card : ℝ)) ^ (m - 1) *
        weightedExpect uniformWeight
          (fun x : ↥X0 => (gram492 X0 (W0of X0) γ0 (fun _ : Fin m => x)) ^ p') ≤
      weightedExpect uniformWeight
        (fun xs : Fin m → ↥X0 => (gram492 X0 (W0of X0) γ0 xs) ^ p') := by
  classical
  have hX0' := hX0
  obtain ⟨x0, hx0⟩ := hX0'
  haveI : Nonempty ↥X0 := ⟨⟨x0, hx0⟩⟩
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  have hcardtup : Fintype.card (Fin m → ↥X0) = X0.card ^ m := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_fin]
  set D : Finset (Fin m → ↥X0) :=
    Finset.univ.image (fun x : ↥X0 => fun _ : Fin m => x) with hDdef
  have hinj : ∀ a ∈ (Finset.univ : Finset ↥X0), ∀ b ∈ Finset.univ,
      (fun _ : Fin m => a) = (fun _ : Fin m => b) → a = b := by
    intro a _ b _ hab
    exact congrFun hab ⟨0, hm⟩
  have hterm : (1 / (X0.card : ℝ)) ^ (m - 1) * (1 / (X0.card : ℝ)) =
      1 / (X0.card : ℝ) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm, div_pow, one_pow]
  have hdiag_eq : (1 / (X0.card : ℝ)) ^ (m - 1) *
        weightedExpect uniformWeight
          (fun x : ↥X0 => (gram492 X0 (W0of X0) γ0 (fun _ : Fin m => x)) ^ p') =
      ∑ xs ∈ D, uniformWeight xs * (gram492 X0 (W0of X0) γ0 xs) ^ p' := by
    rw [hDdef, Finset.sum_image hinj]
    unfold weightedExpect uniformWeight
    rw [Fintype.card_coe, hcardtup, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    push_cast
    rw [← mul_assoc, hterm]
  have hsum_le : (∑ xs ∈ D, uniformWeight xs * (gram492 X0 (W0of X0) γ0 xs) ^ p') ≤
      ∑ xs : Fin m → ↥X0, uniformWeight xs * (gram492 X0 (W0of X0) γ0 xs) ^ p' :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun xs _ _ => mul_nonneg (uniformWeight_nonneg xs)
        (pow_nonneg (gram492_nonneg hγ0 xs) p'))
  rw [hdiag_eq]
  exact hsum_le

/-- **Diagonal lower bound, discNorm form** (the bound of the brief):
for every `m ≥ 1` and `p'`,
`(discNorm/γ0^{m-1})^{p'} / |X0|^{m-1} ≤ 𝔼_xs Gram_m(xs)^{p'}`.
For `m = 2`: `(𝔼 rowMean)^{p'}/(|X0|γ0^{p'})` with `𝔼 rowMean = discNorm`. -/
theorem diagLB_le493 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {B0 X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    {m : ℕ} (hm : 0 < m) (p' : ℕ) :
    (discNorm442 B0 (W0of X0) X0 X0 / γ0 ^ (m - 1)) ^ p' / (X0.card : ℝ) ^ (m - 1) ≤
      weightedExpect uniformWeight
        (fun xs : Fin m → ↥X0 => (gram492 X0 (W0of X0) γ0 xs) ^ p') := by
  have hX0' := hX0
  obtain ⟨x0, hx0⟩ := hX0'
  haveI : Nonempty ↥X0 := ⟨⟨x0, hx0⟩⟩
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  have hdiag := diag_le493 hNodd hγ0 hX0 hm p'
  have hJ := pow_weightedExpect_le493 (Ω := ↥X0)
    (t := fun x => rowMean493 X0 γ0 x / γ0 ^ (m - 1))
    (fun x => div_nonneg (rowMean493_nonneg493 hγ0 hX0 x) (pow_nonneg hγ0.le _)) p'
  have hEavg : weightedExpect uniformWeight
        (fun x : ↥X0 => rowMean493 X0 γ0 x / γ0 ^ (m - 1)) =
      discNorm442 B0 (W0of X0) X0 X0 / γ0 ^ (m - 1) := by
    have hfun : (fun x : ↥X0 => rowMean493 X0 γ0 x / γ0 ^ (m - 1)) =
        (fun x : ↥X0 => rowMean493 X0 γ0 x * (γ0 ^ (m - 1))⁻¹) :=
      funext fun x => div_eq_mul_inv _ _
    rw [hfun, weightedExpect_mul_right_const,
      avg_rowMean_eq_disc493 hγ0eq hγ0 hX0, div_eq_mul_inv]
  rw [hEavg] at hJ
  have hEconst : weightedExpect uniformWeight
        (fun x : ↥X0 => (gram492 X0 (W0of X0) γ0 (fun _ : Fin m => x)) ^ p') =
      weightedExpect uniformWeight
        (fun x : ↥X0 => (rowMean493 X0 γ0 x / γ0 ^ (m - 1)) ^ p') := by
    apply congrArg (weightedExpect uniformWeight)
    funext x
    rw [gram492_const_eq_rowMean493 hNodd hγ0 hX0 hm x]
  have h1c : (1 / (X0.card : ℝ)) ^ (m - 1) = 1 / (X0.card : ℝ) ^ (m - 1) := by
    rw [div_pow, one_pow]
  calc (discNorm442 B0 (W0of X0) X0 X0 / γ0 ^ (m - 1)) ^ p' / (X0.card : ℝ) ^ (m - 1)
      = (1 / (X0.card : ℝ)) ^ (m - 1) *
          (discNorm442 B0 (W0of X0) X0 X0 / γ0 ^ (m - 1)) ^ p' := by
        rw [h1c]; ring
    _ ≤ (1 / (X0.card : ℝ)) ^ (m - 1) *
          weightedExpect uniformWeight
            (fun x : ↥X0 => (rowMean493 X0 γ0 x / γ0 ^ (m - 1)) ^ p') :=
        mul_le_mul_of_nonneg_left hJ (pow_nonneg (by positivity) _)
    _ = (1 / (X0.card : ℝ)) ^ (m - 1) *
          weightedExpect uniformWeight
            (fun x : ↥X0 => (gram492 X0 (W0of X0) γ0 (fun _ : Fin m => x)) ^ p') := by
        rw [hEconst]
    _ ≤ weightedExpect uniformWeight
          (fun xs : Fin m → ↥X0 => (gram492 X0 (W0of X0) γ0 xs) ^ p') := hdiag

/-! ## §2. Numerics: `H442 ≤ 3k`, sharp α-log bound, minimal `p` -/

/-- `H442 k = log(2k)+1 ≤ 3k` for `k ≥ 1` (crude; plenty at `kf ≥ 2^88`). -/
theorem H442_le493 {k : ℕ} (hk1 : 1 ≤ k) : H442 k ≤ 3 * (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  unfold H442
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (k : ℝ) by positivity)
  linarith

/-- **Sharp α-log bound** from `Dd ≤ 2^739·k^181` (Sub481
`Dd_le_const_pow181`): `log α⁻¹ ≤ 724·log k + 2961` — exponent `724`
(`181·4`), constant `2956·log 2 + log 17 ≤ 2961`. -/
theorem log_inv_alpha_le_sharp493 {k : ℕ} {α : ℝ} (hk : 1 ≤ k)
    (hαpos : 0 < α)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) :
    Real.log α⁻¹ ≤ 724 * Real.log (k : ℝ) + 2961 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hk)
  have hDd := Sub481Ledger.Dd_le_const_pow181 hk
  have hle1 : α⁻¹ ≤ 17 * (Sub69MdblBound.Dd k) ^ 4 := by
    have h17pos : (0 : ℝ) < 17 * (Sub69MdblBound.Dd k) ^ 4 :=
      mul_pos (by norm_num) (pow_pos hDdpos 4)
    have hαlow' : (17 * (Sub69MdblBound.Dd k) ^ 4)⁻¹ ≤ α := by
      rwa [one_div] at hαlow
    have h : α⁻¹ ≤ ((17 * (Sub69MdblBound.Dd k) ^ 4)⁻¹)⁻¹ :=
      inv_anti₀ (inv_pos.mpr h17pos) hαlow'
    rwa [inv_inv] at h
  have hle2 : α⁻¹ ≤ 17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724 := by
    refine le_trans hle1 ?_
    have hpow : (Sub69MdblBound.Dd k) ^ 4 ≤
        ((2 : ℝ) ^ 739 * (k : ℝ) ^ 181) ^ 4 :=
      pow_le_pow_left₀ hDdpos.le hDd 4
    have heq : ((2 : ℝ) ^ 739 * (k : ℝ) ^ 181) ^ 4 =
        (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [heq] at hpow
    calc 17 * (Sub69MdblBound.Dd k) ^ 4
        ≤ 17 * ((2 : ℝ) ^ 2956 * (k : ℝ) ^ 724) :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724 := by ring
  have hlog17 : Real.log (17 : ℝ) ≤ 5 := by
    have hle : (17 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 17) hle
    rw [Real.log_pow] at h
    push_cast at h
    have hlog2 := Sub447Scales.log_two_le_one442
    linarith
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 :=
    Real.log_nonneg (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := Sub447Scales.log_two_le_one442
  calc Real.log α⁻¹ ≤ Real.log (17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724) :=
        Real.log_le_log (inv_pos.mpr hαpos) hle2
    _ = Real.log 17 + 2956 * Real.log 2 + 724 * Real.log (k : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 724 hkpos.ne'),
          Real.log_mul (by norm_num) (pow_ne_zero 2956 (by norm_num)),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
    _ ≤ 724 * Real.log (k : ℝ) + 2961 := by linarith

/-- `log (2/α) ≤ 12001·k` (via Sub447 `log α⁻¹ ≤ 4000·H442`). -/
theorem log_two_alpha_le493 {k : ℕ} {α : ℝ} (hk2 : 2 ≤ k) (hk1 : 1 ≤ k)
    (hαpos : 0 < α)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) :
    Real.log (2 / α) ≤ 12001 * (k : ℝ) := by
  have hlogα := Sub447Scales.log_alpha_inv_le442 hk2 hαlow
  have hH := H442_le493 hk1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have heq : Real.log (2 / α) = Real.log 2 + Real.log α⁻¹ := by
    rw [Real.log_div (by norm_num) hαpos.ne', Real.log_inv]; ring
  rw [heq]
  have hlog2 := Sub447Scales.log_two_le_one442
  linarith

/-- **Existence of a minimal-scale even `p`** (crude bound):
some even `p` with `((4·2/α)^k)^3 ≤ 2^p` and `(p:ℝ) ≤ 300000·k²`.
(The sharp size is `p ≈ 3k·log2(8/α) ≤ 3k·(2963 + 724·log2 k)`;
the crude `4000·H442 ≤ 12000k` bound suffices at `k ≥ 2^88`.) -/
theorem exists_even_p_bound493 {k : ℕ} {α : ℝ} (hk2 : 2 ≤ k)
    (hαpos : 0 < α) (hαle1 : α ≤ 1)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) :
    ∃ p : ℕ, Even p ∧ ((4 * (2 / α)) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
      (p : ℝ) ≤ 300000 * (k : ℝ) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hH := H442_le493 hk1
  have hHpos : (0 : ℝ) < H442 k := H442_pos k
  have hlogαinv := Sub447Scales.log_alpha_inv_le442 hk2 hαlow
  have hlogAle : Real.log (8 / α) ≤ 3 + 4000 * H442 k := by
    have heq : Real.log (8 / α) = Real.log 8 + Real.log α⁻¹ := by
      have h8 : (8 : ℝ) / α = 8 * α⁻¹ := by rw [div_eq_mul_inv]
      rw [h8, Real.log_mul (by norm_num) (inv_ne_zero hαpos.ne')]
    have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
      have hle : (8 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hle
      rw [Real.log_pow] at h
      push_cast at h
      have hlog2 := Sub447Scales.log_two_le_one442
      linarith
    rw [heq]; linarith
  have hlogAnn : (0 : ℝ) ≤ Real.log (8 / α) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hαpos]; linarith
  set T : ℝ := 12 * (k : ℝ) * (3 + 4000 * H442 k) with hTdef
  have hTnn : (0 : ℝ) ≤ T := by rw [hTdef]; positivity
  set n0 : ℕ := ⌈T⌉₊ with hn0def
  have hn0ge : T ≤ (n0 : ℝ) := Nat.le_ceil T
  have hn0lt : (n0 : ℝ) < T + 1 := Nat.ceil_lt_add_one hTnn
  refine ⟨2 * n0 + 2, ⟨n0 + 1, by ring⟩, ?_, ?_⟩
  · -- `((4·2/α)^k)^3 ≤ 2^p` by exponentiating logs.
    have hApos : (0 : ℝ) < 8 / α := div_pos (by norm_num) hαpos
    have hpow_eq : ((4 * (2 / α)) ^ k) ^ 3 = (8 / α) ^ (3 * k) := by
      have h42 : 4 * (2 / α) = 8 / α := by ring
      rw [h42, ← pow_mul, mul_comm k 3]
    have hlog2ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hpge : T ≤ ((2 * n0 + 2 : ℕ) : ℝ) := by
      push_cast
      linarith [hn0ge]
    have hmain : (3 * (k : ℝ)) * Real.log (8 / α) ≤
        ((2 * n0 + 2 : ℕ) : ℝ) * Real.log 2 := by
      calc (3 * (k : ℝ)) * Real.log (8 / α)
          ≤ (6 * (k : ℝ)) * Real.log (8 / α) := by
            nlinarith [mul_nonneg hkpos.le hlogAnn]
        _ ≤ (6 * (k : ℝ)) * (3 + 4000 * H442 k) :=
            mul_le_mul_of_nonneg_left hlogAle (by positivity)
        _ = T * (1 / 2) := by rw [hTdef]; ring
        _ ≤ T * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2ge hTnn
        _ ≤ ((2 * n0 + 2 : ℕ) : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hpge (Real.log_nonneg (by norm_num))
    have e1 : (8 / α) ^ (3 * k) =
        Real.exp ((3 * (k : ℝ)) * Real.log (8 / α)) := by
      calc (8 / α) ^ (3 * k) = (Real.exp (Real.log (8 / α))) ^ (3 * k) := by
            rw [Real.exp_log hApos]
        _ = Real.exp (((3 * k : ℕ) : ℝ) * Real.log (8 / α)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp ((3 * (k : ℝ)) * Real.log (8 / α)) := by
            congr 1
            rw [Nat.cast_mul, Nat.cast_ofNat]
    have e2 : (2 : ℝ) ^ (2 * n0 + 2) =
        Real.exp (((2 * n0 + 2 : ℕ) : ℝ) * Real.log 2) := by
      calc (2 : ℝ) ^ (2 * n0 + 2) =
            (Real.exp (Real.log 2)) ^ (2 * n0 + 2) := by
            rw [Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
        _ = Real.exp (((2 * n0 + 2 : ℕ) : ℝ) * Real.log 2) := by
            rw [← Real.exp_nat_mul]
    rw [hpow_eq, e1, e2]
    exact Real.exp_le_exp.mpr hmain
  · have hkle2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
        _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hk1R hkpos.le
        _ = (k : ℝ) ^ 2 := by ring
    have hk1le2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
    have hcast : ((2 * n0 + 2 : ℕ) : ℝ) = 2 * (n0 : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hTle : T ≤ 12 * (k : ℝ) * (3 + 12000 * (k : ℝ)) := by
      rw [hTdef]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 4000 * H442 k ≤ 12000 * (k : ℝ) := by linarith [hH]
      linarith
    nlinarith [hn0lt, hTle, hkle2, hk1le2, hkpos.le, sq_nonneg ((k : ℝ))]

/-- Helper: `(2)^(88t) ≤ k^t` from `(2)^88 ≤ k`. -/
theorem pow88_le_pow493 {k : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (k : ℝ)) (t : ℕ) :
    (2 : ℝ) ^ (88 * t) ≤ (k : ℝ) ^ t := by
  calc (2 : ℝ) ^ (88 * t) = ((2 : ℝ) ^ 88) ^ t := by rw [pow_mul]
    _ ≤ (k : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hk88 t

/-! ## §3. `disc/γ0^e ≤ (2/α)^{e+1}` and the unified log bound -/

theorem disc_div_pow_le493 {e : ℕ} {α γ0 disc : ℝ}
    (hγ0 : 0 < γ0) (hαpos : 0 < α) (hγge : α / 2 ≤ γ0)
    (hdisc_le : disc ≤ γ0⁻¹) :
    disc / γ0 ^ e ≤ (2 / α) ^ (e + 1) := by
  have hinv : γ0⁻¹ ≤ 2 / α := by
    have h := inv_anti₀ (half_pos hαpos) hγge
    have heq : (α / 2)⁻¹ = 2 / α := inv_div α 2
    rwa [heq] at h
  calc disc / γ0 ^ e ≤ γ0⁻¹ / γ0 ^ e :=
        (div_le_div_iff_of_pos_right (pow_pos hγ0 e)).mpr hdisc_le
    _ = (γ0⁻¹) ^ (e + 1) := by
        rw [pow_succ, inv_pow, div_eq_mul_inv, mul_comm]
    _ ≤ (2 / α) ^ (e + 1) :=
        pow_le_pow_left₀ (inv_nonneg.mpr hγ0.le) hinv _

/-- **Unified numeric bound**: if `(e+1)·p'·log(2/α) ≤ 2^47·k^5`
(with `k ≥ 2^88`, `log|X0| ≥ k^13/4096`), then the diagonal lower
bound `(disc/γ0^e)^{p'}/|X0|^e` is `< 1`. -/
theorem diagLB_lt_one493 {k e p' : ℕ} {α γ0 disc c : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (k : ℝ)) (he : 1 ≤ e)
    (hγ0 : 0 < γ0) (hαpos : 0 < α) (hγge : α / 2 ≤ γ0)
    (hdiscpos : 0 < disc) (hdisc_le : disc ≤ γ0⁻¹)
    (hcpos : 0 < c) (hlogc : (k : ℝ) ^ 13 / 4096 ≤ Real.log c)
    (hLnn : 0 ≤ Real.log (2 / α))
    (hbound : ((e + 1 : ℕ) : ℝ) * (p' : ℝ) * Real.log (2 / α) ≤
      (2 : ℝ) ^ 47 * (k : ℝ) ^ 5) :
    (disc / γ0 ^ e) ^ p' / c ^ e < 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ 88) hk88
  have hγpowpos : (0 : ℝ) < disc / γ0 ^ e :=
    div_pos hdiscpos (pow_pos hγ0 e)
  have hle := disc_div_pow_le493 hγ0 hαpos hγge hdisc_le (e := e)
  have hlogle : Real.log (disc / γ0 ^ e) ≤
      ((e + 1 : ℕ) : ℝ) * Real.log (2 / α) := by
    calc Real.log (disc / γ0 ^ e) ≤ Real.log ((2 / α) ^ (e + 1)) :=
          Real.log_le_log hγpowpos hle
      _ = ((e + 1 : ℕ) : ℝ) * Real.log (2 / α) := by rw [Real.log_pow]
  have hlogLB : Real.log ((disc / γ0 ^ e) ^ p' / c ^ e) ≤
      ((e + 1 : ℕ) : ℝ) * (p' : ℝ) * Real.log (2 / α) -
        (e : ℝ) * ((k : ℝ) ^ 13 / 4096) := by
    rw [Real.log_div (pow_pos hγpowpos p').ne' (pow_pos hcpos e).ne',
      Real.log_pow, Real.log_pow]
    have h1 : (p' : ℝ) * Real.log (disc / γ0 ^ e) ≤
        (p' : ℝ) * (((e + 1 : ℕ) : ℝ) * Real.log (2 / α)) :=
      mul_le_mul_of_nonneg_left hlogle (Nat.cast_nonneg _)
    have h2 : (e : ℝ) * ((k : ℝ) ^ 13 / 4096) ≤ (e : ℝ) * Real.log c :=
      mul_le_mul_of_nonneg_left hlogc (Nat.cast_nonneg _)
    linarith [h1, h2]
  have hk8 : (2 : ℝ) ^ 704 ≤ (k : ℝ) ^ 8 := pow88_le_pow493 hk88 8
  have hk8key : (2 : ℝ) ^ 47 * (k : ℝ) ^ 5 < (k : ℝ) ^ 13 / 4096 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4096)]
    have h13 : (k : ℝ) ^ 13 = (k : ℝ) ^ 8 * (k : ℝ) ^ 5 := by rw [← pow_add]
    rw [h13]
    have heq : (2 : ℝ) ^ 47 * (k : ℝ) ^ 5 * 4096 =
        ((2 : ℝ) ^ 47 * 4096) * (k : ℝ) ^ 5 := by ring
    rw [heq]
    apply mul_lt_mul_of_pos_right _ (by positivity : (0 : ℝ) < (k : ℝ) ^ 5)
    calc (2 : ℝ) ^ 47 * 4096 = (2 : ℝ) ^ 59 := by
          rw [show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num, ← pow_add]
      _ < (2 : ℝ) ^ 704 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (k : ℝ) ^ 8 := hk8
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hk13nn : (0 : ℝ) ≤ (k : ℝ) ^ 13 / 4096 := by positivity
  have heterm : (k : ℝ) ^ 13 / 4096 ≤ (e : ℝ) * ((k : ℝ) ^ 13 / 4096) :=
    le_mul_of_one_le_left hk13nn heR
  have hlogneg : Real.log ((disc / γ0 ^ e) ^ p' / c ^ e) < 0 := by
    calc Real.log ((disc / γ0 ^ e) ^ p' / c ^ e)
        ≤ ((e + 1 : ℕ) : ℝ) * (p' : ℝ) * Real.log (2 / α) -
            (e : ℝ) * ((k : ℝ) ^ 13 / 4096) := hlogLB
      _ ≤ (2 : ℝ) ^ 47 * (k : ℝ) ^ 5 - (k : ℝ) ^ 13 / 4096 := by
          linarith [hbound, heterm]
      _ < 0 := by linarith [hk8key]
  have hpos : (0 : ℝ) < (disc / γ0 ^ e) ^ p' / c ^ e :=
    div_pos (pow_pos hγpowpos _) (pow_pos hcpos _)
  calc (disc / γ0 ^ e) ^ p' / c ^ e
      = Real.exp (Real.log ((disc / γ0 ^ e) ^ p' / c ^ e)) :=
        (Real.exp_log hpos).symm
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hlogneg
    _ = 1 := Real.exp_zero

/-! ## §4. Produced-scale sizes: `log|S| ≥ kf^13/2048`, `log|X0| ≥ kf^13/4096` -/

/-- **Produced scale for `S = X''.image f`** (Sub501 threshold route):
`2^88 ≤ kf` and `kf^13/2048 ≤ log|S|`. -/
theorem log_card_image493 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    (2 : ℝ) ^ 88 ≤ (kf : ℝ) ∧
      (kf : ℝ) ^ 13 / 2048 ≤ Real.log ((X''.image f).card : ℝ) ∧
      (0 : ℝ) < ((X''.image f).card : ℝ) := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    hXpne, hthrXp, _hXsub, hhalf, _hf0, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  obtain ⟨_hkpos, _hXY, _h0Y, _h3k, _hYpos, _hno, _hnear, _hdiff, _hdle,
    _hraw, hkbig0⟩ := hdata
  obtain ⟨hk2, hk88⟩ :=
    Sub501Ytransfer.two_le_and_two_pow88_of_hkbig485 hkbig0
  have hk1 : 1 ≤ kf := by omega
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hC1pos : (0 : ℝ) < Sub69MdblBound.C1 :=
    lt_of_lt_of_le zero_lt_one Sub69MdblBound.C1_ge_one
  have hXppos : (0 : ℝ) < (Xp.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXpne
  have hX''pos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hSpos : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    rw [hScard]; exact hX''pos
  -- Denominator and threshold bounds.
  set Dden : ℝ := 2 * 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 with hDdendef
  have hDdenpos : (0 : ℝ) < Dden := by
    rw [hDdendef]
    positivity
  have hthr_le : oneThirteenthThreshold (1 / 1024) kf ≤ Dden * (X''.card : ℝ) := by
    have hXp_le2 : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by linarith [hhalf]
    have hcoeffnn : (0 : ℝ) ≤ 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 := by
      positivity
    calc oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 * (Xp.card : ℝ) :=
          hthrXp
      _ ≤ 691200 * (Sub69MdblBound.C1) ^ 2 * (kf : ℝ) ^ 29 *
            (2 * (X''.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXp_le2 hcoeffnn
      _ = Dden * (X''.card : ℝ) := by rw [hDdendef]; ring
  have hlogthr_ge : (kf : ℝ) ^ 13 / 1024 ≤
      Real.log (oneThirteenthThreshold (1 / 1024) kf) := by
    unfold oneThirteenthThreshold
    rw [Real.log_exp]
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (kf : ℝ)) :=
      Real.log_nonneg (by linarith [hk1R])
    have hfac : (1 : ℝ) ≤ (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
      one_le_pow₀ (by linarith)
    calc (kf : ℝ) ^ 13 / 1024 = (1 / 1024) * (kf : ℝ) ^ 13 * 1 := by ring
      _ ≤ (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
  have hlogdenom_le : Real.log Dden ≤ 148 * (kf : ℝ) := by
    have hDd_eq : Real.log Dden =
        Real.log (2 * 691200 : ℝ) + 2 * Real.log (Sub69MdblBound.C1) +
          29 * Real.log (kf : ℝ) := by
      have hc1ne : (Sub69MdblBound.C1 : ℝ) ≠ 0 := hC1pos.ne'
      have hkfne : (kf : ℝ) ≠ 0 := hkpos.ne'
      have h1ne : ((2 * 691200 * (Sub69MdblBound.C1) ^ 2 : ℝ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hc1ne)
      rw [hDdendef, Real.log_mul h1ne (pow_ne_zero 29 hkfne),
        Real.log_mul (by norm_num) (pow_ne_zero 2 hc1ne),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hlog1382400 : Real.log (2 * 691200 : ℝ) ≤ 21 := by
      have hle : (2 * 691200 : ℝ) ≤ (2 : ℝ) ^ 21 := by norm_num
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 * 691200) hle
      rw [Real.log_pow] at h
      push_cast at h
      have hlog2 := Sub447Scales.log_two_le_one442
      linarith
    have hlogk_le : Real.log (kf : ℝ) ≤ (kf : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hkpos) (by linarith)
    have hC1log := Sub69MdblBound.log_C1_le_49
    rw [hDd_eq]
    linarith [hlog1382400, hC1log, hlogk_le, hk1R]
  have hlogX'' : (kf : ℝ) ^ 13 / 1024 - 148 * (kf : ℝ) ≤
      Real.log ((X''.image f).card : ℝ) := by
    have hthrpos : (0 : ℝ) < oneThirteenthThreshold (1 / 1024) kf :=
      Real.exp_pos _
    have hle : oneThirteenthThreshold (1 / 1024) kf / Dden ≤
        ((X''.image f).card : ℝ) := by
      rw [hScard, div_le_iff₀ hDdenpos]
      calc oneThirteenthThreshold (1 / 1024) kf
          ≤ Dden * (X''.card : ℝ) := hthr_le
        _ = (X''.card : ℝ) * Dden := by ring
    have h1 := Real.log_le_log (div_pos hthrpos hDdenpos) hle
    rw [Real.log_div hthrpos.ne' hDdenpos.ne'] at h1
    linarith [hlogthr_ge, hlogdenom_le, h1]
  have hk12 : (2 : ℝ) ^ 1056 ≤ (kf : ℝ) ^ 12 := pow88_le_pow493 hk88 12
  have h148lt : (148 : ℝ) < (kf : ℝ) ^ 12 / 2048 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2048)]
    calc (148 : ℝ) * 2048 < (2 : ℝ) ^ 19 := by norm_num
      _ ≤ (2 : ℝ) ^ 1056 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (kf : ℝ) ^ 12 := hk12
  have h148k : 148 * (kf : ℝ) ≤ (kf : ℝ) ^ 13 / 2048 := by
    have h13 : (kf : ℝ) ^ 13 = (kf : ℝ) ^ 12 * (kf : ℝ) := by rw [pow_succ]
    calc 148 * (kf : ℝ) ≤ ((kf : ℝ) ^ 12 / 2048) * (kf : ℝ) :=
          mul_le_mul_of_nonneg_right h148lt.le hkpos.le
      _ = (kf : ℝ) ^ 13 / 2048 := by rw [h13]; ring
  have hlogS : (kf : ℝ) ^ 13 / 2048 ≤ Real.log ((X''.image f).card : ℝ) := by
    linarith [hlogX'', h148k]
  exact ⟨hk88, hlogS, hSpos⟩

/-- **Piece size at a good shift** (Sub515 `bohr488_card_ge` +
`exp_bound488`, single piece): `kf^13/4096 ≤ log|X0|`. -/
theorem log_card_piece493 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000)
    (x0 : ZMod N)
    (hdens0 : alpha488 (X''.image f) / 2 ≤
      dens488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) :
    (kf : ℝ) ^ 13 / 4096 ≤
      Real.log ((piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0).card : ℝ) := by
  obtain ⟨hk88, hlogS, hSpos⟩ := log_card_image493 hprod hf
  have hk2 : 2 ≤ kf := by
    have h2le88 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ 88 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_one] at h2le88
    have : (2 : ℝ) ≤ (kf : ℝ) := le_trans h2le88 hk88
    exact_mod_cast this
  have hk1 : 1 ≤ kf := by omega
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set S : Finset (ZMod N) := X''.image f with hSdef
  set B : Finset (ZMod N) := bohrSet Γ (rho488 kf) with hBdef
  set X0 : Finset (ZMod N) := piece488 S B x0 with hX0def
  set α : ℝ := alpha488 S with hαdef
  have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos)
  have hαpos : 0 < α := alpha488_pos hSne
  have hρpos : 0 < rho488 kf := rho488_pos (by omega)
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hdens0' : α / 2 ≤ ((X0.card : ℝ)) / (B.card : ℝ) := hdens0
  have hX0ge : α * (B.card : ℝ) / 2 ≤ (X0.card : ℝ) := by
    have hmul := (le_div_iff₀ hBcardpos).mp hdens0'
    have e : α * (B.card : ℝ) / 2 = (α / 2) * (B.card : ℝ) := by ring
    rw [e]; exact hmul
  obtain ⟨_, hexp608⟩ := exp_bound488 (N := N) hk1 hΓcard
  have hBge : (N : ℝ) * Real.exp (-(608000 * (H442 kf) ^ 2)) ≤ (B.card : ℝ) := by
    calc (N : ℝ) * Real.exp (-(608000 * (H442 kf) ^ 2))
        ≤ (N : ℝ) * ((rho488 kf / 10) ^ Γ.card) :=
          mul_le_mul_of_nonneg_left hexp608 (Nat.cast_nonneg _)
      _ = ((rho488 kf / 10) ^ Γ.card) * (N : ℝ) := by ring
      _ ≤ (B.card : ℝ) := bohr488_card_ge hk1
  have hαN : α * (N : ℝ) = (S.card : ℝ) := by
    rw [hαdef]
    unfold alpha488
    field_simp [hNpos.ne']
  have hX0ge2 : (S.card : ℝ) * Real.exp (-(608000 * (H442 kf) ^ 2)) / 2 ≤
      (X0.card : ℝ) := by
    calc (S.card : ℝ) * Real.exp (-(608000 * (H442 kf) ^ 2)) / 2
        = α * ((N : ℝ) * Real.exp (-(608000 * (H442 kf) ^ 2))) / 2 := by
          rw [← hαN]; ring
      _ ≤ α * (B.card : ℝ) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBge hαpos.le) (by norm_num)
      _ ≤ (X0.card : ℝ) := hX0ge
  have hpos2 : (0 : ℝ) < (S.card : ℝ) *
      Real.exp (-(608000 * (H442 kf) ^ 2)) / 2 := by
    positivity
  have hlogX0ge : Real.log (S.card : ℝ) - (608000 * (H442 kf) ^ 2) - Real.log 2 ≤
      Real.log (X0.card : ℝ) := by
    have h1 := Real.log_le_log hpos2 hX0ge2
    have hlogeq : Real.log ((S.card : ℝ) *
        Real.exp (-(608000 * (H442 kf) ^ 2)) / 2) =
        Real.log (S.card : ℝ) - (608000 * (H442 kf) ^ 2) - Real.log 2 := by
      rw [Real.log_div (mul_ne_zero hSpos.ne' (Real.exp_pos _).ne') (by norm_num),
        Real.log_mul hSpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rwa [hlogeq] at h1
  -- `608000·H² ≤ kf^13/8192` and `kf^13/8192 ≥ 1`.
  have hHle : H442 kf ≤ 3 * (kf : ℝ) := H442_le493 hk1
  have hHnn : (0 : ℝ) ≤ H442 kf := (H442_pos kf).le
  have hTle1 : 608000 * (H442 kf) ^ 2 ≤ 10000000 * (kf : ℝ) ^ 2 := by
    calc 608000 * (H442 kf) ^ 2 ≤ 608000 * (3 * (kf : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hHnn hHle 2) (by norm_num)
      _ = 5472000 * (kf : ℝ) ^ 2 := by ring
      _ ≤ 10000000 * (kf : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hk11 : (2 : ℝ) ^ 968 ≤ (kf : ℝ) ^ 11 := pow88_le_pow493 hk88 11
  have hTle2 : 10000000 * (kf : ℝ) ^ 2 ≤ (kf : ℝ) ^ 13 / 8192 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8192)]
    have hconst : (8192 * 10000000 : ℝ) ≤ (kf : ℝ) ^ 11 := by
      calc (8192 * 10000000 : ℝ) ≤ (2 : ℝ) ^ 37 := by norm_num
        _ ≤ (2 : ℝ) ^ 968 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ (kf : ℝ) ^ 11 := hk11
    calc 10000000 * (kf : ℝ) ^ 2 * 8192
        = (8192 * 10000000) * (kf : ℝ) ^ 2 := by ring
      _ ≤ (kf : ℝ) ^ 11 * (kf : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (kf : ℝ) ^ 13 := by rw [← pow_add]
  have hk13ge : (8192 : ℝ) ≤ (kf : ℝ) ^ 13 := by
    have hk13 : (2 : ℝ) ^ 1144 ≤ (kf : ℝ) ^ 13 := pow88_le_pow493 hk88 13
    calc (8192 : ℝ) = (2 : ℝ) ^ 13 := by norm_num
      _ ≤ (2 : ℝ) ^ 1144 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (kf : ℝ) ^ 13 := hk13
  have hlog2le1 : Real.log 2 ≤ 1 := Sub447Scales.log_two_le_one442
  have hTle : 608000 * (H442 kf) ^ 2 ≤ (kf : ℝ) ^ 13 / 8192 :=
    le_trans hTle1 hTle2
  -- Combine: `log|X0| ≥ kf^13/2048 − kf^13/8192 − 1 ≥ kf^13/4096`.
  have hScard_eq : (S.card : ℝ) = ((X''.image f).card : ℝ) := rfl
  rw [hScard_eq] at hlogS
  have hgoal : (kf : ℝ) ^ 13 / 4096 ≤ Real.log (X0.card : ℝ) := by
    have hk13nn : (0 : ℝ) ≤ (kf : ℝ) ^ 13 := by positivity
    linarith [hlogX0ge, hlogS, hTle, hlog2le1, hk13ge]
  exact hgoal

/-! ## §5. The produced-scale verdict at both Mom exponents -/

/-- **Diagonal does not refute at produced scale.** At a produced tuple
with the Sub515 `Γ`, a good shift `x0`, `γ0 ≥ α/2`, and the minimal-scale
even `p` of §2: the diagonal lower bound of §1 is `≤` the averaged Gram
moment **and** `< 1 ≤` both right-hand sides, at `m = 2`
(`p' = 9216·kf²·(p+1)`, RHS `(1+ε)^{p'}`, `2^{p+1}`) and at `m = 2kf`
(`p' = kf·p`, RHS `(1+ε)^{p'}`, `2^{kf·p}`). -/
theorem diagLB_lt493 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000)
    (x0 : ZMod N)
    (hdens0 : alpha488 (X''.image f) / 2 ≤
      dens488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
    {εeq : ℝ} (hε0 : 0 ≤ εeq) :
    ∃ p : ℕ, Even p ∧
      ((4 * (2 / alpha488 (X''.image f))) ^ kf) ^ 3 ≤ (2 : ℝ) ^ p ∧
      (p : ℝ) ≤ 300000 * (kf : ℝ) ^ 2 ∧
      (discNorm442 (bohrSet Γ (rho488 kf))
          (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) /
        (gamma0of (bohrSet Γ (rho488 kf))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) ^ (2 - 1)) ^
        (9216 * kf ^ 2 * (p + 1)) /
        ((piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0).card : ℝ) ^ (2 - 1) ≤
        weightedExpect uniformWeight
          (fun xs : Fin 2 → ↥(piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) =>
            (gram492 (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
              (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
              (gamma0of (bohrSet Γ (rho488 kf))
                (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) xs) ^
              (9216 * kf ^ 2 * (p + 1))) ∧
      (discNorm442 (bohrSet Γ (rho488 kf))
          (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) /
        (gamma0of (bohrSet Γ (rho488 kf))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) ^ (2 - 1)) ^
        (9216 * kf ^ 2 * (p + 1)) /
        ((piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0).card : ℝ) ^ (2 - 1) <
        (1 + εeq) ^ (9216 * kf ^ 2 * (p + 1)) ∧
      (discNorm442 (bohrSet Γ (rho488 kf))
          (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) /
        (gamma0of (bohrSet Γ (rho488 kf))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) ^ (2 - 1)) ^
        (9216 * kf ^ 2 * (p + 1)) /
        ((piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0).card : ℝ) ^ (2 - 1) <
        (2 : ℝ) ^ (p + 1) ∧
      (discNorm442 (bohrSet Γ (rho488 kf))
          (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) /
        (gamma0of (bohrSet Γ (rho488 kf))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) ^ (2 * kf - 1)) ^
        (kf * p) /
        ((piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0).card : ℝ) ^ (2 * kf - 1) ≤
        weightedExpect uniformWeight
          (fun xs : Fin (2 * kf) → ↥(piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) =>
            (gram492 (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
              (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
              (gamma0of (bohrSet Γ (rho488 kf))
                (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) xs) ^
              (kf * p)) ∧
      (discNorm442 (bohrSet Γ (rho488 kf))
          (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) /
        (gamma0of (bohrSet Γ (rho488 kf))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) ^ (2 * kf - 1)) ^
        (kf * p) /
        ((piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0).card : ℝ) ^ (2 * kf - 1) <
        (1 + εeq) ^ (kf * p) ∧
      (discNorm442 (bohrSet Γ (rho488 kf))
          (W0of (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0) /
        (gamma0of (bohrSet Γ (rho488 kf))
          (piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0)) ^ (2 * kf - 1)) ^
        (kf * p) /
        ((piece488 (X''.image f) (bohrSet Γ (rho488 kf)) x0).card : ℝ) ^ (2 * kf - 1) <
        (2 : ℝ) ^ (kf * p) := by
  have hprod' := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    hXpne, _hthrXp, _hXsub, hhalf, _hf0, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  obtain ⟨_hkpos, _hXY, _h0Y, _h3k, _hYpos, _hno, _hnear, _hdiff, _hdle,
    _hraw, hkbig0⟩ := hdata
  obtain ⟨hk2, hk88⟩ :=
    Sub501Ytransfer.two_le_and_two_pow88_of_hkbig485 hkbig0
  have hk1 : 1 ≤ kf := by omega
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  set S : Finset (ZMod N) := X''.image f with hSdef
  set B : Finset (ZMod N) := bohrSet Γ (rho488 kf) with hBdef
  set X0 : Finset (ZMod N) := piece488 S B x0 with hX0def
  set α : ℝ := alpha488 S with hαdef
  set γ0 : ℝ := gamma0of B X0 with hγ0def
  set disc : ℝ := discNorm442 B (W0of X0) X0 X0 with hdiscdef
  have hXppos : (0 : ℝ) < (Xp.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXpne
  have hX''pos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
  have hX''ne : X''.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX''pos)
  have hSne : S.Nonempty := Finset.Nonempty.image hX''ne f
  have hαpos : 0 < α := alpha488_pos hSne
  have hαle1 : α ≤ 1 := alpha488_le_one S
  have hαlow : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ α :=
    (Sub503Transfer.density17_of_produced486 hprod').2
  have hρpos : 0 < rho488 kf := rho488_pos (by omega)
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hdens0' : α / 2 ≤ ((X0.card : ℝ)) / (B.card : ℝ) := hdens0
  have hX0pos : (0 : ℝ) < (X0.card : ℝ) := by
    have hmul := (le_div_iff₀ hBcardpos).mp hdens0'
    have hpos : (0 : ℝ) < (α / 2) * (B.card : ℝ) := by positivity
    linarith [hmul, hpos]
  have hX0ne : X0.Nonempty := Finset.card_pos.mp (by exact_mod_cast hX0pos)
  have hγge : α / 2 ≤ γ0 := by
    have hγ0eq : γ0 = ((X0.card : ℝ)) / (B.card : ℝ) := by
      rw [hγ0def]
      unfold gamma0of
      rw [W0of_card489 hNodd X0]
    rw [hγ0eq]
    exact hdens0'
  have hγ0pos : 0 < γ0 := lt_of_lt_of_le (half_pos hαpos) hγge
  have hγ0eqd : γ0 = ((W0of X0).card : ℝ) / (B.card : ℝ) := rfl
  have hdiscpos : 0 < disc := disc_pos493 hγ0eqd hγ0pos hX0ne
  have hdisc_le : disc ≤ γ0⁻¹ := disc_le_inv493 hγ0eqd hγ0pos hX0ne
  have hL : Real.log (2 / α) ≤ 12001 * (kf : ℝ) :=
    log_two_alpha_le493 hk2 hk1 hαpos hαlow
  have hLnn : (0 : ℝ) ≤ Real.log (2 / α) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hαpos]; linarith [hαle1]
  have hlogX : (kf : ℝ) ^ 13 / 4096 ≤ Real.log (X0.card : ℝ) :=
    log_card_piece493 hprod' hf hΓcard x0 hdens0
  obtain ⟨p, hpeven, hpcond, hpbound⟩ :=
    exists_even_p_bound493 hk2 hαpos hαle1 hαlow
  refine ⟨p, hpeven, hpcond, hpbound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact diagLB_le493 hNodd hγ0eqd hγ0pos hX0ne (by norm_num) _
  · -- `m = 2`: diagonal `< 1 ≤ (1+ε)^{p'}`.
    have hlt1 : (disc / γ0 ^ (2 - 1)) ^ (9216 * kf ^ 2 * (p + 1)) /
        (X0.card : ℝ) ^ (2 - 1) < 1 := by
      apply diagLB_lt_one493 hk88 (by norm_num) hγ0pos hαpos hγge
        hdiscpos hdisc_le hX0pos hlogX hLnn
      have hp'cast : ((9216 * kf ^ 2 * (p + 1) : ℕ) : ℝ) ≤
          3000000000 * (kf : ℝ) ^ 4 := by
        have hcast : ((9216 * kf ^ 2 * (p + 1) : ℕ) : ℝ) =
            9216 * (kf : ℝ) ^ 2 * ((p : ℝ) + 1) := by push_cast; ring
        rw [hcast]
        have hk2ge1 : (1 : ℝ) ≤ (kf : ℝ) ^ 2 := one_le_pow₀ hk1R
        calc 9216 * (kf : ℝ) ^ 2 * ((p : ℝ) + 1)
            ≤ 9216 * (kf : ℝ) ^ 2 * (300000 * (kf : ℝ) ^ 2 + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith [hpbound]
          _ ≤ 9216 * (kf : ℝ) ^ 2 * (300001 * (kf : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith [hk2ge1]
          _ = 2764809216 * (kf : ℝ) ^ 4 := by ring
          _ ≤ 3000000000 * (kf : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have he1 : (((2 - 1) + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [he1]
      calc (2 : ℝ) * ((9216 * kf ^ 2 * (p + 1) : ℕ) : ℝ) * Real.log (2 / α)
          ≤ 2 * (3000000000 * (kf : ℝ) ^ 4) * (12001 * (kf : ℝ)) := by
            apply mul_le_mul _ hL hLnn (by positivity)
            exact mul_le_mul_of_nonneg_left hp'cast (by norm_num)
        _ = 72006000000000 * (kf : ℝ) ^ 5 := by ring
        _ ≤ (2 : ℝ) ^ 47 * (kf : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_lt_of_le hlt1 (one_le_pow₀ (by linarith [hε0] : (1 : ℝ) ≤ 1 + εeq))
  · -- `m = 2`: diagonal `< 1 ≤ 2^{p+1}`.
    have hlt1 : (disc / γ0 ^ (2 - 1)) ^ (9216 * kf ^ 2 * (p + 1)) /
        (X0.card : ℝ) ^ (2 - 1) < 1 := by
      apply diagLB_lt_one493 hk88 (by norm_num) hγ0pos hαpos hγge
        hdiscpos hdisc_le hX0pos hlogX hLnn
      have hp'cast : ((9216 * kf ^ 2 * (p + 1) : ℕ) : ℝ) ≤
          3000000000 * (kf : ℝ) ^ 4 := by
        have hcast : ((9216 * kf ^ 2 * (p + 1) : ℕ) : ℝ) =
            9216 * (kf : ℝ) ^ 2 * ((p : ℝ) + 1) := by push_cast; ring
        rw [hcast]
        have hk2ge1 : (1 : ℝ) ≤ (kf : ℝ) ^ 2 := one_le_pow₀ hk1R
        calc 9216 * (kf : ℝ) ^ 2 * ((p : ℝ) + 1)
            ≤ 9216 * (kf : ℝ) ^ 2 * (300000 * (kf : ℝ) ^ 2 + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith [hpbound]
          _ ≤ 9216 * (kf : ℝ) ^ 2 * (300001 * (kf : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith [hk2ge1]
          _ = 2764809216 * (kf : ℝ) ^ 4 := by ring
          _ ≤ 3000000000 * (kf : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have he1 : (((2 - 1) + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [he1]
      calc (2 : ℝ) * ((9216 * kf ^ 2 * (p + 1) : ℕ) : ℝ) * Real.log (2 / α)
          ≤ 2 * (3000000000 * (kf : ℝ) ^ 4) * (12001 * (kf : ℝ)) := by
            apply mul_le_mul _ hL hLnn (by positivity)
            exact mul_le_mul_of_nonneg_left hp'cast (by norm_num)
        _ = 72006000000000 * (kf : ℝ) ^ 5 := by ring
        _ ≤ (2 : ℝ) ^ 47 * (kf : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_lt_of_le hlt1 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · exact diagLB_le493 hNodd hγ0eqd hγ0pos hX0ne (by omega) _
  · -- `m = 2kf`: diagonal `< 1 ≤ (1+ε)^{kf·p}`.
    have hlt1 : (disc / γ0 ^ (2 * kf - 1)) ^ (kf * p) /
        (X0.card : ℝ) ^ (2 * kf - 1) < 1 := by
      apply diagLB_lt_one493 hk88 (by omega) hγ0pos hαpos hγge
        hdiscpos hdisc_le hX0pos hlogX hLnn
      have hp'cast : ((kf * p : ℕ) : ℝ) ≤ 300000 * (kf : ℝ) ^ 3 := by
        have hcast : ((kf * p : ℕ) : ℝ) = (kf : ℝ) * (p : ℝ) := by push_cast; ring
        rw [hcast]
        calc (kf : ℝ) * (p : ℝ) ≤ (kf : ℝ) * (300000 * (kf : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hpbound hkpos.le
          _ = 300000 * (kf : ℝ) ^ 3 := by ring
      have he1 : (((2 * kf - 1) + 1 : ℕ) : ℝ) = 2 * (kf : ℝ) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * kf)]
        push_cast; ring
      rw [he1]
      calc (2 * (kf : ℝ)) * ((kf * p : ℕ) : ℝ) * Real.log (2 / α)
          ≤ (2 * (kf : ℝ)) * (300000 * (kf : ℝ) ^ 3) * (12001 * (kf : ℝ)) := by
            apply mul_le_mul _ hL hLnn (by positivity)
            exact mul_le_mul_of_nonneg_left hp'cast (by positivity)
        _ = 7200600000 * (kf : ℝ) ^ 5 := by ring
        _ ≤ (2 : ℝ) ^ 47 * (kf : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_lt_of_le hlt1 (one_le_pow₀ (by linarith [hε0] : (1 : ℝ) ≤ 1 + εeq))
  · -- `m = 2kf`: diagonal `< 1 ≤ 2^{kf·p}`.
    have hlt1 : (disc / γ0 ^ (2 * kf - 1)) ^ (kf * p) /
        (X0.card : ℝ) ^ (2 * kf - 1) < 1 := by
      apply diagLB_lt_one493 hk88 (by omega) hγ0pos hαpos hγge
        hdiscpos hdisc_le hX0pos hlogX hLnn
      have hp'cast : ((kf * p : ℕ) : ℝ) ≤ 300000 * (kf : ℝ) ^ 3 := by
        have hcast : ((kf * p : ℕ) : ℝ) = (kf : ℝ) * (p : ℝ) := by push_cast; ring
        rw [hcast]
        calc (kf : ℝ) * (p : ℝ) ≤ (kf : ℝ) * (300000 * (kf : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hpbound hkpos.le
          _ = 300000 * (kf : ℝ) ^ 3 := by ring
      have he1 : (((2 * kf - 1) + 1 : ℕ) : ℝ) = 2 * (kf : ℝ) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * kf)]
        push_cast; ring
      rw [he1]
      calc (2 * (kf : ℝ)) * ((kf * p : ℕ) : ℝ) * Real.log (2 / α)
          ≤ (2 * (kf : ℝ)) * (300000 * (kf : ℝ) ^ 3) * (12001 * (kf : ℝ)) := by
            apply mul_le_mul _ hL hLnn (by positivity)
            exact mul_le_mul_of_nonneg_left hp'cast (by positivity)
        _ = 7200600000 * (kf : ℝ) ^ 5 := by ring
        _ ≤ (2 : ℝ) ^ 47 * (kf : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_lt_of_le hlt1 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-! ## §6. Literal `∀ p'` MomentKM492avg: false when `γ0(1+ε) < discNorm` -/

/-- **Conditional refutation of the literal `∀ p'` interface**:
if `γ0·(1+εeq) < discNorm` (i.e. `discNorm/γ0 > 1+εeq`), then
Sub536 `MomentKM492avg` (quantified over all `p'`) is false: choose
`p'` with `((discNorm/γ0)/(1+εeq))^{p'} > |X0|`.  This hypothesis is
the equidistributed-piece regime `γ0 ≪ discNorm ≈ 1`; it is **not**
in-tree at a good shift (only `γ0 ≥ α/2` is). -/
theorem not_momentKM492avg_of_disc_gt493 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    {B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (hε0 : 0 ≤ εeq)
    (hratio : γ0 * (1 + εeq) < discNorm442 B0 (W0of X0) X0 X0) :
    ¬ MomentKM492avg (k := k) X0 (W0of X0) γ0 εeq := by
  intro hAvg
  have hcpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  have h1εpos : (0 : ℝ) < 1 + εeq := by linarith
  set R : ℝ := (discNorm442 B0 (W0of X0) X0 X0 / γ0) / (1 + εeq) with hRdef
  have hR1 : (1 : ℝ) < R := by
    rw [hRdef, lt_div_iff₀ h1εpos, lt_div_iff₀ hγ0]
    calc (1 : ℝ) * (1 + εeq) * γ0 = γ0 * (1 + εeq) := by ring
      _ < discNorm442 B0 (W0of X0) X0 X0 := hratio
  obtain ⟨p', hp'⟩ := pow_unbounded_of_one_lt (X0.card : ℝ) hR1
  have hAvg' := hAvg 2 (Or.inl rfl) p'
  have hdiag := diagLB_le493 hNodd hγ0eq hγ0 hX0 (by norm_num : 0 < 2) p'
  have hgt : (1 + εeq) ^ p' <
      (discNorm442 B0 (W0of X0) X0 X0 / γ0 ^ (2 - 1)) ^ p' /
        (X0.card : ℝ) ^ (2 - 1) := by
    have h2m1 : (2 - 1 : ℕ) = 1 := by norm_num
    rw [h2m1]
    simp only [pow_one]
    rw [lt_div_iff₀ hcpos]
    have hRp : (X0.card : ℝ) < R ^ p' := hp'
    rw [hRdef, div_pow] at hRp
    rw [lt_div_iff₀ (pow_pos h1εpos p')] at hRp
    calc (1 + εeq) ^ p' * (X0.card : ℝ)
        = (X0.card : ℝ) * (1 + εeq) ^ p' := by ring
      _ < (discNorm442 B0 (W0of X0) X0 X0 / γ0) ^ p' := hRp
  have hdiag2 : (discNorm442 B0 (W0of X0) X0 X0 / γ0 ^ (2 - 1)) ^ p' /
      (X0.card : ℝ) ^ (2 - 1) ≤
      weightedExpect uniformWeight
        (fun xs : Fin 2 → ↥X0 => (gram492 X0 (W0of X0) γ0 xs) ^ p') := hdiag
  linarith [hAvg', hdiag2, hgt]

end

#print axioms avg_rowMean_eq_disc493
#print axioms diagLB_le493
#print axioms log_inv_alpha_le_sharp493
#print axioms exists_even_p_bound493
#print axioms log_card_piece493
#print axioms diagLB_lt493
#print axioms not_momentKM492avg_of_disc_gt493

end Erdos787Analytic.Sub540Moment2
