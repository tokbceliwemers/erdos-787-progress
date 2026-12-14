import Erdos787Analytic.Sub439C2Audit
import Erdos787Analytic.Sub441GraphInd
import Erdos787Analytic.Sub436Prefix435

/-!
# Sub442: G2k gain (R = 2k, s = kp) modulo `Sampler438`, and width ledger

Scratch only: `C:\Temp\opencode\sub442_g2k.lean`.
Namespace `Erdos787Analytic.Sub445G2k`.
Verify with `lake env lean C:\Temp\opencode\sub442_g2k.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`. No `lake build`.

## Parameter mapping from Sub439 `c2_gain438` (C2) to `g2k_gain442` (G2k)

|  | C2 (Sub439) | G2k (here) |
|---|---|---|
| grid rows `R` | `2` | `2 * k` |
| grid exponent `s` | `d * (p + 1)` | `k * p` |
| test threshold | `2^(p + 1)` (Sub441 `hC2`) | `2^(k * p)` (Sub441 `hG2k`) |
| `L_prefix` | `2^(p/2) - 1` | `2^(p/2) - 1` (unchanged) |
| `(1 + L_prefix)^R` | `2^p ≤ 2^(p+1)` | `2^(k p)` exactly (`g2k_threshold442`) |
| moment output | `> 2^(p/2) - 1` | `> 2^(p/2) - 1` (unchanged) |
| root gain (`gain_root438`) | `1 + (log 2) p / (8s)` | `1 + (log 2) / (8k)` since `p / s = 1 / k` |
| final density gain | `1 + (log 2) / (32 d)` | `1 + (log 2) / (32 k)` (`gain_k442` replaces `gain_d438`) |
| sampler loss bound `δs` | `≤ (log 2) p / (32 s)` | same verbatim form at `s = k p`, i.e. `≤ (log 2) / (32 k)` |

Sub441 normalisation check: with `G = 2^(1/(2k))` (rpow),
`G^((2k)(kp)) = 2^(kp)` is exactly `Sub441GraphInd.G438_pow_eq`, the
identity used in `two_sided438`'s `hG2k` hypothesis
(`uniformGridRawMoment (2k) (kp) Fij ≤ 2^(kp)`).  Failure is the strict
reverse inequality, fed to `Sub436Prefix435.grid_to_set` at the exact
threshold (`g2k_test_form442`).

`Sampler442` below is a verbatim copy of Sub439's `Sampler438`
(`sampler442_iff_sampler438` is `Iff.rfl`); it is a hypothesis, not proved.
In `g2k_gain442` it is quantified over all `T ⊆ X'_j` because the thin
endpoint `T` is an *output* of `grid_to_set`, not an input.

Width: `width442` bounds `log (|X'_j| / |T|) ≤ 2k (Cγ H + log 2)`
(indeed `≤ 2k · Cγ · H`) from `|T| / |X'_j| ≥ γ^(2k)` and the invariant
`Gam442 : γ ≥ exp (-(Cγ · H))`, with `H442 k := log (2k) + 1 ≥ 1`.
`width442_total` is the ledger: `steps` steps at that per-step cost cost
`≤ Ctot · k² · H²` in total log width, given `steps ≤ Csteps · k · H`
(the `O(kH)` step count from the `Ω(1/k)` gain; `steps442_budget`
formalises the conversion from a log-budget inequality).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub439C2Audit
open Classical

namespace Erdos787Analytic.Sub445G2k

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The G2k threshold and the Sub441 `G = 2^(1/(2k))` test form -/

/-- `L_prefix = 2^(p/2) - 1 ≥ 0`. -/
theorem lprefix_nonneg442 {p : ℕ} :
    0 ≤ (2 : ℝ) ^ ((p : ℝ) / 2) - 1 := by
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  linarith

/-- **Exact G2k threshold.**  With `L_prefix = 2^(p/2) - 1`,
`(1 + L_prefix)^(2k) = (2^(p/2))^(2k) = 2^(k p)`: the grid failure
`uniformGridRawMoment (2k) (kp) F > 2^(kp)` is exactly the hypothesis
`(1 + L_prefix)^R < uniformGridRawMoment R s (normalized …)` of
`Sub436Prefix435.grid_to_set` at `R = 2k`, `s = kp`. -/
theorem g2k_threshold442 {k p : ℕ} :
    (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ (2 * k) = (2 : ℝ) ^ (k * p) := by
  have h1 : (1 : ℝ) + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1) = (2 : ℝ) ^ ((p : ℝ) / 2) := by
    ring
  rw [h1, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / 2)) (2 * k),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast (2 : ℝ) (k * p)]
  congr 1
  push_cast
  ring

/-- **Sub441 normalisation.**  `G = 2^(1/(2k))` (rpow) satisfies
`G^((2k)·(kp)) = 2^(kp)`, i.e. the `G2k` test in `two_sided438`
(`hG2k : uniformGridRawMoment (2k) (kp) (Fij i j) ≤ 2^(kp)`) is the
`G^((2k)(kp))` bound of the graph induction.  This is
`Sub441GraphInd.G438_pow_eq` verbatim. -/
theorem g2k_G_pow442 {k p : ℕ} (hk : 0 < k) :
    ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ^ ((2 * k) * (k * p)) = (2 : ℝ) ^ (k * p) :=
  Sub441GraphInd.G438_pow_eq hk

/-- Both faces of the G2k threshold agree: the `L_prefix` form used by
`grid_to_set` and the `G^(R·s)` form used by `two_sided438`. -/
theorem g2k_test_form442 {k p : ℕ} (hk : 0 < k) :
    (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ (2 * k) = (2 : ℝ) ^ (k * p) ∧
      ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ^ ((2 * k) * (k * p)) = (2 : ℝ) ^ (k * p) :=
  ⟨g2k_threshold442, g2k_G_pow442 hk⟩

/-! ## §2. Abstract grid extraction at `(R, s) = (2k, kp)`

`Sub436Prefix435.normalized E B` is `fun x y => if E x y then B else 0`
(no instance argument in its signature; the Classical instance is baked
into the definition body).  With `B = γ⁻¹` it is the normalized kernel
`F_ij(x,y) = 1_{W_j}(x+y) / γ_j` when `E x y := x + y ∈ W_j`. -/

/-- **G2k grid failure ⇒ thin endpoint.**  Direct specialisation of
`Sub436Prefix435.grid_to_set` at `R = 2k`, `s = kp`, `B = γ⁻¹`,
`L = L_prefix = 2^(p/2) - 1` (threshold exact by `g2k_threshold442`).
The card bound is the verbatim `grid_to_set` conclusion
`(card Y) ≤ B^(r+1) · card (box E xs)`; applying Sub439's
`audit_grid_ratio438` gives `γ^(r+1) ≤ |box| / |Y|` and, since
`r + 1 ≤ 2k` and `γ ≤ 1`, also `γ^(2k) ≤ |box| / |Y|`. -/
theorem g2k_grid442 {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] {k p : ℕ} {γ : ℝ}
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1) (E : α → β → Prop)
    (hgrid : (2 : ℝ) ^ (k * p) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized E γ⁻¹)) :
    ∃ r < 2 * k, ∃ xs : Fin r → α,
      (Fintype.card β : ℝ) ≤
          (γ⁻¹) ^ (r + 1) * ((Sub436Prefix435.box E xs).card : ℝ) ∧
        γ ^ (r + 1) ≤
          ((Sub436Prefix435.box E xs).card : ℝ) / (Fintype.card β : ℝ) ∧
        γ ^ (2 * k) ≤
          ((Sub436Prefix435.box E xs).card : ℝ) / (Fintype.card β : ℝ) ∧
        (Sub436Prefix435.box E xs).Nonempty ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          weightedExpect uniformWeight (fun x =>
            (Sub436Prefix435.rowOn
              (Sub436Prefix435.normalized E γ⁻¹)
              (Sub436Prefix435.box E xs) x) ^ (k * p)) := by
  have hB : (0 : ℝ) < γ⁻¹ := inv_pos.mpr hγpos
  have hgrid' : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ (2 * k) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized E γ⁻¹) := by
    rw [g2k_threshold442]
    exact hgrid
  obtain ⟨r, hr, xs, hcard, hmom⟩ :=
    Sub436Prefix435.grid_to_set (R := 2 * k) (s := k * p) E hB
      lprefix_nonneg442 hgrid'
  have hYpos : (0 : ℝ) < (Fintype.card β : ℝ) := by positivity
  have hratio1 : γ ^ (r + 1) ≤ ((Sub436Prefix435.box E xs).card : ℝ) /
      (Fintype.card β : ℝ) :=
    audit_grid_ratio438 hγpos hγ1 hYpos (by positivity) hcard le_rfl
  have hratio2k : γ ^ (2 * k) ≤ ((Sub436Prefix435.box E xs).card : ℝ) /
      (Fintype.card β : ℝ) :=
    audit_grid_ratio438 hγpos hγ1 hYpos (by positivity) hcard (by omega)
  have hboxpos : (0 : ℝ) < ((Sub436Prefix435.box E xs).card : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le hYpos hcard)
      (pow_pos hB _).le
  have hboxne : (Sub436Prefix435.box E xs).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hboxpos)
  exact ⟨r, hr, xs, hcard, hratio1, hratio2k, hboxne, hmom⟩

/-! ## §3. Subtype bridges: uniform expectation over `↥S` is `avg438 S`, and
`rowOn (normalized …)` over a subtype box is `rowAvg438 … / γ` -/

/-- The additive edge relation: `E x y ↔ x.val + y.val ∈ W`, so
`normalized (Edge442 W Xi Xj) γ⁻¹ x y = 1_W(x+y) / γ = F_ij`. -/
def Edge442 (W Xi Xj : Finset G) (x : ↥Xi) (y : ↥Xj) : Prop :=
  (x : G) + (y : G) ∈ W

/-- Uniform expectation over the subtype `↥S` is the finset average
`avg438 S` (Sub439). -/
theorem uniformExpect_subtype442 {S : Finset G} (f : G → ℝ) :
    weightedExpect uniformWeight (fun x : ↥S => f (x : G)) = avg438 S f := by
  have hsum : (∑ x : ↥S, f (x : G)) = ∑ x ∈ S, f x := Finset.sum_attach S f
  unfold weightedExpect avg438 uniformWeight
  rw [Fintype.card_coe, ← Finset.mul_sum, hsum, one_div]

/-- `rowOn` of the normalized kernel over a subtype box equals the
Sub439 normalized row average `rowAvg438 W T x / γ`, where
`T = box.image Subtype.val`. -/
theorem rowOn_subtype442 {Xi Xj W : Finset G} {γ : ℝ} (hγpos : 0 < γ)
    {boxf : Finset ↥Xj} (hbox : boxf.Nonempty) (x : ↥Xi) :
    Sub436Prefix435.rowOn
        (Sub436Prefix435.normalized (Edge442 W Xi Xj) γ⁻¹) boxf x =
      rowAvg438 W (boxf.image Subtype.val) (x : G) / γ := by
  have hcard_img : (boxf.image Subtype.val).card = boxf.card :=
    Finset.card_image_of_injective boxf Subtype.val_injective
  have hsum_norm : (∑ y ∈ boxf,
        Sub436Prefix435.normalized (Edge442 W Xi Xj) γ⁻¹ x y) =
      γ⁻¹ * ∑ y ∈ boxf, (if (x : G) + (y : G) ∈ W then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    unfold Sub436Prefix435.normalized Edge442
    split_ifs <;> simp
  have hsum_img : (∑ z ∈ boxf.image Subtype.val,
        (if (x : G) + z ∈ W then (1 : ℝ) else 0)) =
      ∑ y ∈ boxf, (if (x : G) + (y : G) ∈ W then (1 : ℝ) else 0) := by
    apply Finset.sum_image
    intro a _ b _ hab
    exact Subtype.val_injective hab
  unfold Sub436Prefix435.rowOn rowAvg438
  rw [hsum_norm, ← hsum_img, hcard_img]
  simp only [div_eq_mul_inv]
  ring

/-! ## §4. Sampler442 (verbatim copy of Sub439 `Sampler438`) and the generic gain -/

/-- **Sampler442.**  Verbatim copy of `Sub439C2Audit.Sampler438`
(definition body identical; see `sampler442_iff_sampler438`).  **Not
proved here**: this packages the Beker Thm A.5 sampler + Fourier
bootstrap transfer from a high row to a regular sub-Bohr density,
with the improved `ε⁻¹` rank bound left in `rankBd`. -/
def Sampler442 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ)
    (W T X : Finset G) (δs rankBd : ℝ) : Prop :=
  ∀ x₀ ∈ X, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
    Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
    bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
    ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
    (1 - δs) * rowAvg438 W T x₀ ≤ density438 W (bohrSet Γ' ρ')

/-- `Sampler442` is definitionally Sub439's `Sampler438`. -/
theorem sampler442_iff_sampler438 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs rankBd : ℝ} :
    Sampler442 Γj ρj W T X δs rankBd ↔
      Sub439C2Audit.Sampler438 Γj ρj W T X δs rankBd :=
  Iff.rfl

/-- **Generic gain (Sub439 `c2_gain438` proof, parameters abstracted).**
Row extraction (`exists_high_row438`), root gain (`gain_root438`), and
sampler-loss absorption are proved here, exactly as in Sub439 §3.
Only the two C2-specific inputs are replaced by hypotheses:
`hu1 : (log 2) p / (8s) ≤ 1` (the `u ≤ 1` step, which in Sub439 used
`p ≤ s = d(p+1)`; here it is supplied by `u_le_one_k442`) and
`hgainc : Gc ≤ (log 2) p / (16s)` (the `gain_d438` step; here supplied
by `gain_k442`).  The sampler transfer is `Sampler442`. -/
theorem gain_generic442 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γ δs rankBd Gc : ℝ} {p s : ℕ}
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hp16 : 16 ≤ p) (hspos : 0 < s)
    (hu1 : Real.log 2 * (p : ℝ) / (8 * (s : ℝ)) ≤ 1)
    (hgainc : Gc ≤ Real.log 2 * (p : ℝ) / (16 * (s : ℝ)))
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γ) ^ s))
    (hsamp : Sampler442 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (s : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      (1 + Gc) * γ ≤ density438 W (bohrSet Γ' ρ') := by
  obtain ⟨x₀, hx₀, hrow⟩ := exists_high_row438 hX hmom
  have hE0 : 0 ≤ rowAvg438 W T x₀ / γ :=
    div_nonneg (rowAvg438_nonneg W T x₀) hγpos.le
  have hgain := gain_root438 hp16 hspos hE0 hrow
  set u : ℝ := Real.log 2 * (p : ℝ) / (8 * (s : ℝ)) with hudef
  set E : ℝ := rowAvg438 W T x₀ / γ with hEdef
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hγE : γ * (1 + u) < rowAvg438 W T x₀ := by
    have h1 : γ * (1 + u) < γ * E := mul_lt_mul_of_pos_left hgain hγpos
    have h2 : γ * E = rowAvg438 W T x₀ := by
      rw [hEdef, mul_div_cancel₀ _ hγpos.ne']
    linarith [h1, h2.le]
  obtain ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg, hBsub, hrank, htrans⟩ :=
    hsamp x₀ hx₀
  refine ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg, hBsub, hrank, ?_⟩
  have hδ4 : δs ≤ u / 4 := by
    have heq : Real.log 2 * (p : ℝ) / (32 * (s : ℝ)) = u / 4 := by
      rw [hudef]; field_simp [hsR.ne']; ring
    rwa [heq] at hδs
  have h1δ : (0 : ℝ) ≤ 1 - δs := by linarith [hδ4, hu1]
  have hstep : (1 - δs) * (γ * (1 + u)) ≤ density438 W (bohrSet Γ' ρ') :=
    le_trans (mul_le_mul_of_nonneg_left hγE.le h1δ) htrans
  have hnum : (1 : ℝ) + Gc ≤ (1 - δs) * (1 + u) := by
    have hhalf : (1 : ℝ) + u / 2 ≤ (1 - δs) * (1 + u) := by
      have hge : (1 - u / 4) * (1 + u) ≤ (1 - δs) * (1 + u) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith [hu0])
        linarith [hδ4]
      refine le_trans ?_ hge
      have hprod : (0 : ℝ) ≤ u * (1 - u) / 4 :=
        div_nonneg (mul_nonneg hu0 (by linarith [hu1])) (by norm_num)
      nlinarith [hprod]
    have hgeo : Gc ≤ u / 2 := by
      have heq : u / 2 = Real.log 2 * (p : ℝ) / (16 * (s : ℝ)) := by
        rw [hudef]; field_simp [hsR.ne']; ring
      rw [heq]; exact hgainc
    linarith [hhalf, hgeo]
  exact le_trans (mul_le_mul_of_nonneg_right hnum hγpos.le)
    (le_trans (le_of_eq (by ring : ((1 - δs) * (1 + u)) * γ =
      (1 - δs) * (γ * (1 + u)))) hstep)

/-! ## §5. G2k constants: root gain `Ω(1/k)`, `u ≤ 1`, final gain `log 2 / (32k)` -/

/-- **Root gain at `s = kp`.**  `gain_root438` gives
`E > 1 + (log 2) p / (8 (kp)) = 1 + (log 2) / (8k)` — the `Ω(1/k)`
residual gain of Handoff435 §3B (writing `s = kp`, `p / s = 1 / k`). -/
theorem root_gain_k442 {k p : ℕ} {E : ℝ} (hk : 1 ≤ k) (hp : 16 ≤ p)
    (hE : 0 ≤ E)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 < E ^ (k * p)) :
    1 + Real.log 2 / (8 * (k : ℝ)) < E := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have h := gain_root438 hp (Nat.mul_pos hk (by omega)) hE hmom
  have heq : Real.log 2 * (p : ℝ) / (8 * (((k * p : ℕ) : ℝ))) =
      Real.log 2 / (8 * (k : ℝ)) := by
    rw [Nat.cast_mul, div_eq_div_iff
      (mul_ne_zero (by norm_num) (mul_ne_zero hkR.ne' hpR.ne'))
      (mul_ne_zero (by norm_num) hkR.ne')]
    ring
  rwa [heq] at h

/-- `u = (log 2) p / (8 (kp)) = (log 2) / (8k) ≤ 1` for `k ≥ 1`
(the `hu1` hypothesis of `gain_generic442`; cf. Sub439's `p ≤ s`
argument). -/
theorem u_le_one_k442 {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Real.log 2 * (p : ℝ) / (8 * (((k * p : ℕ) : ℝ))) ≤ 1 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have heq : Real.log 2 * (p : ℝ) / (8 * (((k * p : ℕ) : ℝ))) =
      Real.log 2 / (8 * (k : ℝ)) := by
    rw [Nat.cast_mul, div_eq_div_iff
      (mul_ne_zero (by norm_num) (mul_ne_zero hkR.ne' hpR.ne'))
      (mul_ne_zero (by norm_num) hkR.ne')]
    ring
  rw [heq, div_le_one (mul_pos (by norm_num) hkR)]
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [hlog2le, hk1]

/-- **`gain_d438` analogue at `s = kp`.**  `(log 2) / (32k) ≤
(log 2) p / (16 (kp)) = (log 2) / (16k)`; the stated gain
`(log 2) / (32k)` is conservative by a factor `2` against `u / 2`,
exactly as `gain_d438`'s `(log 2) / (32d)` is against
`(log 2) p / (16 (d (p+1)))`. -/
theorem gain_k442 {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Real.log 2 / (32 * (k : ℝ)) ≤
      Real.log 2 * (p : ℝ) / (16 * (((k * p : ℕ) : ℝ))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have heq : Real.log 2 * (p : ℝ) / (16 * (((k * p : ℕ) : ℝ))) =
      Real.log 2 / (16 * (k : ℝ)) := by
    rw [Nat.cast_mul, div_eq_div_iff
      (mul_ne_zero (by norm_num) (mul_ne_zero hkR.ne' hpR.ne'))
      (mul_ne_zero (by norm_num) hkR.ne')]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_left hlog2pos.le
    (mul_pos (by norm_num) hkR) (by linarith [hkR])

/-! ## §6. Main theorem: `g2k_gain442` -/

/-- **G2k gain modulo `Sampler442` (= Sub439 `Sampler438` verbatim).**

Setup as in Sub439 `c2_gain438`, with `R = 2k`, `s = kp`,
`B_j = bohrSet Γj ρj`, `W = W_j`, `γ = γ_j ∈ (0,1]`, source part
`Xi = X'_i`, target part `Xj = X'_j`, and normalized kernel
`F_ij(x,y) = 1_{W_j}(x+y) / γ_j` on the subtypes `↥Xi × ↥Xj`
(`normalized (Edge442 W Xi Xj) γ⁻¹`).

Grid failure `uniformGridRawMoment (2k) (kp) F_ij > 2^(kp)` (the strict
negation of Sub441 `two_sided438`'s `hG2k` test) gives, via
`g2k_grid442` (= `grid_to_set` at the exact threshold of
`g2k_threshold442`), some `r < 2k` and `xs : Fin r → ↥Xi` whose common
neighbourhood `T = box (Edge442 …) xs ⊆ X'_j` (image under
`Subtype.val`) satisfies `|T| / |X'_j| ≥ γ^(2k)` (and `≥ γ^(r+1)`),
and the `avg438` moment
`E_{x∈Xi} (E_{y∈T} F(x,y))^(kp) > 2^(p/2) - 1`
(`rowOn_subtype442` + `uniformExpect_subtype442`).

If `Sampler442` holds for this `T` (quantified over all `T ⊆ Xj` in
the hypotheses, since `T` is an output) with loss
`δs ≤ (log 2) p / (32 (kp))` — Sub439's verbatim loss hypothesis at
`s = kp`, i.e. `δs ≤ (log 2) / (32k)` — then there is a regular
sub-Bohr `B'_j ⊆ B_j` of rank `≤ rank B_j + rankBd` with
`density_{B'_j}(W_j) ≥ (1 + (log 2) / (32k)) γ_j`:
an `Ω(1/k)` relative gain on the **first** endpoint `W_j`. -/
theorem g2k_gain442 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W Xi Xj : Finset G} {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 1 ≤ k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (k * p) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized (Edge442 W Xi Xj) γ⁻¹))
    (hsamp : ∀ T : Finset G, T ⊆ Xj → Sampler442 Γj ρj W T Xi δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (((k * p : ℕ) : ℝ)))) :
    ∃ r < 2 * k, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        T = (Sub436Prefix435.box (Edge442 W Xi Xj) xs).image Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (2 * k) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ (k * p)) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 + Real.log 2 / (32 * (k : ℝ))) * γ ≤
          density438 W (bohrSet Γ' ρ') := by
  obtain ⟨x0, hx0⟩ := hXi
  obtain ⟨y0, hy0⟩ := hXj
  haveI : Nonempty ↥Xi := ⟨⟨x0, hx0⟩⟩
  haveI : Nonempty ↥Xj := ⟨⟨y0, hy0⟩⟩
  obtain ⟨r, hr, xs, hcard, hratio1, hratio2k, hboxne, hmomsub⟩ :=
    g2k_grid442 hγpos hγ1 (Edge442 W Xi Xj) hgrid
  set boxf := Sub436Prefix435.box (Edge442 W Xi Xj) xs with hboxdef
  have hTsub : boxf.image Subtype.val ⊆ Xj := by
    intro y hy
    obtain ⟨⟨y, hyXj⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact hyXj
  have hTne : (boxf.image Subtype.val).Nonempty := hboxne.image _
  have hTcard : ((boxf.image Subtype.val).card : ℝ) = (boxf.card : ℝ) := by
    rw [Finset.card_image_of_injective boxf Subtype.val_injective]
  have hXjcard : (Xj.card : ℝ) = (Fintype.card ↥Xj : ℝ) := by
    rw [Fintype.card_coe]
  have hratio2k' : γ ^ (2 * k) ≤
      ((boxf.image Subtype.val).card : ℝ) / (Xj.card : ℝ) := by
    rw [hTcard, hXjcard]; exact hratio2k
  have hratio1' : γ ^ (r + 1) ≤
      ((boxf.image Subtype.val).card : ℝ) / (Xj.card : ℝ) := by
    rw [hTcard, hXjcard]; exact hratio1
  have hmomavg : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 Xi (fun x => (rowAvg438 W (boxf.image Subtype.val) x / γ) ^ (k * p)) := by
    have h := hmomsub
    simp_rw [rowOn_subtype442 hγpos hboxne] at h
    rwa [uniformExpect_subtype442
      (fun x => (rowAvg438 W (boxf.image Subtype.val) x / γ) ^ (k * p))] at h
  obtain ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg, hBsub, hrank, hdens⟩ :=
    gain_generic442 (Gc := Real.log 2 / (32 * (k : ℝ))) (s := k * p)
      ⟨x0, hx0⟩ hTne hγpos hγ1 hp16 (Nat.mul_pos hk (by omega))
      (u_le_one_k442 hk (by omega)) (gain_k442 hk (by omega))
      hmomavg (hsamp _ hTsub) hδs
  refine ⟨r, hr, xs, boxf.image Subtype.val, Γ', ρ', rfl, hTsub, hTne,
    ?_, hratio2k', hratio1', hmomavg, hΓsub, hρpos, hρle, hreg, hBsub,
    hrank, hdens⟩
  intro y hy i
  obtain ⟨y', hybox, rfl⟩ := Finset.mem_image.mp hy
  rw [hboxdef] at hybox
  simp only [Sub436Prefix435.box, Finset.mem_filter, Finset.mem_univ,
    true_and] at hybox
  exact hybox i

/-! ## §7. Width ledger: per-step `O(kH)` and total `O(k²H²)` -/

/-- Density invariant: `γ ≥ exp (-(Cγ · H))`, i.e. `log (1/γ) ≤ Cγ · H`.
Taken as a hypothesis (Handoff435 §3B initial-scales invariant). -/
def Gam442 (γ Cγ H : ℝ) : Prop :=
  Real.exp (-(Cγ * H)) ≤ γ

/-- The width scale `H442 k = log (2k) + 1`, satisfying `H442 k ≥ 1`
for `k ≥ 1`. -/
def H442 (k : ℕ) : ℝ :=
  Real.log (2 * (k : ℝ)) + 1

theorem H442_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ H442 k := by
  unfold H442
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlognn : 0 ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_nonneg (by linarith [hkR])
  linarith

/-- **Per-step width `width442`.**  The thin endpoint has
`|T| / |X'_j| ≥ γ^(2k)`, so
`log (|X'_j| / |T|) ≤ -(2k) log γ ≤ 2k · Cγ · H ≤ 2k · (Cγ · H + log 2)`
under `Gam442`.  The second (weaker) form is the stated
`O(kH)` per-step width cost. -/
theorem width442 {T Xj : Finset G} {γ Cγ H : ℝ} {k : ℕ}
    (hT : T.Nonempty) (hXj : Xj.Nonempty) (hγpos : 0 < γ)
    (hGam : Gam442 γ Cγ H)
    (hratio : γ ^ (2 * k) ≤ (T.card : ℝ) / (Xj.card : ℝ)) :
    Real.log ((Xj.card : ℝ) / (T.card : ℝ)) ≤
        2 * (k : ℝ) * (Cγ * H + Real.log 2) ∧
      Real.log ((Xj.card : ℝ) / (T.card : ℝ)) ≤
        2 * (k : ℝ) * (Cγ * H) := by
  unfold Gam442 at hGam
  have hTcard : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  have hXcard : (0 : ℝ) < (Xj.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXj
  have hlogγ : -(Cγ * H) ≤ Real.log γ := by
    have h := Real.log_le_log (Real.exp_pos _) hGam
    rwa [Real.log_exp] at h
  have hlogratio : Real.log (γ ^ (2 * k)) ≤
      Real.log ((T.card : ℝ) / (Xj.card : ℝ)) :=
    Real.log_le_log (pow_pos hγpos _) hratio
  rw [Real.log_pow] at hlogratio
  have hcast : (((2 * k : ℕ) : ℝ)) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast] at hlogratio
  have hlogdiv : Real.log ((T.card : ℝ) / (Xj.card : ℝ)) =
      -Real.log ((Xj.card : ℝ) / (T.card : ℝ)) := by
    rw [Real.log_div hTcard.ne' hXcard.ne',
      Real.log_div hXcard.ne' hTcard.ne']
    ring
  rw [hlogdiv] at hlogratio
  have hmul : (2 * (k : ℝ)) * (-Real.log γ) ≤ (2 * (k : ℝ)) * (Cγ * H) :=
    mul_le_mul_of_nonneg_left (by linarith [hlogγ]) (by positivity)
  have hstrong : Real.log ((Xj.card : ℝ) / (T.card : ℝ)) ≤
      2 * (k : ℝ) * (Cγ * H) := by linarith [hlogratio, hmul]
  have hlog2nn : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : 0 ≤ 2 * (k : ℝ) * Real.log 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hlog2nn
  exact ⟨by linarith [hstrong, hnn], hstrong⟩

/-- **Step-count conversion (`steps442_budget`).**  If the accumulated
log-budget inequality `t · (log 2) / (32k) ≤ Cγ · H` holds — the form
the `Ω(1/k)` gain ledger produces: total gain
`∑ (log 2)/(32k) ≤ 2 log (1/γ₀) ≤ 2 Cγ H`, cf. Handoff435 §3B — then
`t ≤ Csteps · k · H` with `Csteps = 32 Cγ / log 2`: the step count is
`O(kH)`.  Stated as the pure algebra conversion; the ledger inequality
itself is the hypothesis. -/
theorem steps442_budget {t k Cγ H : ℝ} (hk : 0 < k) (hCγ : 0 ≤ Cγ)
    (hbudget : t * (Real.log 2 / (32 * k)) ≤ Cγ * H) :
    ∃ Csteps : ℝ, 0 ≤ Csteps ∧ t ≤ Csteps * k * H := by
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨32 * Cγ / Real.log 2,
    div_nonneg (mul_nonneg (by norm_num) hCγ) hlog2pos.le, ?_⟩
  have hden : (0 : ℝ) < 32 * k := mul_pos (by norm_num) hk
  have h1 : t * Real.log 2 ≤ (Cγ * H) * (32 * k) := by
    have hb := hbudget
    rw [← mul_div_assoc] at hb
    exact (div_le_iff₀ hden).mp hb
  simp only [div_mul_eq_mul_div]
  rw [le_div_iff₀ hlog2pos]
  linarith [h1]

/-- **Total width ledger `width442_total`.**  Per-step log-width cost
`≤ 2k (Cγ H + log 2)` (`width442`), step count `≤ Csteps · k · H`
(`steps442_budget`), total width `≤ steps × per-step`: total log width
`≤ Ctot · k² · H²` with `Ctot = 2 · Csteps · (Cγ + log 2)`, using
`H ≥ 1` (e.g. `H = H442 k`, `H442_ge_one`) to absorb the `log 2`
per-step term.  The products `totalWidth ≤ steps · perStepLog` and the
uniform per-step bound are the ledger hypotheses. -/
theorem width442_total {k : ℕ} {H steps totalWidth perStepLog Cγ Csteps : ℝ}
    (hH1 : 1 ≤ H) (hCγ : 0 ≤ Cγ) (hCsteps : 0 ≤ Csteps)
    (hsteps0 : 0 ≤ steps) (hper0 : 0 ≤ perStepLog)
    (hsteps : steps ≤ Csteps * (k : ℝ) * H)
    (hper : perStepLog ≤ 2 * (k : ℝ) * (Cγ * H + Real.log 2))
    (htotal : totalWidth ≤ steps * perStepLog) :
    ∃ Ctot : ℝ, 0 ≤ Ctot ∧
      totalWidth ≤ Ctot * (k : ℝ) ^ 2 * H ^ 2 := by
  have hlog2nn : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨2 * Csteps * (Cγ + Real.log 2),
    mul_nonneg (mul_nonneg (by norm_num) hCsteps)
      (add_nonneg hCγ hlog2nn), ?_⟩
  have hHle : H ≤ H ^ 2 := by
    have hh : 0 ≤ H * (H - 1) :=
      mul_nonneg (by linarith [hH1]) (by linarith [hH1])
    nlinarith [hh]
  have hstepBound0 : 0 ≤ Csteps * (k : ℝ) * H :=
    mul_nonneg (mul_nonneg hCsteps (Nat.cast_nonneg k)) (by linarith [hH1])
  have h1 : steps * perStepLog ≤
      (Csteps * (k : ℝ) * H) * (2 * (k : ℝ) * (Cγ * H + Real.log 2)) :=
    mul_le_mul hsteps hper hper0 hstepBound0
  have hcoefnn : 0 ≤ 2 * Csteps * (k : ℝ) ^ 2 * Real.log 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsteps)
      (pow_nonneg (Nat.cast_nonneg k) 2)) hlog2nn
  have hterm : (2 * Csteps * (k : ℝ) ^ 2 * Real.log 2) * H ≤
      (2 * Csteps * (k : ℝ) ^ 2 * Real.log 2) * H ^ 2 :=
    mul_le_mul_of_nonneg_left hHle hcoefnn
  calc totalWidth ≤ steps * perStepLog := htotal
    _ ≤ (Csteps * (k : ℝ) * H) * (2 * (k : ℝ) * (Cγ * H + Real.log 2)) := h1
    _ = 2 * Csteps * Cγ * (k : ℝ) ^ 2 * H ^ 2 +
          (2 * Csteps * (k : ℝ) ^ 2 * Real.log 2) * H := by ring
    _ ≤ 2 * Csteps * Cγ * (k : ℝ) ^ 2 * H ^ 2 +
          (2 * Csteps * (k : ℝ) ^ 2 * Real.log 2) * H ^ 2 := by
        linarith [hterm]
    _ = (2 * Csteps * (Cγ + Real.log 2)) * (k : ℝ) ^ 2 * H ^ 2 := by ring

#print axioms g2k_threshold442
#print axioms g2k_test_form442
#print axioms g2k_grid442
#print axioms g2k_gain442
#print axioms width442
#print axioms width442_total

end
end Erdos787Analytic.Sub445G2k
