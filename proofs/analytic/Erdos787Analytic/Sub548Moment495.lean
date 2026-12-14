import Erdos787Analytic.Sub546Variance
import Erdos787Analytic.Sub545Dom

/-!
# Sub495 — MomentKM492avg at the two Mom489 exponents, modulo ThetaEquid495

Scratch only: `C:\Temp\opencode\sub495_moment.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub548Moment495`. No edits to `proofs/`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub495_moment.lean` (retry once). No `sorry`.

## Reading (exact in-tree objects)

* `gram492`/`MomentKM492avg` are Sub536Moment:96,144 verbatim; only the
  instances `m = 2, p' = 9216k²(p+1)` and `m = 2k, p' = kp` (`p` the Mom489
  even exponent) are proved here — exactly what Sub545Dom
  `grid_le_of_avg494`/`grid_restrict494`/`budget494` consume.  The literal
  `∀p'` form is false in general (Sub540 §6, `γ0(1+ε) < discNorm`).
* `γ0 = gamma0of B0 X0 = |W0of X0|/|B0|` (Sub519Dom2:99), `W0of X0 = 2X0`,
  `f0kernel489 x y = if x+y ∈ W0 then γ0⁻¹ else 0` (Sub519Dom2:103).
  At a produced good shift `X0 = piece488 S (bohrSet Γ (rho488 k)) x0`:
  `α/2 ≤ γ0 ≤ 1`, `α = alpha488 S ≥ 1/(17·Dd(k)⁴)` (Sub515/Sub503),
  `log α⁻¹ ≤ 724·log k + 2961` (Sub540 `log_inv_alpha_le_sharp493`),
  `k ≥ 2^88`, `log|X0| ≥ k¹³/4096` (Sub540 §4).  There is no in-tree
  `γ_ℤ = kf⁻³¹` density floor; the ZMod scale above is the in-tree one.

## Proved (unconditional lemmas)

* `grid_le_of_step495`: prefix induction (Sub436 `small_prefix`/
  `uniform_split`, the induction inside `high_prefix`) with a
  small-prefix mass `q` in place of Sub436's `1+L` loss:
  if every large prefix (`B·common ≥ 1`, i.e. `common ≥ γ0` for `f0`)
  has step-ratio moment `≤ K` and `P(B·common_r < 1) ≤ q` for `r < R`,
  then `𝔼 common_R^s ≤ (1+qR)·K^R`.  (Sub436's `(1+L)^R` form is
  infeasible at `m = 2k`: step moments are `≥ ~1`, forcing
  `(1+K)^{2k} ≥ 2^{2k} ≫ (1+εeq)^{kp} ≈ exp(O(p·εeq))`; see `.md`.)
* `pow_moment_le_of_var495`: truncation moment bound.  For `0 ≤ Z ≤ Bnd`,
  mean `≤ μ`, variance (centred at the mean) `≤ σ²`, `2 ≤ p'`, `A > μ`:
  `𝔼 Z^{p'} ≤ A^{p'-2}(μ²+σ²) + Bnd^{p'}·σ²/(A-μ)²`
  (pointwise `t^{p'} ≤ A^{p'-2}t² + Bnd^{p'}(t-mean)²/(A-μ)²`).
  Mean/variance alone with `σ² = kf⁻⁶` does **not** suffice: the tail
  term forces `log σ² ≲ -p'·log γ0⁻¹` (see `.md`).
* `common_cons_div_eq_rowOn495`: Sub436 `grid_to_set` ratio identity for
  `f0`: `common(cons x xs)/common(xs) = rowOn495 x (tupleBox495 xs)`,
  where `tupleBox495 xs ⊆ X0` is the `box` of Sub436 (image under val).
* `weightedExpect_rowOn495_eq_disc495`: the mean of `rowOn495` over
  `X0` is exactly `discNorm442 B0 (W0of X0) X0 T` (Sub546 covariance
  centre), under `γ0 = |W0of X0|/|B0|`.

## Conditional main theorem

Modulo the named interface `ThetaEquid495` (for every tuple box
`T = tupleBox495 xs`, `r < m ∈ {2,2k}`, `common(xs) ≥ γ0`:
`discNorm442 B0 (W0of X0) X0 T ∈ [1-δ,1+δ]`, variance of `rowOn495`
over `X0` centred at that discNorm `≤ θ`, Sub546 `CovBound494` form;
plus small-prefix mass `≤ q` at every `r < m`) and the explicit numeric
hypotheses `hnum`/`hbud` (step bound
`((1+δ)+Δ)^{p'-2}((1+δ)²+θ) + γ0^{-p'}θ/Δ² ≤ K` and
`(1+qm)·K^m ≤ (1+εeq)^{p'}`), the two averaged Gram moments hold:
`momentKM492avg_two_exp495`; matching forms
`grid_le_of_moment_two_exp495` (Sub545 consumption) and
`mom489_of_theta495` are included.  `ThetaEquid495` itself is **not**
discharged here (Fourier route: Sub546 kernel + Sub511 §4 gap; `.md`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub536Moment
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub446Cor

namespace Erdos787Analytic.Sub548Moment495

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §1. Prefix induction with small-prefix mass (refined Sub436 form) -/

/-- Prefix induction: if every large prefix has step-ratio moment
`≤ K` (`K ≥ 1`) and the small-prefix mass `P(B·common_r < 1) ≤ q` for
`r < R`, then `𝔼 common_R^s ≤ (1+qR)·K^R`.  Pointwise step:
`𝔼_x common(cons x xs)^s ≤ 1_{B·common(xs)<1} + K·common(xs)^s`
(small case Sub436 `small_prefix`; large case by the ratio bound),
hence `e_{r+1} ≤ q + K·e_r`. -/
theorem grid_le_of_step495 {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (F : X → Y → ℝ) {B K q : ℝ}
    (hB : 0 < B) (hK : 1 ≤ K) (hq : 0 ≤ q)
    (hF : ∀ x y, 0 ≤ F x y ∧ F x y ≤ B) {R s : ℕ}
    (hstep : ∀ r : ℕ, r < R → ∀ xs : Fin r → X,
      1 ≤ B * Sub436Prefix435.common F xs →
      weightedExpect uniformWeight (fun x : X =>
        (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs) /
          Sub436Prefix435.common F xs) ^ s) ≤ K)
    (hsmall : ∀ r : ℕ, r < R →
      weightedExpect uniformWeight (fun xs : Fin r → X =>
        if B * Sub436Prefix435.common F xs < 1 then (1 : ℝ) else 0) ≤ q) :
    weightedExpect uniformWeight
        (fun xs : Fin R → X => Sub436Prefix435.common F xs ^ s) ≤
      (1 + q * (R : ℝ)) * K ^ R := by
  classical
  have hKnn : (0 : ℝ) ≤ K := le_trans zero_le_one hK
  have hcommon_nn : ∀ {r : ℕ} (xs : Fin r → X),
      0 ≤ Sub436Prefix435.common F xs := by
    intro r xs
    unfold Sub436Prefix435.common weightedExpect
    exact Finset.sum_nonneg fun y _ => mul_nonneg (uniformWeight_nonneg y)
      (Finset.prod_nonneg fun i _ => (hF _ _).1)
  have hi : ∀ r : ℕ, r ≤ R →
      weightedExpect uniformWeight
          (fun xs : Fin r → X => Sub436Prefix435.common F xs ^ s) ≤
        (1 + q * (r : ℝ)) * K ^ r := by
    intro r
    induction r with
    | zero =>
      intro _
      have hc (xs : Fin 0 → X) : Sub436Prefix435.common F xs = 1 := by
        simpa [Sub436Prefix435.common, weightedExpect] using
          (uniformWeight_sum_eq_one (Ω := Y))
      simp only [hc, one_pow, pow_zero, Nat.cast_zero, mul_zero, add_zero, one_mul,
        weightedExpect_const _ uniformWeight_sum_eq_one]
      exact le_rfl
    | succ r ih =>
      intro hrR
      have hrR' : r ≤ R := le_trans (Nat.le_succ r) hrR
      have ihr := ih hrR'
      have hstep_r : ∀ xs : Fin r → X,
          weightedExpect uniformWeight (fun x : X =>
            Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs) ^ s) ≤
            (if B * Sub436Prefix435.common F xs < 1 then (1 : ℝ) else 0) +
              K * Sub436Prefix435.common F xs ^ s := by
        intro xs
        by_cases hlt : B * Sub436Prefix435.common F xs < 1
        · rw [if_pos hlt]
          exact le_trans (Sub436Prefix435.small_prefix F hF xs hlt s)
            (le_add_of_nonneg_right
              (mul_nonneg hKnn (pow_nonneg (hcommon_nn xs) s)))
        · rw [if_neg hlt, zero_add]
          have hge : 1 ≤ B * Sub436Prefix435.common F xs := le_of_not_gt hlt
          have ha := hstep r (by omega) xs hge
          have hc : 0 < Sub436Prefix435.common F xs :=
            pos_of_mul_pos_right
              (by linarith : 0 < B * Sub436Prefix435.common F xs) hB.le
          simp only [weightedExpect, div_pow, ← mul_div_assoc,
            ← Finset.sum_div] at ha
          exact (div_le_iff₀ (pow_pos hc s)).mp ha
      rw [Sub436Prefix435.uniform_split]
      calc weightedExpect uniformWeight (fun xs : Fin r → X =>
              weightedExpect uniformWeight (fun x : X =>
                Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs) ^ s))
          ≤ weightedExpect uniformWeight (fun xs : Fin r → X =>
              (if B * Sub436Prefix435.common F xs < 1 then (1 : ℝ) else 0) +
                K * Sub436Prefix435.common F xs ^ s) :=
            Finset.sum_le_sum fun xs _ =>
              mul_le_mul_of_nonneg_left (hstep_r xs) (uniformWeight_nonneg xs)
        _ = weightedExpect uniformWeight (fun xs : Fin r → X =>
              if B * Sub436Prefix435.common F xs < 1 then (1 : ℝ) else 0) +
              K * weightedExpect uniformWeight
                (fun xs : Fin r → X => Sub436Prefix435.common F xs ^ s) := by
            rw [weightedExpect_add, weightedExpect_mul_left_const]
        _ ≤ q + K * ((1 + q * (r : ℝ)) * K ^ r) :=
            add_le_add (hsmall r (by omega))
              (mul_le_mul_of_nonneg_left ihr hKnn)
        _ ≤ (1 + q * ((r + 1 : ℕ) : ℝ)) * K ^ (r + 1) := by
            have hqK : q ≤ q * K ^ (r + 1) := by
              calc q = q * 1 := by ring
                _ ≤ q * K ^ (r + 1) :=
                    mul_le_mul_of_nonneg_left (one_le_pow₀ hK) hq
            have e1 : K * ((1 + q * (r : ℝ)) * K ^ r) =
                K ^ (r + 1) + q * (r : ℝ) * K ^ (r + 1) := by
              rw [pow_succ]; ring
            have e2 : (1 + q * ((r + 1 : ℕ) : ℝ)) * K ^ (r + 1) =
                K ^ (r + 1) + q * (r : ℝ) * K ^ (r + 1) + q * K ^ (r + 1) := by
              push_cast
              ring
            rw [e1, e2]
            linarith [hqK]
  exact hi R le_rfl

/-! ## §2. Truncation moment bound from mean + variance + sup -/

/-- `𝔼 Z² = 𝔼 (Z - 𝔼Z)² + (𝔼Z)²` for a uniform finite expectation. -/
theorem expect_sq_eq495 {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ) :
    weightedExpect uniformWeight (fun ω => Z ω ^ 2) =
      weightedExpect uniformWeight
          (fun ω => (Z ω - weightedExpect uniformWeight Z) ^ 2) +
        (weightedExpect uniformWeight Z) ^ 2 := by
  set m0 : ℝ := weightedExpect uniformWeight Z with hm0
  have hfun : (fun ω => (Z ω - m0) ^ 2) =
      (fun ω => (Z ω ^ 2 - (2 * m0) * Z ω) + m0 ^ 2) :=
    funext fun ω => by ring
  have hvar : weightedExpect uniformWeight (fun ω => (Z ω - m0) ^ 2) =
      weightedExpect uniformWeight (fun ω => Z ω ^ 2) - (2 * m0) * m0 + m0 ^ 2 := by
    rw [hfun, weightedExpect_add, weightedExpect_sub,
      weightedExpect_mul_left_const, weightedExpect_const _ uniformWeight_sum_eq_one]
  have hsq : (2 * m0) * m0 = 2 * m0 ^ 2 := by ring
  linarith [hvar, hsq]

/-- **Truncation bound**: `0 ≤ Z ≤ Bnd`, mean `≤ μ`, variance centred at
the mean `≤ σ²`, `A > μ ≥ 0`, `p' ≥ 2` imply
`𝔼 Z^{p'} ≤ A^{p'-2}(μ²+σ²) + Bnd^{p'}·σ²/(A-μ)²`.
Pointwise: `t ≤ A` uses `t^{p'} ≤ A^{p'-2}t²`; `t > A` uses
`t^{p'} ≤ Bnd^{p'} ≤ Bnd^{p'}(t-mean)²/(A-μ)²` (Chebyshev, no indicator). -/
theorem pow_moment_le_of_var495 {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Z : Ω → ℝ} {Bnd μ σ2 A : ℝ} {p' : ℕ} (hp' : 2 ≤ p')
    (hZnn : ∀ ω, 0 ≤ Z ω) (hZle : ∀ ω, Z ω ≤ Bnd) (hBndnn : 0 ≤ Bnd)
    (hμnn : 0 ≤ μ) (hA : μ < A)
    (hmean : weightedExpect uniformWeight Z ≤ μ)
    (hvar : weightedExpect uniformWeight
      (fun ω => (Z ω - weightedExpect uniformWeight Z) ^ 2) ≤ σ2) :
    weightedExpect uniformWeight (fun ω => Z ω ^ p') ≤
      A ^ (p' - 2) * (μ ^ 2 + σ2) + Bnd ^ p' * (σ2 / (A - μ) ^ 2) := by
  classical
  have hAnn : (0 : ℝ) ≤ A := le_trans hμnn hA.le
  have hgapnn : (0 : ℝ) ≤ A - μ := by linarith
  have hEZ2 : weightedExpect uniformWeight (fun ω => Z ω ^ 2) ≤ μ ^ 2 + σ2 := by
    rw [expect_sq_eq495 Z]
    have hm0nn : 0 ≤ weightedExpect uniformWeight Z := by
      unfold weightedExpect
      exact Finset.sum_nonneg fun ω _ =>
        mul_nonneg (uniformWeight_nonneg ω) (hZnn ω)
    have hm02 : (weightedExpect uniformWeight Z) ^ 2 ≤ μ ^ 2 :=
      pow_le_pow_left₀ hm0nn hmean 2
    linarith [hvar, hm02]
  have hpoint : ∀ ω, Z ω ^ p' ≤
      A ^ (p' - 2) * (Z ω ^ 2) +
        (Bnd ^ p' / (A - μ) ^ 2) * (Z ω - weightedExpect uniformWeight Z) ^ 2 := by
    intro ω
    have htailnn : (0 : ℝ) ≤ (Bnd ^ p' / (A - μ) ^ 2) *
        (Z ω - weightedExpect uniformWeight Z) ^ 2 :=
      mul_nonneg (div_nonneg (pow_nonneg hBndnn _) (pow_nonneg hgapnn _)) (sq_nonneg _)
    have hheadnn : (0 : ℝ) ≤ A ^ (p' - 2) * (Z ω ^ 2) :=
      mul_nonneg (pow_nonneg hAnn _) (pow_nonneg (hZnn ω) _)
    by_cases htA : Z ω ≤ A
    · have hsplit : Z ω ^ p' = Z ω ^ 2 * Z ω ^ (p' - 2) := by
        have e : 2 + (p' - 2) = p' := Nat.add_sub_cancel' hp'
        conv_lhs => rw [← e]
        rw [pow_add]
      have hpowle : Z ω ^ (p' - 2) ≤ A ^ (p' - 2) :=
        pow_le_pow_left₀ (hZnn ω) htA _
      have hle : Z ω ^ p' ≤ A ^ (p' - 2) * (Z ω ^ 2) := by
        rw [hsplit]
        calc Z ω ^ 2 * Z ω ^ (p' - 2) ≤ Z ω ^ 2 * A ^ (p' - 2) :=
              mul_le_mul_of_nonneg_left hpowle (pow_nonneg (hZnn ω) 2)
          _ = A ^ (p' - 2) * (Z ω ^ 2) := mul_comm _ _
      exact le_trans hle (le_add_of_nonneg_right htailnn)
    · replace htA : A < Z ω := lt_of_not_ge htA
      have hgap : (A - μ) ^ 2 ≤ (Z ω - weightedExpect uniformWeight Z) ^ 2 := by
        apply pow_le_pow_left₀ hgapnn _ 2
        linarith [hmean, htA]
      have hDpos : (0 : ℝ) < (A - μ) ^ 2 := pow_pos (sub_pos.mpr hA) _
      have hCnn : (0 : ℝ) ≤ Bnd ^ p' / (A - μ) ^ 2 :=
        div_nonneg (pow_nonneg hBndnn _) hDpos.le
      have htail : Bnd ^ p' ≤ (Bnd ^ p' / (A - μ) ^ 2) *
          (Z ω - weightedExpect uniformWeight Z) ^ 2 := by
        calc Bnd ^ p' = (Bnd ^ p' / (A - μ) ^ 2) * (A - μ) ^ 2 := by
              rw [div_mul_cancel₀ _ hDpos.ne']
          _ ≤ (Bnd ^ p' / (A - μ) ^ 2) *
                (Z ω - weightedExpect uniformWeight Z) ^ 2 :=
              mul_le_mul_of_nonneg_left hgap hCnn
      have hZple : Z ω ^ p' ≤ Bnd ^ p' :=
        pow_le_pow_left₀ (hZnn ω) (hZle ω) _
      exact le_trans hZple (le_trans htail (le_add_of_nonneg_left hheadnn))
  calc weightedExpect uniformWeight (fun ω => Z ω ^ p')
      ≤ weightedExpect uniformWeight (fun ω => A ^ (p' - 2) * (Z ω ^ 2) +
          (Bnd ^ p' / (A - μ) ^ 2) *
            (Z ω - weightedExpect uniformWeight Z) ^ 2) := by
        unfold weightedExpect
        exact Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hpoint ω) (uniformWeight_nonneg ω)
    _ = A ^ (p' - 2) * weightedExpect uniformWeight (fun ω => Z ω ^ 2) +
          (Bnd ^ p' / (A - μ) ^ 2) * weightedExpect uniformWeight
            (fun ω => (Z ω - weightedExpect uniformWeight Z) ^ 2) := by
        rw [weightedExpect_add, weightedExpect_mul_left_const,
          weightedExpect_mul_left_const]
    _ ≤ A ^ (p' - 2) * (μ ^ 2 + σ2) + Bnd ^ p' * (σ2 / (A - μ) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hEZ2
          (pow_nonneg hAnn (p' - 2))
        have h2 := mul_le_mul_of_nonneg_left hvar
          (div_nonneg (pow_nonneg hBndnn p') (pow_pos (sub_pos.mpr hA) 2).le)
        have e : (Bnd ^ p' / (A - μ) ^ 2) * σ2 = Bnd ^ p' * (σ2 / (A - μ) ^ 2) := by
          ring
        rw [← e]
        exact add_le_add h1 h2

/-! ## §3. Tuple boxes, rowOn over a box, discNorm = mean of rowOn -/

/-- Tuple box `T_xs = {y ∈ X0 : ∀ i, xs_i + y ∈ W0of X0}`, as the val-image
of Sub436 `box` (on `↥X0`). -/
noncomputable def tupleBox495 {N : ℕ} (X0 : Finset (ZMod N)) {r : ℕ}
    (xs : Fin r → ↥X0) : Finset (ZMod N) :=
  (Sub436Prefix435.box
    (fun a b : ↥X0 => (a : ZMod N) + (b : ZMod N) ∈ W0of X0) xs).image Subtype.val

theorem tupleBox495_subset {N : ℕ} {X0 : Finset (ZMod N)} {r : ℕ}
    (xs : Fin r → ↥X0) : tupleBox495 X0 xs ⊆ X0 := by
  intro y hy
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hy
  rw [← hz]
  exact z.2

/-- Row mean over a target finset `T ⊆ ZMod N` (Sub436 `rowOn` for `f0`,
transported along `Subtype.val`). -/
noncomputable def rowOn495 {N : ℕ} (X0 : Finset (ZMod N)) (γ0 : ℝ)
    (T : Finset (ZMod N)) (x : ↥X0) : ℝ :=
  (∑ y ∈ T, if (x : ZMod N) + y ∈ W0of X0 then γ0⁻¹ else 0) / (T.card : ℝ)

/-- Variance of `rowOn495` over `X0`, centred at `discNorm442` (the
Sub546 `CovBound494` centre; equals the mean by
`weightedExpect_rowOn495_eq_disc495`). -/
noncomputable def var495 {N : ℕ} [NeZero N] (B0 X0 : Finset (ZMod N)) (γ0 : ℝ)
    (T : Finset (ZMod N)) : ℝ :=
  weightedExpect uniformWeight
    (fun x : ↥X0 => (rowOn495 X0 γ0 T x -
      discNorm442 B0 (W0of X0) X0 T) ^ 2)

theorem rowOn495_nonneg495 {N : ℕ} {X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (T : Finset (ZMod N)) (x : ↥X0) :
    0 ≤ rowOn495 X0 γ0 T x := by
  unfold rowOn495
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact inv_nonneg.mpr hγ0.le
  · exact le_rfl

theorem rowOn495_le495 {N : ℕ} {X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) {T : Finset (ZMod N)} (hT : T.Nonempty) (x : ↥X0) :
    rowOn495 X0 γ0 T x ≤ γ0⁻¹ := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  unfold rowOn495
  rw [div_le_iff₀ hTpos]
  calc (∑ y ∈ T, if (x : ZMod N) + y ∈ W0of X0 then γ0⁻¹ else 0)
      ≤ ∑ _y ∈ T, γ0⁻¹ := by
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact le_rfl
        · exact inv_nonneg.mpr hγ0.le
    _ = γ0⁻¹ * (T.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem f0kernel489_le495 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (x y : ↥X0) :
    f0kernel489 X0 W0 γ0 x y ≤ γ0⁻¹ := by
  unfold f0kernel489
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr hγ0.le

/-- **Mean of `rowOn495` over `X0` is `discNorm442`** at
`γ0 = |W0of X0|/|B0|` (analogue of Sub540 `avg_rowMean_eq_disc493` for a
tuple-box target `T`). -/
theorem weightedExpect_rowOn495_eq_disc495 {N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (T : Finset (ZMod N)) (hT : T.Nonempty) :
    weightedExpect uniformWeight (fun x : ↥X0 => rowOn495 X0 γ0 T x) =
      discNorm442 B0 (W0of X0) X0 T := by
  classical
  have hXc : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX0
  have hTc : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  calc weightedExpect uniformWeight (fun x : ↥X0 => rowOn495 X0 γ0 T x)
      = ∑ x ∈ X0, (1 / (X0.card : ℝ)) *
          ((∑ y ∈ T, if x + y ∈ W0of X0 then γ0⁻¹ else 0) / (T.card : ℝ)) := by
        unfold weightedExpect uniformWeight rowOn495
        rw [Fintype.card_coe]
        exact Finset.sum_coe_sort X0
          (fun z : ZMod N => (1 / (X0.card : ℝ)) *
            ((∑ y ∈ T, if z + y ∈ W0of X0 then γ0⁻¹ else 0) / (T.card : ℝ)))
    _ = (∑ x ∈ X0, ∑ y ∈ T, if x + y ∈ W0of X0 then γ0⁻¹ else 0) /
          ((X0.card : ℝ) * (T.card : ℝ)) := by
        have hterm : ∀ x ∈ X0, (1 / (X0.card : ℝ)) *
            ((∑ y ∈ T, if x + y ∈ W0of X0 then γ0⁻¹ else 0) / (T.card : ℝ)) =
            (∑ y ∈ T, if x + y ∈ W0of X0 then γ0⁻¹ else 0) /
              ((X0.card : ℝ) * (T.card : ℝ)) := by
          intro x _
          field_simp [hXc.ne', hTc.ne']
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    _ = discNorm442 B0 (W0of X0) X0 T := by
        unfold discNorm442
        rw [hγ0eq, mul_comm ((X0.card : ℝ)) ((T.card : ℝ)), Finset.sum_comm]
        refine congrArg (· / ((T.card : ℝ) * (X0.card : ℝ))) ?_
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
        rw [add_comm t y]

/-- Sub436 `normalized E γ0⁻¹` is `f0kernel489` for
`E a b := a.val + b.val ∈ W0of X0`. -/
theorem normalized_eq_f0kernel495 {N : ℕ} (X0 : Finset (ZMod N)) (γ0 : ℝ) :
    Sub436Prefix435.normalized
        (fun a b : ↥X0 => (a : ZMod N) + (b : ZMod N) ∈ W0of X0) γ0⁻¹ =
      f0kernel489 X0 (W0of X0) γ0 := by
  funext x y
  by_cases h : (x : ZMod N) + (y : ZMod N) ∈ W0of X0 <;>
    simp [Sub436Prefix435.normalized, f0kernel489, h]

/-- **Ratio identity** (Sub436 `grid_to_set` step, for `f0`):
`common(cons x xs)/common(xs) = rowOn495 x (tupleBox495 xs)`. -/
theorem common_cons_div_eq_rowOn495 {N : ℕ} (X0 : Finset (ZMod N)) {γ0 : ℝ}
    (hγ0 : 0 < γ0) {r : ℕ} (xs : Fin r → ↥X0) (x : ↥X0) :
    Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0)
        (Fin.cons (α := fun _ => ↥X0) x xs) /
      Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs =
    rowOn495 X0 γ0 (tupleBox495 X0 xs) x := by
  classical
  haveI : Nonempty ↥X0 := ⟨x⟩
  set E : ↥X0 → ↥X0 → Prop :=
    fun a b => (a : ZMod N) + (b : ZMod N) ∈ W0of X0 with hEdef
  have hF : Sub436Prefix435.normalized E γ0⁻¹ = f0kernel489 X0 (W0of X0) γ0 :=
    normalized_eq_f0kernel495 X0 γ0
  have hinj : ∀ a ∈ Sub436Prefix435.box E xs, ∀ b ∈ Sub436Prefix435.box E xs,
      (Subtype.val a : ZMod N) = (Subtype.val b : ZMod N) → a = b :=
    fun a _ b _ h => Subtype.ext h
  have hcardY : ((Fintype.card ↥X0 : ℝ)) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ↥X0)).ne'
  have hcne : (γ0⁻¹) ^ r / (Fintype.card ↥X0 : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero r (inv_ne_zero hγ0.ne')) hcardY
  have hcxs : Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs =
      (γ0⁻¹) ^ r / (Fintype.card ↥X0 : ℝ) *
        ((Sub436Prefix435.box E xs).card : ℝ) := by
    have h := Sub436Prefix435.common_box E γ0⁻¹ xs
    rwa [hF] at h
  have hcons : Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0)
        (Fin.cons (α := fun _ => ↥X0) x xs) =
      (γ0⁻¹) ^ r / (Fintype.card ↥X0 : ℝ) *
        ∑ y ∈ Sub436Prefix435.box E xs, f0kernel489 X0 (W0of X0) γ0 x y := by
    rw [Sub436Prefix435.cons_common]
    have h := Sub436Prefix435.weight_box E γ0⁻¹ xs
      (fun y : ↥X0 => Sub436Prefix435.normalized E γ0⁻¹ x y)
    rw [hF] at h
    exact h
  have hsum : (∑ y ∈ tupleBox495 X0 xs,
        if (x : ZMod N) + y ∈ W0of X0 then γ0⁻¹ else 0) =
      ∑ y ∈ Sub436Prefix435.box E xs, f0kernel489 X0 (W0of X0) γ0 x y := by
    unfold tupleBox495
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun y _ => ?_
    rfl
  have hcard : ((tupleBox495 X0 xs).card : ℝ) =
      ((Sub436Prefix435.box E xs).card : ℝ) := by
    unfold tupleBox495
    rw [Finset.card_image_of_injOn hinj]
  calc Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0)
          (Fin.cons (α := fun _ => ↥X0) x xs) /
        Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs
      = (∑ y ∈ Sub436Prefix435.box E xs, f0kernel489 X0 (W0of X0) γ0 x y) /
          ((Sub436Prefix435.box E xs).card : ℝ) := by
        rw [hcons, hcxs]
        exact mul_div_mul_left _ _ hcne
    _ = rowOn495 X0 γ0 (tupleBox495 X0 xs) x := by
        unfold rowOn495
        rw [hsum, hcard]

/-! ## §4. ThetaEquid495 interface and the moment theorem at one exponent -/

/-- **ThetaEquid495** (named interface, not discharged here), two clauses:
(i) for every prefix length `r < m` (`m = 2` or `2k`) and tuple `xs` with
`common_f0(xs) ≥ γ0` (written `1 ≤ γ0⁻¹·common`), the tuple box
`T_xs` is nonempty, its `discNorm442` (pair average over `X0 × T_xs`,
Sub546 centre) lies in `[1-δ, 1+δ]`, and the variance of `rowOn495`
over `X0` centred at that discNorm is `≤ θ`;
(ii) small-prefix mass: for every `r < m`,
`P(common_f0(xs) < γ0) ≤ q` under uniform `xs : Fin r → ↥X0` (at
`r = 0` this needs `γ0 ≤ 1`, true at a produced good shift, and `q ≥ 0`).
Clause (ii) is the concentration input that repairs the `(1+L)^R`
loss of Sub436 `high_prefix` at `m = 2k` (see `.md`). -/
def ThetaEquid495 {k N : ℕ} [NeZero N] (B0 X0 : Finset (ZMod N))
    (γ0 δ θ q : ℝ) : Prop :=
  (∀ m : ℕ, m = 2 ∨ m = 2 * k → ∀ r : ℕ, r < m → ∀ xs : Fin r → ↥X0,
    1 ≤ γ0⁻¹ * Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs →
    (tupleBox495 X0 xs).Nonempty ∧
    (1 - δ ≤ discNorm442 B0 (W0of X0) X0 (tupleBox495 X0 xs) ∧
      discNorm442 B0 (W0of X0) X0 (tupleBox495 X0 xs) ≤ 1 + δ) ∧
    var495 B0 X0 γ0 (tupleBox495 X0 xs) ≤ θ) ∧
  (∀ m : ℕ, m = 2 ∨ m = 2 * k → ∀ r : ℕ, r < m →
    weightedExpect uniformWeight (fun xs : Fin r → ↥X0 =>
      if γ0⁻¹ * Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs < 1
        then (1 : ℝ) else 0) ≤ q)

/-- **Moment bound at one exponent** `p'` and order `m ∈ {2, 2k}`,
modulo `ThetaEquid495` and the explicit numeric conditions `hnum`
(step: truncation bound `≤ K`; note `1 ≤ K` is then derived) and
`hbud` (`(1+qm)·K^m ≤ (1+εeq)^{p'}`). -/
theorem moment_le_of_theta495 {k N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 εeq δ θ q Δ K : ℝ} {m p' : ℕ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hq : 0 ≤ q) (hΔ : 0 < Δ)
    (hm : m = 2 ∨ m = 2 * k) (hp' : 2 ≤ p')
    (hTheta : ThetaEquid495 (k := k) B0 X0 γ0 δ θ q)
    (hnum : ((1 + δ) + Δ) ^ (p' - 2) * ((1 + δ) ^ 2 + θ) +
        (γ0⁻¹) ^ p' * θ / Δ ^ 2 ≤ K)
    (hbud : (1 + q * (m : ℝ)) * K ^ m ≤ (1 + εeq) ^ p') :
    weightedExpect uniformWeight
        (fun xs : Fin m → ↥X0 => (gram492 X0 (W0of X0) γ0 xs) ^ p') ≤
      (1 + εeq) ^ p' := by
  classical
  obtain ⟨x0, hx0⟩ := hX0
  haveI : Nonempty ↥X0 := ⟨⟨x0, hx0⟩⟩
  have hK1 : (1 : ℝ) ≤ K := by
    have hA1 : (1 : ℝ) ≤ (1 + δ) + Δ := by linarith [hδ, hΔ]
    have hterm1 : (1 : ℝ) ≤ ((1 + δ) + Δ) ^ (p' - 2) * ((1 + δ) ^ 2 + θ) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((1 + δ) + Δ) ^ (p' - 2) * ((1 + δ) ^ 2 + θ) :=
            mul_le_mul (one_le_pow₀ hA1)
              (by nlinarith [hδ, hθ, sq_nonneg δ] : (1 : ℝ) ≤ (1 + δ) ^ 2 + θ)
              zero_le_one (pow_nonneg (by linarith [hA1]) _)
    have htailnn : (0 : ℝ) ≤ (γ0⁻¹) ^ p' * θ / Δ ^ 2 :=
      div_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hγ0.le) _) hθ)
        (pow_nonneg hΔ.le _)
    exact le_trans hterm1 (le_trans (le_add_of_nonneg_right htailnn) hnum)
  have hstep : ∀ r : ℕ, r < m → ∀ xs : Fin r → ↥X0,
      1 ≤ γ0⁻¹ * Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs →
      weightedExpect uniformWeight (fun x : ↥X0 =>
        (Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0)
            (Fin.cons (α := fun _ => ↥X0) x xs) /
          Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs) ^ p') ≤ K := by
    intro r hr xs hge
    obtain ⟨hTne, ⟨-, hdiscle⟩, hvarle⟩ := hTheta.1 m hm r hr xs hge
    set T : Finset (ZMod N) := tupleBox495 X0 xs with hTdef
    have hmean_eq := weightedExpect_rowOn495_eq_disc495 hγ0eq hγ0 ⟨x0, hx0⟩ T hTne
    have hvar' : weightedExpect uniformWeight
        (fun x : ↥X0 => (rowOn495 X0 γ0 T x -
          weightedExpect uniformWeight (fun x : ↥X0 => rowOn495 X0 γ0 T x)) ^ 2) ≤ θ := by
      unfold var495 at hvarle
      rwa [← hmean_eq] at hvarle
    have hmom := pow_moment_le_of_var495 (Z := fun x : ↥X0 => rowOn495 X0 γ0 T x)
      (Bnd := γ0⁻¹) (μ := 1 + δ) (σ2 := θ) (A := (1 + δ) + Δ) hp'
      (fun x => rowOn495_nonneg495 hγ0 T x)
      (fun x => rowOn495_le495 hγ0 hTne x)
      (inv_nonneg.mpr hγ0.le)
      (by linarith : (0 : ℝ) ≤ 1 + δ)
      (by linarith : (1 + δ) < (1 + δ) + Δ)
      (by rw [hmean_eq]; exact hdiscle)
      hvar'
    have egap : ((1 + δ) + Δ) - (1 + δ) = Δ := by ring
    rw [egap] at hmom
    have e2 : (γ0⁻¹) ^ p' * (θ / Δ ^ 2) = (γ0⁻¹) ^ p' * θ / Δ ^ 2 := by ring
    rw [e2] at hmom
    have hratio : ∀ x : ↥X0,
        Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0)
            (Fin.cons (α := fun _ => ↥X0) x xs) /
          Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs =
          rowOn495 X0 γ0 T x :=
      fun x => common_cons_div_eq_rowOn495 X0 hγ0 xs x
    calc weightedExpect uniformWeight (fun x : ↥X0 =>
          (Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0)
              (Fin.cons (α := fun _ => ↥X0) x xs) /
            Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs) ^ p')
        = weightedExpect uniformWeight
            (fun x : ↥X0 => (rowOn495 X0 γ0 T x) ^ p') := by
          refine congrArg (weightedExpect uniformWeight) (funext fun x => ?_)
          rw [hratio x]
      _ ≤ ((1 + δ) + Δ) ^ (p' - 2) * ((1 + δ) ^ 2 + θ) +
            (γ0⁻¹) ^ p' * θ / Δ ^ 2 := hmom
      _ ≤ K := hnum
  have hgrid := grid_le_of_step495 (f0kernel489 X0 (W0of X0) γ0)
    (B := γ0⁻¹) (K := K) (q := q) (inv_pos.mpr hγ0) hK1 hq
    (fun x y => ⟨f0kernel489_nonneg490 hγ0 x y, f0kernel489_le495 hγ0 x y⟩)
    (R := m) (s := p') hstep (fun r hr => hTheta.2 m hm r hr)
  calc weightedExpect uniformWeight
        (fun xs : Fin m → ↥X0 => (gram492 X0 (W0of X0) γ0 xs) ^ p')
      = weightedExpect uniformWeight
          (fun xs : Fin m → ↥X0 =>
            Sub436Prefix435.common (f0kernel489 X0 (W0of X0) γ0) xs ^ p') := rfl
    _ ≤ (1 + q * (m : ℝ)) * K ^ m := hgrid
    _ ≤ (1 + εeq) ^ p' := hbud

/-! ## §5. The two Mom489 exponents; Sub545 consumption forms -/

/-- **Two-exponent moment bound** (the instances Sub545Dom consumes):
`m = 2, p' = 9216k²(p+1)` and `m = 2k, p' = kp`, modulo
`ThetaEquid495` and the explicit numeric conditions at each exponent. -/
theorem momentKM492avg_two_exp495 {k N : ℕ} [NeZero N] {p : ℕ}
    {B0 X0 : Finset (ZMod N)} {γ0 εeq δ θ q Δ K2 K2k : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hq : 0 ≤ q) (hΔ : 0 < Δ)
    (hp2 : 2 ≤ 9216 * k ^ 2 * (p + 1)) (hp2k : 2 ≤ k * p)
    (hTheta : ThetaEquid495 (k := k) B0 X0 γ0 δ θ q)
    (hnum2 : ((1 + δ) + Δ) ^ ((9216 * k ^ 2 * (p + 1)) - 2) * ((1 + δ) ^ 2 + θ) +
        (γ0⁻¹) ^ (9216 * k ^ 2 * (p + 1)) * θ / Δ ^ 2 ≤ K2)
    (hnum2k : ((1 + δ) + Δ) ^ ((k * p) - 2) * ((1 + δ) ^ 2 + θ) +
        (γ0⁻¹) ^ (k * p) * θ / Δ ^ 2 ≤ K2k)
    (hbud2 : (1 + q * 2) * K2 ^ 2 ≤ (1 + εeq) ^ (9216 * k ^ 2 * (p + 1)))
    (hbud2k : (1 + q * (2 * (k : ℝ))) * K2k ^ (2 * k) ≤ (1 + εeq) ^ (k * p)) :
    weightedExpect uniformWeight
        (fun xs : Fin 2 → ↥X0 =>
          (gram492 X0 (W0of X0) γ0 xs) ^ (9216 * k ^ 2 * (p + 1))) ≤
      (1 + εeq) ^ (9216 * k ^ 2 * (p + 1)) ∧
    weightedExpect uniformWeight
        (fun xs : Fin (2 * k) → ↥X0 =>
          (gram492 X0 (W0of X0) γ0 xs) ^ (k * p)) ≤
      (1 + εeq) ^ (k * p) := by
  refine ⟨moment_le_of_theta495 hγ0eq hγ0 hX0 hδ hθ hq hΔ (Or.inl rfl) hp2
    hTheta hnum2 (by push_cast; exact hbud2), ?_⟩
  exact moment_le_of_theta495 hγ0eq hγ0 hX0 hδ hθ hq hΔ (Or.inr rfl) hp2k
    hTheta hnum2k (by push_cast; exact hbud2k)

/-- **Grid form at the two exponents** (Sub545Dom `grid_le_of_avg494`
consumption, with the two-exponent bound in place of the literal
`∀p'` `MomentKM492avg`): `uniformGridRawMoment r s f0 ≤ (1+εeq)^s`
at `(r,s) = (2, 9216k²(p+1))` and `(2k, kp)`. -/
theorem grid_le_of_moment_two_exp495 {k N : ℕ} [NeZero N] {p : ℕ}
    {B0 X0 : Finset (ZMod N)} {γ0 εeq δ θ q Δ K2 K2k : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hq : 0 ≤ q) (hΔ : 0 < Δ)
    (hp2 : 2 ≤ 9216 * k ^ 2 * (p + 1)) (hp2k : 2 ≤ k * p)
    (hTheta : ThetaEquid495 (k := k) B0 X0 γ0 δ θ q)
    (hnum2 : ((1 + δ) + Δ) ^ ((9216 * k ^ 2 * (p + 1)) - 2) * ((1 + δ) ^ 2 + θ) +
        (γ0⁻¹) ^ (9216 * k ^ 2 * (p + 1)) * θ / Δ ^ 2 ≤ K2)
    (hnum2k : ((1 + δ) + Δ) ^ ((k * p) - 2) * ((1 + δ) ^ 2 + θ) +
        (γ0⁻¹) ^ (k * p) * θ / Δ ^ 2 ≤ K2k)
    (hbud2 : (1 + q * 2) * K2 ^ 2 ≤ (1 + εeq) ^ (9216 * k ^ 2 * (p + 1)))
    (hbud2k : (1 + q * (2 * (k : ℝ))) * K2k ^ (2 * k) ≤ (1 + εeq) ^ (k * p))
    {r s : ℕ}
    (hspec : (r = 2 ∧ s = 9216 * k ^ 2 * (p + 1)) ∨
      (r = 2 * k ∧ s = k * p)) :
    uniformGridRawMoment r s (f0kernel489 X0 (W0of X0) γ0) ≤ (1 + εeq) ^ s := by
  obtain ⟨hmom2, hmom2k⟩ := momentKM492avg_two_exp495 hγ0eq hγ0 hX0 hδ hθ hq hΔ
    hp2 hp2k hTheta hnum2 hnum2k hbud2 hbud2k
  rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Sub436Prefix435.grid]
    exact hmom2
  · rw [Sub436Prefix435.grid]
    exact hmom2k

/-- **Mom489 modulo ThetaEquid495 + numeric conditions**, at the given
even `p` (the two-exponent form of Sub536 `mom489_of_MomentKM492avg`;
the literal `∀p'` hypothesis there is replaced by the two instances
actually consumed, cf. Sub545Dom header). -/
theorem mom489_of_theta495 {k N : ℕ} [NeZero N] (hk : 0 < k) {p : ℕ}
    {B0 X0 : Finset (ZMod N)} {γ0 α εeq δ θ q Δ K2 K2k : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hq : 0 ≤ q) (hΔ : 0 < Δ)
    (hp2 : 2 ≤ 9216 * k ^ 2 * (p + 1)) (hp2k : 2 ≤ k * p)
    (hTheta : ThetaEquid495 (k := k) B0 X0 γ0 δ θ q)
    (hnum2 : ((1 + δ) + Δ) ^ ((9216 * k ^ 2 * (p + 1)) - 2) * ((1 + δ) ^ 2 + θ) +
        (γ0⁻¹) ^ (9216 * k ^ 2 * (p + 1)) * θ / Δ ^ 2 ≤ K2)
    (hnum2k : ((1 + δ) + Δ) ^ ((k * p) - 2) * ((1 + δ) ^ 2 + θ) +
        (γ0⁻¹) ^ (k * p) * θ / Δ ^ 2 ≤ K2k)
    (hbud2 : (1 + q * 2) * K2 ^ 2 ≤ (1 + εeq) ^ (9216 * k ^ 2 * (p + 1)))
    (hbud2k : (1 + q * (2 * (k : ℝ))) * K2k ^ (2 * k) ≤ (1 + εeq) ^ (k * p))
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hpge : 2 ≤ p) (hpeven : Even p)
    (hpcond : ((4 * (2 / α)) ^ k) ^ 3 ≤ (2 : ℝ) ^ p) :
    Mom489 k X0 (W0of X0) γ0 α := by
  classical
  obtain ⟨hε1, -, -⟩ := eps_budget490 hk hε0 hεbudget
  obtain ⟨hmom2, hmom2k⟩ := momentKM492avg_two_exp495 hγ0eq hγ0 hX0 hδ hθ hq hΔ
    hp2 hp2k hTheta hnum2 hnum2k hbud2 hbud2k
  refine ⟨p, hpge, hpeven, hpcond, ?_, ?_⟩
  · have hgrid : uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (f0kernel489 X0 (W0of X0) γ0) ≤
        (1 + εeq) ^ ((9216 * k ^ 2) * (p + 1)) := by
      rw [Sub436Prefix435.grid]
      exact hmom2
    refine le_trans hgrid ?_
    exact one_add_eps_pow_le490 hk hε0 hεbudget (p + 1)
  · have hgrid : uniformGridRawMoment (2 * k) (k * p)
        (f0kernel489 X0 (W0of X0) γ0) ≤ (1 + εeq) ^ (k * p) := by
      rw [Sub436Prefix435.grid]
      exact hmom2k
    refine le_trans hgrid ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

end

#print axioms grid_le_of_step495
#print axioms pow_moment_le_of_var495
#print axioms weightedExpect_rowOn495_eq_disc495
#print axioms common_cons_div_eq_rowOn495
#print axioms moment_le_of_theta495
#print axioms momentKM492avg_two_exp495
#print axioms grid_le_of_moment_two_exp495
#print axioms mom489_of_theta495

end Erdos787Analytic.Sub548Moment495
