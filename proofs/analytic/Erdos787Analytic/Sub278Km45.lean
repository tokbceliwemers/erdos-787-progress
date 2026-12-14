import Erdos787Analytic.Sub270Km44

/-!
# Sub260: KM Corollary 4.5 (sifting a robust witness)

Scratch only: `C:\Temp\opencode\sub260_km45.lean` (+ report
`C:\Temp\opencode\sub260_km45.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub260_km45.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §4.1, Corollary 4.5
("Sifting a robust witness", verbatim in the report). Proof in the paper:
"Apply the sifting lemma with `f := 𝟙_S` and
`k' = ⌈k + 2 lg(32/ε)/ε⌉` when `ε < 1/2`, `⌈k + 20⌉` when `ε ≥ 1/2`."
Here Lemma 4.4 is Sub270's `lemma44_density_gen259`/`lemma44_density259`
(density layer `innerExp259`/`knormPow259`/`wedgePow259`/`starDens259`).
We use a single explicit `k'` (`kPrime260`, coefficient `8` with natural
log and `ε̄ = min ε 1`, plus `2`) into which the paper's two cases are
absorbed; it still yields the paper's `2^{-O(dk)}` / `ε^{O(d/ε)}` density
shape, with the explicit constant `1000` in place of the paper's `O(·)`
(`cor45_paper260`). Nothing here discharges `KMInput230` (Sub230).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub241KMFormal
open Erdos787Analytic.Sub266KmSpectral
open Erdos787Analytic.Sub270Km44

namespace Erdos787Analytic.Sub278Km45

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Definitions: `ε̄`, the sub-level set `S`, its indicator, and `k'`

Paper (§4.1, Corollary 4.5): `S := {x ∈ G : (A⋆A)(x) ≤ 1 + ε/2}` and
`ε̄ = min{1, ε}`. The sifting exponent in the paper proof is
(piecewise) `k' = ⌈k + 2 lg(32/ε)/ε⌉` / `⌈k + 20⌉`; we use the unified
explicit exponent below (see §3 for why the decay estimate goes through,
and the report for the comparison, including a numeric check that the
paper's `+20` branch is tight-to-failing for the crude ratio estimate at
`ε ≈ 1/2`, which the unified formula avoids). -/

/-- Paper's `ε̄ = min{1, ε}`. -/
noncomputable def epsBar260 (ε : ℝ) : ℝ := min ε 1

/-- The sub-level set `S = {x : (A⋆A)(x) ≤ 1 + ε/2}` of Corollary 4.5. -/
noncomputable def subLevel260 (A : Finset G) (ε : ℝ) : Finset G :=
  Finset.univ.filter (fun x => starDens259 A x ≤ 1 + ε / 2)

/-- The indicator `𝟙_S` as a real function on `G`. -/
noncomputable def indSub260 (A : Finset G) (ε : ℝ) : G → ℝ :=
  fun x => if x ∈ subLevel260 A ε then 1 else 0

/-- The super-level indicator `𝟙{A⋆A ≥ 1 + ε/2}` of the paper's remark
after Corollary 4.5 (the robust-witness function `f`). -/
noncomputable def indSuper260 (A : Finset G) (ε : ℝ) : G → ℝ :=
  fun x => if 1 + ε / 2 ≤ starDens259 A x then 1 else 0

/-- Unified explicit sifting exponent replacing the paper's piecewise
`k'`: `k' = k + ⌈8·ln(32/ε̄)/ε̄⌉₊ + 2` (natural log; `8·ln = 8·ln2·lg`,
so for `ε < 1/2` this is `k + (8 ln 2)·lg(32/ε)/ε + O(1)`, the paper's
shape with a larger constant). -/
noncomputable def kPrime260 (k : ℕ) (ε : ℝ) : ℕ :=
  k + Nat.ceil (8 * Real.log (32 / epsBar260 ε) / epsBar260 ε) + 2

theorem epsBar260_pos {ε : ℝ} (hε : 0 < ε) : 0 < epsBar260 ε :=
  lt_min hε one_pos

theorem epsBar260_le_one (ε : ℝ) : epsBar260 ε ≤ 1 := min_le_right _ _

theorem epsBar260_le (ε : ℝ) : epsBar260 ε ≤ ε := min_le_left _ _

theorem one_le_kPrime260 (k : ℕ) (ε : ℝ) : 1 ≤ kPrime260 k ε := by
  unfold kPrime260
  omega

theorem two_le_kPrime260 (k : ℕ) (ε : ℝ) : 2 ≤ kPrime260 k ε := by
  unfold kPrime260
  omega

theorem le_kPrime260 (k : ℕ) (ε : ℝ) : k ≤ kPrime260 k ε := by
  unfold kPrime260
  omega

theorem indSub260_nonneg (A : Finset G) (ε : ℝ) (x : G) :
    0 ≤ indSub260 A ε x := by
  unfold indSub260
  split_ifs <;> norm_num

theorem indSub260_le_one (A : Finset G) (ε : ℝ) (x : G) :
    indSub260 A ε x ≤ 1 := by
  unfold indSub260
  split_ifs <;> norm_num

/-- `𝔼_x 𝟙_S(x) ≤ 1`: the expectation of an indicator is at most `1`. -/
theorem expect_indSub260_le_one (A : Finset G) (ε : ℝ) :
    expectReal259 (indSub260 A ε) ≤ 1 := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hsum : (∑ x : G, indSub260 A ε x) ≤ (Fintype.card G : ℝ) := by
    calc (∑ x : G, indSub260 A ε x) ≤ ∑ _x : G, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => indSub260_le_one A ε x
      _ = (Fintype.card G : ℝ) := by simp
  unfold expectReal259
  calc (Fintype.card G : ℝ)⁻¹ * (∑ x : G, indSub260 A ε x)
      ≤ (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hNpos)

/-! ## §1. Monotonicity of the `k`-norm on the probability space `G`

Paper §3.1: "`‖f‖_k ≤ ‖f‖_{k'}` for `1 ≤ k ≤ k'`" (Jensen). Corollary 4.5
uses this with `‖A⋆A‖_k ≥ 1 + ε` to get `‖A⋆A‖_{k'} ≥ 1 + ε` at the larger
sifting exponent `k' ≥ k`. Proved here from Mathlib's finite-sum Hölder
power bound `Real.rpow_sum_le_const_mul_sum_rpow` applied to `|f|^k` at
the real exponent `p = k'/k ≥ 1`. -/

theorem knormPow_rpow_le260 (f : G → ℝ) {k K : ℕ} (hk : 0 < k) (hkK : k ≤ K) :
    (knormPow259 f k) ^ ((K : ℝ) / (k : ℝ)) ≤ knormPow259 f K := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hKR : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hkR (by exact_mod_cast hkK)
  have hp : (1 : ℝ) ≤ (K : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkR]
    simp only [one_mul]
    exact_mod_cast hkK
  set p : ℝ := (K : ℝ) / (k : ℝ) with hpdef
  have hH := Real.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset G))
    (f := fun x => |f x| ^ k) hp
  have hterm : ∀ x : G, (|f x| ^ k) ^ p = |f x| ^ K := by
    intro x
    rw [hpdef, ← Real.rpow_natCast (|f x|) K, ← Real.rpow_natCast (|f x|) k,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have hsum_sq : (∑ x : G, |(fun x => |f x| ^ k) x| ^ p)
      = ∑ x : G, |f x| ^ K := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [abs_pow, abs_abs]
    exact hterm x
  have hsum_abs : (∑ x : G, |(fun x => |f x| ^ k) x|)
      = ∑ x : G, |f x| ^ k := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [abs_pow, abs_abs]
  rw [hsum_abs, hsum_sq] at hH
  simp only [Finset.card_univ] at hH
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hSk_nonneg : (0 : ℝ) ≤ ∑ x : G, |f x| ^ k :=
    Finset.sum_nonneg fun x _ => pow_nonneg (abs_nonneg _) _
  have hcoeff : (((Fintype.card G : ℝ)⁻¹) ^ p) * ((Fintype.card G : ℝ) ^ (p - 1))
      = (Fintype.card G : ℝ)⁻¹ := by
    rw [Real.inv_rpow hNpos.le, Real.rpow_sub hNpos]
    simp only [Real.rpow_one]
    field_simp
  calc (knormPow259 f k) ^ p
      = (((Fintype.card G : ℝ)⁻¹) ^ p) * (∑ x : G, |f x| ^ k) ^ p := by
        unfold knormPow259 expectReal259
        rw [Real.mul_rpow (inv_nonneg.mpr hNpos.le) hSk_nonneg]
    _ ≤ (((Fintype.card G : ℝ)⁻¹) ^ p)
          * (((Fintype.card G : ℝ) ^ (p - 1)) * (∑ x : G, |f x| ^ K)) :=
        mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg (inv_nonneg.mpr hNpos.le) p)
    _ = (Fintype.card G : ℝ)⁻¹ * (∑ x : G, |f x| ^ K) := by
        rw [← mul_assoc, hcoeff]
    _ = knormPow259 f K := by
        unfold knormPow259 expectReal259
        rfl

/-- **(`k`-norm monotonicity, KM §3.1)** `‖f‖_k ≤ ‖f‖_K` for `0 < k ≤ K`
(natural exponents). -/
theorem knorm259_mono260 (f : G → ℝ) {k K : ℕ} (hk : 0 < k) (hkK : k ≤ K) :
    knorm259 f k ≤ knorm259 f K := by
  have hKR : (0 : ℝ) < (K : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ)) (by exact_mod_cast hkK)
  have h := knormPow_rpow_le260 f hk hkK
  have h2 := Real.rpow_le_rpow
    (Real.rpow_nonneg (knormPow259_nonneg f k) _) h
    (inv_nonneg.mpr hKR.le)
  rw [← Real.rpow_mul (knormPow259_nonneg f k)] at h2
  have hexp : ((K : ℝ) / (k : ℝ)) * (K : ℝ)⁻¹ = (k : ℝ)⁻¹ := by
    field_simp
  rw [hexp] at h2
  exact h2

/-- Lower bound transfer: `1 + ε ≤ ‖f‖_k` and `k ≤ K` give
`(1 + ε)^K ≤ ‖f‖_K^K` (written with `knormPow259` for `‖f‖_K^K`). -/
theorem knormPow_lower_of_le260 (f : G → ℝ) {k K : ℕ} (hk : 0 < k) (hkK : k ≤ K)
    {ε : ℝ} (hε : 0 < ε) (h : 1 + ε ≤ knorm259 f k) :
    (1 + ε) ^ K ≤ knormPow259 f K := by
  have hKpos : 0 < K := lt_of_lt_of_le hk hkK
  have hmono := knorm259_mono260 f hk hkK
  have hknn : (0 : ℝ) ≤ knorm259 f k :=
    Real.rpow_nonneg (knormPow259_nonneg f k) _
  calc (1 + ε) ^ K ≤ (knorm259 f k) ^ K :=
        pow_le_pow_left₀ (by linarith) h K
    _ ≤ (knorm259 f K) ^ K := pow_le_pow_left₀ hknn hmono K
    _ = knormPow259 f K := knorm259_pow f K (by omega)

/-! ## §2. The wedge mass on `S` at exponent `k'`

On `S`, `(A⋆A)(x) ≤ 1 + ε/2 ≤ (1 + ε/2)` and `‖A⋆A‖_{k'} ≥ 1 + ε`, so
pointwise `(A⋆A)^{∧k'}(x) = ((A⋆A)(x)/‖A⋆A‖_{k'})^{k'} ≤ r^{k'}` with
`r = (1 + ε/2)/(1 + ε) < 1`; hence `⟨(A⋆A)^{∧k'}, 𝟙_S⟩ ≤ r^{k'}`. -/

theorem ratio_nonneg260 {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (1 + ε / 2) / (1 + ε) := by positivity

theorem wedge_le260 {A : Finset G} (hA : A.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {k K : ℕ} (hk : 0 < k) (hkK : k ≤ K)
    (hk_norm : 1 + ε ≤ knorm259 (starDens259 A) k) {x : G}
    (hxS : x ∈ subLevel260 A ε) :
    wedgePow259 (starDens259 A) K x ≤ ((1 + ε / 2) / (1 + ε)) ^ K := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le hk hkK
  have hxle : starDens259 A x ≤ 1 + ε / 2 := (Finset.mem_filter.mp hxS).2
  have hDxnn : 0 ≤ starDens259 A x := starDens259_nonneg hA x
  have hlower := knormPow_lower_of_le260 (starDens259 A) hk hkK hε hk_norm
  have hwedge_eq : wedgePow259 (starDens259 A) K x
      = (starDens259 A x) ^ K / knormPow259 (starDens259 A) K := by
    unfold wedgePow259
    rw [div_pow, knorm259_pow _ K (by omega)]
  rw [hwedge_eq, div_pow]
  have hnum : (starDens259 A x) ^ K ≤ (1 + ε / 2) ^ K :=
    pow_le_pow_left₀ hDxnn hxle K
  have hdenpos : (0 : ℝ) < (1 + ε) ^ K := by positivity
  have hknpos : (0 : ℝ) < knormPow259 (starDens259 A) K :=
    lt_of_lt_of_le hdenpos hlower
  rw [div_le_div_iff₀ hknpos hdenpos]
  exact mul_le_mul hnum hlower (pow_nonneg (by linarith) K) (pow_nonneg (by linarith) K)

/-- `⟨(A⋆A)^{∧K}, 𝟙_S⟩ ≤ r^K` for any `K ≥ k ≥ 1` with `‖A⋆A‖_k ≥ 1 + ε`. -/
theorem innerExp_wedge_indSub_le260 {A : Finset G} (hA : A.Nonempty)
    {ε : ℝ} (hε : 0 < ε) {k K : ℕ} (hk : 0 < k) (hkK : k ≤ K)
    (hk_norm : 1 + ε ≤ knorm259 (starDens259 A) k) :
    innerExp259 (wedgePow259 (starDens259 A) K) (indSub260 A ε)
      ≤ ((1 + ε / 2) / (1 + ε)) ^ K := by
  classical
  have hrnn : 0 ≤ ((1 + ε / 2) / (1 + ε)) ^ K :=
    pow_nonneg (ratio_nonneg260 hε) K
  have hterm : ∀ x : G, wedgePow259 (starDens259 A) K x * indSub260 A ε x
      ≤ (((1 + ε / 2) / (1 + ε)) ^ K) * indSub260 A ε x := by
    intro x
    by_cases hxS : x ∈ subLevel260 A ε
    · have hind : indSub260 A ε x = 1 := by simp [indSub260, hxS]
      rw [hind, mul_one, mul_one]
      exact wedge_le260 hA hε hk hkK hk_norm hxS
    · have hind : indSub260 A ε x = 0 := by simp [indSub260, hxS]
      rw [hind, mul_zero, mul_zero]
  have hexp_eq : expectReal259 (fun x => (((1 + ε / 2) / (1 + ε)) ^ K) * indSub260 A ε x)
      = (((1 + ε / 2) / (1 + ε)) ^ K) * expectReal259 (indSub260 A ε) := by
    unfold expectReal259
    rw [← Finset.mul_sum]
    ring
  calc innerExp259 (wedgePow259 (starDens259 A) K) (indSub260 A ε)
      ≤ expectReal259 (fun x => (((1 + ε / 2) / (1 + ε)) ^ K) * indSub260 A ε x) := by
        unfold innerExp259 expectReal259
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => hterm x)
          (inv_nonneg.mpr (cardG_posR259 (G := G)).le)
    _ = (((1 + ε / 2) / (1 + ε)) ^ K) * expectReal259 (indSub260 A ε) := hexp_eq
    _ ≤ (((1 + ε / 2) / (1 + ε)) ^ K) * 1 :=
        mul_le_mul_of_nonneg_left (expect_indSub260_le_one A ε) hrnn
    _ = ((1 + ε / 2) / (1 + ε)) ^ K := mul_one _

/-! ## §3. The ratio decay at `k'`: `r^{k'} ≤ ε̄/32`

With `a = ε̄/4` one has `1/r = 1 + ε/(2+ε) ≥ 1 + a` (since
`(1+ε/2)(1+a) ≤ 1+ε`), and `log(1+a) ≥ 2a/(a+2) ≥ a/2 = ε̄/8`
(Mathlib `Real.le_log_one_add_of_nonneg`). Hence
`(1+a)^{k'} ≥ 32/ε̄` as soon as `k'·ε̄/8 ≥ log(32/ε̄)`, which is the
definition of `kPrime260`; therefore `r^{k'} ≤ ε̄/32`. -/

theorem ratio_le_inv260 {ε : ℝ} (hε : 0 < ε) :
    (1 + ε / 2) / (1 + ε) ≤ (1 + epsBar260 ε / 4)⁻¹ := by
  have hεbpos : 0 < epsBar260 ε := epsBar260_pos hε
  have hεble1 : epsBar260 ε ≤ 1 := epsBar260_le_one ε
  have hεbleε : epsBar260 ε ≤ ε := epsBar260_le ε
  have hcross : (1 + ε / 2) * (1 + epsBar260 ε / 4) ≤ 1 * (1 + ε) := by
    have hprod : ε * epsBar260 ε ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left hεble1 hε.le
    nlinarith [hprod, hεbleε, hε]
  have h := (div_le_div_iff₀ (show (0 : ℝ) < 1 + ε by linarith)
    (show (0 : ℝ) < 1 + epsBar260 ε / 4 by linarith)).mpr hcross
  simpa [one_div] using h

theorem epsBar_log_ge260 {ε : ℝ} (hε : 0 < ε) :
    epsBar260 ε / 8 ≤ Real.log (1 + epsBar260 ε / 4) := by
  have hεbpos : 0 < epsBar260 ε := epsBar260_pos hε
  have hεble1 : epsBar260 ε ≤ 1 := epsBar260_le_one ε
  have h := Real.le_log_one_add_of_nonneg
    (show (0 : ℝ) ≤ epsBar260 ε / 4 by positivity)
  have h2 : epsBar260 ε / 8
      ≤ 2 * (epsBar260 ε / 4) / (epsBar260 ε / 4 + 2) := by
    rw [le_div_iff₀ (show (0 : ℝ) < epsBar260 ε / 4 + 2 by linarith)]
    have hsq : epsBar260 ε * epsBar260 ε ≤ epsBar260 ε * 1 :=
      mul_le_mul_of_nonneg_left hεble1 hεbpos.le
    nlinarith [hsq, hεbpos]
  linarith [h, h2]

theorem kPrime260_ge_expression (k : ℕ) {ε : ℝ} (_hε : 0 < ε) :
    8 * Real.log (32 / epsBar260 ε) / epsBar260 ε
      ≤ (kPrime260 k ε : ℝ) := by
  have hceil := Nat.le_ceil (8 * Real.log (32 / epsBar260 ε) / epsBar260 ε)
  have hle : (Nat.ceil (8 * Real.log (32 / epsBar260 ε) / epsBar260 ε) : ℝ)
      ≤ (kPrime260 k ε : ℝ) := by
    unfold kPrime260
    push_cast
    linarith
  linarith [hceil, hle]

/-- **Ratio decay**: `((1+ε/2)/(1+ε))^{k'} ≤ ε̄/32` for
`k' = kPrime260 k ε`. This is the quantitative content of the paper's
choice of `k'` (with our larger constants). -/
theorem ratio_pow_kPrime260_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((1 + ε / 2) / (1 + ε)) ^ (kPrime260 k ε) ≤ epsBar260 ε / 32 := by
  classical
  set K : ℕ := kPrime260 k ε with hKdef
  have hεbpos : 0 < epsBar260 ε := epsBar260_pos hε
  have hεbne : epsBar260 ε ≠ 0 := ne_of_gt hεbpos
  have h32pos : (0 : ℝ) < 32 / epsBar260 ε := by positivity
  have ha1pos : (0 : ℝ) < 1 + epsBar260 ε / 4 := by linarith
  have hKlog : Real.log (32 / epsBar260 ε)
      ≤ (K : ℝ) * Real.log (1 + epsBar260 ε / 4) := by
    calc Real.log (32 / epsBar260 ε)
        = (8 * Real.log (32 / epsBar260 ε) / epsBar260 ε) * (epsBar260 ε / 8) := by
          field_simp
      _ ≤ (K : ℝ) * (epsBar260 ε / 8) :=
          mul_le_mul_of_nonneg_right (kPrime260_ge_expression k hε)
            (by linarith [hεbpos])
      _ ≤ (K : ℝ) * Real.log (1 + epsBar260 ε / 4) :=
          mul_le_mul_of_nonneg_left (epsBar_log_ge260 hε) (Nat.cast_nonneg K)
  have hpow_ge : 32 / epsBar260 ε ≤ (1 + epsBar260 ε / 4) ^ K := by
    calc 32 / epsBar260 ε = Real.exp (Real.log (32 / epsBar260 ε)) :=
          (Real.exp_log h32pos).symm
      _ ≤ Real.exp ((K : ℝ) * Real.log (1 + epsBar260 ε / 4)) :=
          Real.exp_le_exp.mpr hKlog
      _ = (1 + epsBar260 ε / 4) ^ K := by
          rw [Real.exp_nat_mul, Real.exp_log ha1pos]
  calc (((1 + ε / 2) / (1 + ε)) ^ K)
      ≤ ((1 + epsBar260 ε / 4)⁻¹) ^ K :=
        pow_le_pow_left₀ (ratio_nonneg260 hε) (ratio_le_inv260 hε) K
    _ = ((1 + epsBar260 ε / 4) ^ K)⁻¹ := by rw [inv_pow]
    _ ≤ (32 / epsBar260 ε)⁻¹ :=
        (inv_le_inv₀ (pow_pos ha1pos K) h32pos).mpr hpow_ge
    _ = epsBar260 ε / 32 := by rw [inv_div]

/-! ## §4. Corollary 4.5 (core form, sifted witness exhibited)

Apply Lemma 4.4 (Sub270) at exponent `K = k'` with `f = 𝟙_S`: the weight
is `≤ 2·⟨(A⋆A)^{∧K}, 𝟙_S⟩ ≤ 2·r^K ≤ ε̄/16` by §2–§3, and the size bounds
are Lemma 4.4's `½δ^K‖A⋆A‖_K^K` and `½δ^K`. -/

/-- **KM Corollary 4.5, sifted form**: under `‖A⋆A‖_k ≥ 1 + ε`
(`0 < k`, natural), some shift tuple gives a sifted
`A'(s) ⊆ A` with `⟨A'(s)⋆A'(s), 𝟙_S⟩ ≤ ε̄/16` and
`|A'(s)|/|G| ≥ ½δ^{k'}‖A⋆A‖_{k'}^{k'} ≥ ½δ^{k'}`, where `δ = |A|/|G|`
and `k' = kPrime260 k ε`. -/
theorem cor45_gen260 (A : Finset G) (hA : A.Nonempty) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε)
    (hk_norm : 1 + ε ≤ knorm259 (starDens259 A) k) :
    ∃ s : Fin (kPrime260 k ε - 1) → G,
      siftSetGen258 A s ⊆ A
      ∧ innerExp259 (starDens259 (siftSetGen258 A s)) (indSub260 A ε)
          ≤ epsBar260 ε / 16
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε))
          * knormPow259 (starDens259 A) (kPrime260 k ε)
        ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε))
        ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  set K : ℕ := kPrime260 k ε with hKdef
  have hKge : k ≤ K := le_kPrime260 k ε
  have hK2 : 2 ≤ K := two_le_kPrime260 k ε
  obtain ⟨s, hsub, hw, hsize, hsize2⟩ :=
    lemma44_density_gen259 A hA (K - 1) (indSub260 A ε)
      (fun x => indSub260_nonneg A ε x)
  have hk_eq : K - 1 + 1 = K := by omega
  rw [hk_eq] at hw hsize hsize2
  have hwedge := innerExp_wedge_indSub_le260 hA hε hk hKge hk_norm (K := K)
  have hratio := ratio_pow_kPrime260_le k hε
  refine ⟨s, hsub, ?_, hsize, hsize2⟩
  calc innerExp259 (starDens259 (siftSetGen258 A s)) (indSub260 A ε)
      ≤ 2 * innerExp259 (wedgePow259 (starDens259 A) K) (indSub260 A ε) := hw
    _ ≤ 2 * (((1 + ε / 2) / (1 + ε)) ^ K) :=
        mul_le_mul_of_nonneg_left hwedge (by norm_num)
    _ ≤ epsBar260 ε / 16 := by linarith [hratio]

/-- **KM Corollary 4.5, core form** (paper's `∃ A' ⊆ A` shape) -/
theorem cor45_core260 (A : Finset G) (hA : A.Nonempty) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε)
    (hk_norm : 1 + ε ≤ knorm259 (starDens259 A) k) :
    ∃ B : Finset G, B ⊆ A
      ∧ innerExp259 (starDens259 B) (indSub260 A ε)
          ≤ epsBar260 ε / 16
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε))
          * knormPow259 (starDens259 A) (kPrime260 k ε)
        ≤ (B.card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε))
        ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := by
  obtain ⟨s, hsub, hw, hsize, hsize2⟩ := cor45_gen260 A hA k hk ε hε hk_norm
  exact ⟨siftSetGen258 A s, hsub, hw, hsize, hsize2⟩

/-! ## §5. Density bound in the paper's `O(·)` shape (explicit constant)

From `½δ^{k'} ≤ |B|/|G|` and `δ ≥ 2^{-d}` one gets
`(2^{d·k'+1})⁻¹ ≤ |B|/|G|`. The paper states this as
`|A'|/|G| ≥ 2^{-O(dk)}·ε^{O(d/ε)}` (`ε < 1/2`) and `≥ 2^{-O(dk)}`
(`ε ≥ 1/2`). Below `1000` is an explicit admissible constant in place of
each `O(·)` (our `k'` has a larger coefficient than the paper's, so the
constant is chosen generously). -/

theorem density_lower_inv_pow260 {A B : Finset G} {d K : ℕ}
    (hδ : ((2 : ℝ) ^ d)⁻¹ ≤ (A.card : ℝ) / (Fintype.card G : ℝ))
    (hsize2 : (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ K)
      ≤ (B.card : ℝ) / (Fintype.card G : ℝ)) :
    ((2 : ℝ) ^ (d * K + 1))⁻¹ ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := by
  calc ((2 : ℝ) ^ (d * K + 1))⁻¹
      = (1 / 2 : ℝ) * (((2 : ℝ) ^ d)⁻¹) ^ K := by
        rw [pow_succ, mul_inv, inv_pow, ← pow_mul]
        ring
    _ ≤ (1 / 2 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ K) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hδ K) (by norm_num)
    _ ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := hsize2

theorem kPrime_le_of_half_le260 (k : ℕ) {ε : ℝ} (hεhalf : (1 : ℝ) / 2 ≤ ε) :
    kPrime260 k ε ≤ k + 82 := by
  have hεpos : (0 : ℝ) < ε := lt_of_lt_of_le (by norm_num) hεhalf
  have hεble : (1 : ℝ) / 2 ≤ epsBar260 ε := by
    unfold epsBar260
    exact le_min hεhalf (by norm_num)
  have hεbpos : (0 : ℝ) < epsBar260 ε := lt_of_lt_of_le (by norm_num) hεble
  have hlog_le : Real.log (32 / epsBar260 ε) ≤ 5 := by
    have hle64 : 32 / epsBar260 ε ≤ 64 := by
      rw [div_le_iff₀ hεbpos]
      nlinarith [hεble]
    calc Real.log (32 / epsBar260 ε) ≤ Real.log 64 :=
          Real.log_le_log (by positivity) hle64
      _ = 6 * Real.log 2 := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 5 := by linarith [Real.log_two_lt_d9]
  have hE : 8 * Real.log (32 / epsBar260 ε) / epsBar260 ε ≤ 80 := by
    rw [div_le_iff₀ hεbpos]
    nlinarith [hlog_le, hεble]
  have hceil : Nat.ceil (8 * Real.log (32 / epsBar260 ε) / epsBar260 ε) ≤ 80 :=
    Nat.ceil_le.mpr (by exact_mod_cast hE)
  unfold kPrime260
  omega

theorem kPrime_real_le_of_lt_half260 (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hεhalf : ε < 1 / 2) :
    (kPrime260 k ε : ℝ)
      ≤ (k : ℝ) + 48 * Real.log ε⁻¹ / ε + 3 := by
  classical
  have hεb : epsBar260 ε = ε := min_eq_left (by linarith)
  have hLge : Real.log 2 ≤ Real.log ε⁻¹ := by
    apply Real.log_le_log (by norm_num)
    have h := inv_anti₀ hε hεhalf.le
    norm_num at h ⊢
    exact h
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
    norm_num
  have hlog_le : Real.log (32 / ε) ≤ 6 * Real.log ε⁻¹ := by
    have heq : Real.log (32 / ε) = 5 * Real.log 2 + Real.log ε⁻¹ := by
      rw [Real.log_div (by norm_num) (ne_of_gt hε), hlog32, Real.log_inv]
      ring
    rw [heq]
    linarith [hLge]
  have hEle : 8 * Real.log (32 / ε) / ε ≤ 48 * Real.log ε⁻¹ / ε := by
    apply div_le_div_of_nonneg_right _ hε.le
    linarith [hlog_le]
  have hEnonneg : (0 : ℝ) ≤ 8 * Real.log (32 / ε) / ε := by
    have hlognn : (0 : ℝ) ≤ Real.log (32 / ε) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε]
      nlinarith [hε, hεhalf]
    positivity
  have hceil := (Nat.ceil_lt_add_one hEnonneg).le
  unfold kPrime260
  rw [hεb]
  push_cast
  linarith [hceil, hEle]

theorem density_small260 {A B : Finset G} {d k : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hk : 0 < k) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hδ : ((2 : ℝ) ^ d)⁻¹ ≤ (A.card : ℝ) / (Fintype.card G : ℝ))
    (hsize2 : (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε))
      ≤ (B.card : ℝ) / (Fintype.card G : ℝ)) :
    ((2 : ℝ) ^ (1000 * d * k))⁻¹ * ε ^ (1000 * (d : ℝ) / ε)
      ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  have hbase := density_lower_inv_pow260 hδ hsize2
  refine le_trans ?_ hbase
  have hposL : (0 : ℝ)
      < ((2 : ℝ) ^ (1000 * d * k))⁻¹ * ε ^ (1000 * (d : ℝ) / ε) :=
    mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) (Real.rpow_pos_of_pos hε _)
  have hposR : (0 : ℝ) < ((2 : ℝ) ^ (d * kPrime260 k ε + 1))⁻¹ :=
    inv_pos.mpr (pow_pos (by norm_num) _)
  apply (Real.log_le_log_iff hposL hposR).mp
  rw [Real.log_mul (ne_of_gt (inv_pos.mpr (pow_pos (by norm_num : (0:ℝ) < 2) _)))
        (ne_of_gt (Real.rpow_pos_of_pos hε _)),
    Real.log_inv, Real.log_pow, Real.log_rpow hε,
    Real.log_inv, Real.log_pow]
  push_cast
  have hlogε : Real.log ε = -Real.log ε⁻¹ := by
    rw [Real.log_inv ε]
    ring
  rw [hlogε]
  have hK := kPrime_real_le_of_lt_half260 k hε hεhalf
  have hLge : Real.log 2 ≤ Real.log ε⁻¹ := by
    apply Real.log_le_log (by norm_num)
    have h := inv_anti₀ hε hεhalf.le
    norm_num at h ⊢
    exact h
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_le_dkR : (d : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
    have h : d ≤ d * k := Nat.le_mul_of_pos_right d hk
    have h2 : (d : ℝ) ≤ ((d * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    exact h2
  have h1_le_dkR : (1 : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
    have h : 1 ≤ d * k := Nat.mul_pos hd hk
    have h2 : (1 : ℝ) ≤ ((d * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    exact h2
  have hLnn : (0 : ℝ) ≤ Real.log ε⁻¹ := le_trans hlog2pos.le hLge
  have h1dK : (d : ℝ) * (kPrime260 k ε : ℝ)
      ≤ (d : ℝ) * (k : ℝ) + 48 * ((d : ℝ) / ε) * Real.log ε⁻¹ + 3 * (d : ℝ) := by
    calc (d : ℝ) * (kPrime260 k ε : ℝ)
        ≤ (d : ℝ) * ((k : ℝ) + 48 * Real.log ε⁻¹ / ε + 3) :=
          mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
      _ = (d : ℝ) * (k : ℝ) + 48 * ((d : ℝ) / ε) * Real.log ε⁻¹ + 3 * (d : ℝ) := by
          ring
  have hbound5 : (5 : ℝ) * ((d : ℝ) * (k : ℝ))
      ≤ 1000 * ((d : ℝ) * (k : ℝ)) * Real.log 2 := by
    have h5 : (5 : ℝ) ≤ 1000 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc (5 : ℝ) * ((d : ℝ) * (k : ℝ))
        ≤ (1000 * Real.log 2) * ((d : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right h5 (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg k))
      _ = 1000 * ((d : ℝ) * (k : ℝ)) * Real.log 2 := by ring
  have htermnn : (0 : ℝ) ≤ ((d : ℝ) / ε) * Real.log ε⁻¹ :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg d) hε.le) hLnn
  have hmain : ((d : ℝ) * (kPrime260 k ε : ℝ) + 1) * Real.log 2
      ≤ 1000 * ((d : ℝ) * (k : ℝ)) * Real.log 2
        + 1000 * (((d : ℝ) / ε) * Real.log ε⁻¹) := by
    have hle1 : ((d : ℝ) * (kPrime260 k ε : ℝ) + 1) * Real.log 2
        ≤ (d : ℝ) * (kPrime260 k ε : ℝ) + 1 := by
      have hlog2le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      calc ((d : ℝ) * (kPrime260 k ε : ℝ) + 1) * Real.log 2
          ≤ ((d : ℝ) * (kPrime260 k ε : ℝ) + 1) * 1 :=
            mul_le_mul_of_nonneg_left hlog2le1 (by positivity)
        _ = (d : ℝ) * (kPrime260 k ε : ℝ) + 1 := mul_one _
    have h48 : 48 * (((d : ℝ) / ε) * Real.log ε⁻¹)
        ≤ 1000 * (((d : ℝ) / ε) * Real.log ε⁻¹) :=
      mul_le_mul_of_nonneg_right (by norm_num) htermnn
    linarith [hle1, h1dK, hd_le_dkR, h1_le_dkR, hbound5, h48]
  have hneg := neg_le_neg hmain
  convert hneg using 1
  ring

theorem density_large260 {A B : Finset G} {d k : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hk : 0 < k) (hεhalf : (1 : ℝ) / 2 ≤ ε)
    (hδ : ((2 : ℝ) ^ d)⁻¹ ≤ (A.card : ℝ) / (Fintype.card G : ℝ))
    (hsize2 : (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε))
      ≤ (B.card : ℝ) / (Fintype.card G : ℝ)) :
    ((2 : ℝ) ^ (1000 * d * k))⁻¹
      ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  have hbase := density_lower_inv_pow260 hδ hsize2
  refine le_trans ?_ hbase
  have hKle := kPrime_le_of_half_le260 k hεhalf
  have hd_le : d ≤ d * k := Nat.le_mul_of_pos_right d hk
  have h1_le : 1 ≤ d * k := Nat.mul_pos hd hk
  have hnat : d * kPrime260 k ε + 1 ≤ 1000 * d * k := by
    calc d * kPrime260 k ε + 1 ≤ d * (k + 82) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left d hKle) 1
      _ = d * k + 82 * d + 1 := by ring
      _ ≤ 1000 * d * k := by rw [mul_assoc]; omega
  exact (inv_le_inv₀ (pow_pos (by norm_num : (0:ℝ) < 2) _)
    (pow_pos (by norm_num : (0:ℝ) < 2) _)).mpr
    (pow_le_pow_right₀ (by norm_num) hnat)

/-! ## §6. Corollary 4.5 in the paper's shape, and the robust-witness remark

The paper's conclusion (with `C = 1000` explicit in place of the two
`O(·)` constants, and `d ≥ 1` added as in Theorem 4.6; if `d = 0` the
`2^{-O(dk)}` shape is degenerate): -/

/-- **KM Corollary 4.5 (paper shape, explicit constant)**:
`|A'| ≥ 2^{-1000dk}·ε^{1000d/ε}·|G|` if `ε < 1/2`, and
`|A'| ≥ 2^{-1000dk}·|G|` if `ε ≥ 1/2`, together with
`⟨A'⋆A', 𝟙_S⟩ ≤ ε̄/16`. -/
theorem cor45_paper260 (A : Finset G) (hA : A.Nonempty) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε)
    (hk_norm : 1 + ε ≤ knorm259 (starDens259 A) k)
    {d : ℕ} (hd : 1 ≤ d)
    (hδ : ((2 : ℝ) ^ d)⁻¹ ≤ (A.card : ℝ) / (Fintype.card G : ℝ)) :
    ∃ B : Finset G, B ⊆ A
      ∧ innerExp259 (starDens259 B) (indSub260 A ε)
          ≤ epsBar260 ε / 16
      ∧ ((2 : ℝ) ^ (1000 * d * k))⁻¹
          * (if ε < 1 / 2 then ε ^ (1000 * (d : ℝ) / ε) else 1)
        ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨B, hBsub, hw, _hsize, hsize2⟩ :=
    cor45_core260 A hA k hk ε hε hk_norm
  refine ⟨B, hBsub, hw, ?_⟩
  by_cases hεhalf : ε < 1 / 2
  · rw [if_pos hεhalf]
    exact density_small260 hd hk hε hεhalf hδ hsize2
  · rw [if_neg hεhalf, mul_one]
    exact density_large260 hd hk (le_of_not_gt hεhalf) hδ hsize2

/-! ### The remark after Corollary 4.5: `A'⋆A'` robustly witnesses
`A⋆A ≫ 1 + ε/4`. Precisely (paper, lines after the proof): with
`f := 𝟙{A⋆A ≥ 1 + ε/2}` one has `⟨A'⋆A', f⟩ ≥ 1 - ε̄/16`, since
pointwise `f ≥ 1 - 𝟙_S` and `⟨A'⋆A', 1⟩ = 1`. -/

theorem one_sub_indSub_le_indSuper260 (A : Finset G) (ε : ℝ) (x : G) :
    1 - indSub260 A ε x ≤ indSuper260 A ε x := by
  classical
  by_cases hDx : 1 + ε / 2 ≤ starDens259 A x
  · have hsup : indSuper260 A ε x = 1 := by simp [indSuper260, hDx]
    rw [hsup]
    have h := indSub260_nonneg A ε x
    linarith
  · have hsup : indSuper260 A ε x = 0 := by simp [indSuper260, hDx]
    have hxS : x ∈ subLevel260 A ε := by
      unfold subLevel260
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_of_not_ge hDx⟩
    have hsub : indSub260 A ε x = 1 := by simp [indSub260, hxS]
    rw [hsup, hsub]
    norm_num

/-- Robust witness form: `⟨B⋆B, 𝟙{A⋆A ≥ 1+ε/2}⟩ ≥ 1 - ε̄/16` whenever
`⟨B⋆B, 𝟙_S⟩ ≤ ε̄/16` (and `B` nonempty, so `B⋆B` is a density). -/
theorem inner_super_ge260 {A B : Finset G} (hB : B.Nonempty) {ε : ℝ}
    (hbound : innerExp259 (starDens259 B) (indSub260 A ε)
      ≤ epsBar260 ε / 16) :
    1 - epsBar260 ε / 16
      ≤ innerExp259 (starDens259 B) (indSuper260 A ε) := by
  classical
  have hterm : ∀ x : G, starDens259 B x * (1 - indSub260 A ε x)
      ≤ starDens259 B x * indSuper260 A ε x :=
    fun x => mul_le_mul_of_nonneg_left (one_sub_indSub_le_indSuper260 A ε x)
      (starDens259_nonneg hB x)
  have hexp_eq : expectReal259 (fun x => starDens259 B x * (1 - indSub260 A ε x))
      = 1 - innerExp259 (starDens259 B) (indSub260 A ε) := by
    have h1 := expectReal_starDens259 hB
    unfold innerExp259 expectReal259 at h1 ⊢
    have hsum : (∑ x : G, starDens259 B x * (1 - indSub260 A ε x))
        = (∑ x : G, starDens259 B x) - (∑ x : G, starDens259 B x * indSub260 A ε x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, mul_sub, h1]
  have hle : expectReal259 (fun x => starDens259 B x * (1 - indSub260 A ε x))
      ≤ innerExp259 (starDens259 B) (indSuper260 A ε) := by
    unfold innerExp259 expectReal259
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => hterm x)
      (inv_nonneg.mpr (cardG_posR259 (G := G)).le)
  rw [hexp_eq] at hle
  linarith [hle, hbound]

/-- The second inequality in the paper's remark after Corollary 4.5
(the `λ = 2` case of
`(1 + ε/λ)(1 - ε̄/(4λ)) ≥ 1 + ε/(2λ)`, with our stronger
`1 - ε̄/16` in place of `1 - ε̄/8`): `⟨B⋆B, A⋆A⟩ ≥ 1 + ε/4`. -/
theorem innerExp_starA_ge260 {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {ε : ℝ} (hε : 0 < ε)
    (hbound : innerExp259 (starDens259 B) (indSub260 A ε)
      ≤ epsBar260 ε / 16) :
    1 + ε / 4 ≤ innerExp259 (starDens259 B) (starDens259 A) := by
  classical
  have hpoint : ∀ x : G, (1 + ε / 2) * indSuper260 A ε x ≤ starDens259 A x := by
    intro x
    by_cases hDx : 1 + ε / 2 ≤ starDens259 A x
    · have hsup : indSuper260 A ε x = 1 := by simp [indSuper260, hDx]
      rw [hsup, mul_one]
      exact hDx
    · have hsup : indSuper260 A ε x = 0 := by simp [indSuper260, hDx]
      rw [hsup, mul_zero]
      exact starDens259_nonneg hA x
  have hmono : (1 + ε / 2) * innerExp259 (starDens259 B) (indSuper260 A ε)
      ≤ innerExp259 (starDens259 B) (starDens259 A) := by
    have hterm : ∀ x : G, (1 + ε / 2) * (starDens259 B x * indSuper260 A ε x)
        ≤ starDens259 B x * starDens259 A x := by
      intro x
      have h := mul_le_mul_of_nonneg_left (hpoint x) (starDens259_nonneg hB x)
      calc (1 + ε / 2) * (starDens259 B x * indSuper260 A ε x)
          = starDens259 B x * ((1 + ε / 2) * indSuper260 A ε x) := by ring
        _ ≤ starDens259 B x * starDens259 A x := h
    show (1 + ε / 2) * ((Fintype.card G : ℝ)⁻¹
        * ∑ x : G, starDens259 B x * indSuper260 A ε x)
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, starDens259 B x * starDens259 A x
    calc (1 + ε / 2) * ((Fintype.card G : ℝ)⁻¹
          * ∑ x : G, starDens259 B x * indSuper260 A ε x)
        = (Fintype.card G : ℝ)⁻¹
          * ∑ x : G, (1 + ε / 2) * (starDens259 B x * indSuper260 A ε x) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, starDens259 B x * starDens259 A x :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => hterm x)
            (inv_nonneg.mpr (cardG_posR259 (G := G)).le)
  have hsuper := inner_super_ge260 hB hbound
  have halg : (1 : ℝ) + ε / 4
      ≤ (1 + ε / 2) * (1 - epsBar260 ε / 16) := by
    have hεbleε : epsBar260 ε ≤ ε := epsBar260_le ε
    have hεble1 : epsBar260 ε ≤ 1 := epsBar260_le_one ε
    have hprod : ε * epsBar260 ε ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left hεble1 hε.le
    nlinarith [hprod, hεbleε, hε, epsBar260_pos hε]
  have hge : (1 + ε / 2) * (1 - epsBar260 ε / 16)
      ≤ (1 + ε / 2) * innerExp259 (starDens259 B) (indSuper260 A ε) :=
    mul_le_mul_of_nonneg_left hsuper (by linarith)
  linarith [halg, hge, hmono]

/-- **KM Corollary 4.5 + robust-witness remark combined**: the same `B`
satisfies `⟨B⋆B, 𝟙_S⟩ ≤ ε̄/16`, `⟨B⋆B, 𝟙{A⋆A ≥ 1+ε/2}⟩ ≥ 1 - ε̄/16`,
`⟨B⋆B, A⋆A⟩ ≥ 1 + ε/4`, and the size bound `½δ^{k'} ≤ |B|/|G|`. -/
theorem cor45_robust260 (A : Finset G) (hA : A.Nonempty) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε)
    (hk_norm : 1 + ε ≤ knorm259 (starDens259 A) k) :
    ∃ B : Finset G, B ⊆ A
      ∧ innerExp259 (starDens259 B) (indSub260 A ε)
          ≤ epsBar260 ε / 16
      ∧ 1 - epsBar260 ε / 16
          ≤ innerExp259 (starDens259 B) (indSuper260 A ε)
      ∧ 1 + ε / 4 ≤ innerExp259 (starDens259 B) (starDens259 A)
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε))
        ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨B, hBsub, hw, _hsize, hsize2⟩ :=
    cor45_core260 A hA k hk ε hε hk_norm
  have hB : B.Nonempty := by
    rw [← Finset.card_pos]
    by_contra hc
    have hc0 : B.card = 0 := Nat.eq_zero_of_not_pos hc
    rw [hc0] at hsize2
    simp only [Nat.cast_zero, zero_div] at hsize2
    have hδpos : (0 : ℝ) < (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (kPrime260 k ε)) := by
      have hApos : (0 : ℝ) < (A.card : ℝ) / (Fintype.card G : ℝ) :=
        div_pos (cardA_posR259 hA) cardG_posR259
      positivity
    linarith [hsize2, hδpos]
  exact ⟨B, hBsub, hw, inner_super_ge260 hB hw,
    innerExp_starA_ge260 hA hB hε hw, hsize2⟩

end Erdos787Analytic.Sub278Km45

#print axioms Erdos787Analytic.Sub278Km45.knorm259_mono260
#print axioms Erdos787Analytic.Sub278Km45.ratio_pow_kPrime260_le
#print axioms Erdos787Analytic.Sub278Km45.cor45_gen260
#print axioms Erdos787Analytic.Sub278Km45.cor45_core260
#print axioms Erdos787Analytic.Sub278Km45.cor45_paper260
#print axioms Erdos787Analytic.Sub278Km45.inner_super_ge260
#print axioms Erdos787Analytic.Sub278Km45.cor45_robust260
#print axioms Erdos787Analytic.Sub278Km45.innerExp_starA_ge260
