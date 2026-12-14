import Erdos787Analytic.Sub307Prop810
import Erdos787Analytic.Sub302KmAssembly
import Erdos787Analytic.Sub309PrimeSupply

/-!
# Sub268 (bridge B2): reconcile Sub307 `prop810810` with Sub302 `hProp810`

Scratch only: `C:\Temp\opencode\sub268_b2.lean` (+ report
`C:\Temp\opencode\sub268_b2.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.

Findings formalised here:
* The explicit constants used inside Sub307's proof are
  `Cp810 ε = 2 + logb 2 (256/ε²)` and
  `Cs810 ε = 3 + logb 2 (24/ε²) + logb 2 (8/ε)` (Sub307 lines 671-672).
  They depend only on `ε` (not on `r, Ns, A`), but are unbounded as
  `ε → 0⁺`: no single pair works uniformly over all `ε ∈ (0,1/10]`
  for this family. At Sub302's fixed `ε = 1/512` they are
  `Cp810 (1/512) = 28` and `Cs810 (1/512) = 33 + logb 2 24`.
* Sub307's *statement* only gives per-instance `∃ Cprog Csize` (after
  `r, Ns, A, ε` are fixed). From the statement alone one cannot extract
  the uniform-at-fixed-`ε` constants above; the conditional theorem
  `hProp810'_of_explicit` below shows exactly the patched (explicit-
  constants) form of Sub307 that Sub302's amended field needs. The
  patch is proof-preserving: Sub307's proof already fixes these
  constants before any case split on `A`.
* At `r = 1` and `ε = 1/512` the Sub294 outcome is false for every
  `Cprog, Csize` (counterexample `A = {1,2} ⊆ [2]`, `μ = 1`):
  `not_prop810Outcome_r1`. Hence Sub302's `hProp810` field
  (`1 ≤ r`, fixed record constants, `ε = 1/512`, no inputs) is
  uninhabitable, and so is any `KmInputs265`: `kmInputs265_false`.
* Sub302's `step265` really is invoked at `r = 1` (initial config is
  rank 1, line 1661; `step265` only splits off `r = 0`). Worse, the
  `step265` conclusion itself (many-props with coefficient `1` at
  `r = 1`, or a `(1+1/1024)` density increment) is false at the same
  counterexample: `step265_false_at_r1`. So the assembly needs not
  only `2 ≤ r` in `hProp810` but a weakened rank-1 terminal clause.
* `PrimeSupply810` at assembly scale: Sub309 gives a threshold
  `X₀(r)` with `PrimeSupply810 (ε/(2r)) Ns` whenever every
  `δ * Nᵢ ≥ X₀`; wrapper at `ε = 1/512` is `primeSupply810_at512_large`.
  Smoothing/alignment are taken as signature-matched hypotheses
  (`SmoothAt810`, `AlignAt810`), exactly Sub307's consumption form.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub309PrimeSupply

namespace Erdos787Analytic.Sub313B2

/-! ## §1. The explicit constants of Sub307's proof -/

/-- Sub307 line 671: the `Cprog` actually used in the proof. -/
noncomputable def Cp810 (ε : ℝ) : ℝ :=
  2 + Real.logb 2 (256 / ε ^ 2)

/-- Sub307 line 672: the `Csize` actually used in the proof. -/
noncomputable def Cs810 (ε : ℝ) : ℝ :=
  3 + Real.logb 2 (24 / ε ^ 2) + Real.logb 2 (8 / ε)

theorem Cp810_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) :
    0 ≤ Cp810 ε := by
  unfold Cp810
  have hε2le : ε ^ 2 ≤ 1 := by
    have h := mul_le_mul h1 h1 h0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith [h]
  have hlog : 0 ≤ Real.logb 2 (256 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos h0 2)).mpr (by nlinarith [hε2le]))
  linarith

theorem Cs810_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) :
    0 ≤ Cs810 ε := by
  unfold Cs810
  have hε2le : ε ^ 2 ≤ 1 := by
    have h := mul_le_mul h1 h1 h0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith [h]
  have hlog24 : 0 ≤ Real.logb 2 (24 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos h0 2)).mpr (by nlinarith [hε2le]))
  have hlog8 : 0 ≤ Real.logb 2 (8 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div h0).mpr (by linarith))
  linarith

/-- At Sub302's `ε = 1/512`: `256 / ε² = 2²⁶`, so `Cp810 = 28`. -/
theorem Cp810_512 : Cp810 (1 / 512) = 28 := by
  unfold Cp810
  have h : (256 : ℝ) / ((1 / 512 : ℝ) ^ 2) = (2 : ℝ) ^ (26 : ℕ) := by norm_num
  rw [h, Real.logb_pow]
  norm_num [Real.logb_self_eq_one]

/-- At `ε = 1/512`: `Cs810 = 33 + logb 2 24`
(`24/ε² = 24·2¹⁸`, `8/ε = 2¹²`). -/
theorem Cs810_512 : Cs810 (1 / 512) = 33 + Real.logb 2 24 := by
  unfold Cs810
  have h1 : (24 : ℝ) / ((1 / 512 : ℝ) ^ 2) = 24 * (2 : ℝ) ^ (18 : ℕ) := by norm_num
  have h2 : (8 : ℝ) / (1 / 512 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
  rw [h1, h2, Real.logb_mul (by norm_num) (by positivity : (2 : ℝ) ^ (18 : ℕ) ≠ 0),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

theorem Cp810_512_nonneg : 0 ≤ Cp810 (1 / 512) :=
  Cp810_nonneg (by norm_num) (by norm_num)

theorem Cs810_512_nonneg : 0 ≤ Cs810 (1 / 512) :=
  Cs810_nonneg (by norm_num) (by norm_num)

/-- **No uniformity over `ε ∈ (0,1/10]` for this family**: `Cp810 ε`
exceeds any prescribed bound for small `ε` (take `ε = 2⁻ⁿ`).
This is the true dependence in Sub307's proof; uniformity holds only
at fixed `ε`, which is all Sub302 uses (`ε = 1/512`). -/
theorem Cp810_unbounded :
    ∀ K : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧ K < Cp810 ε := by
  intro K
  obtain ⟨m, hm⟩ := exists_nat_gt (max K 4)
  have hK : K < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  set n : ℕ := m + 4 with hndef
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨(((2 : ℝ) ^ n))⁻¹, by positivity, ?_, ?_⟩
  · calc (((2 : ℝ) ^ n))⁻¹ = 1 / (2 : ℝ) ^ n := by rw [inv_eq_one_div]
      _ ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h16
      _ ≤ 1 / 10 := by norm_num
  · have h256 : (256 : ℝ) / ((((2 : ℝ) ^ n))⁻¹) ^ 2 = (2 : ℝ) ^ (2 * n + 8) := by
      calc (256 : ℝ) / ((((2 : ℝ) ^ n))⁻¹) ^ 2
          = 256 * ((2 : ℝ) ^ n) ^ 2 := by rw [inv_pow, div_inv_eq_mul]
        _ = (2 : ℝ) ^ (8 : ℕ) * (2 : ℝ) ^ (n * 2) := by
            rw [← pow_mul]; norm_num
        _ = (2 : ℝ) ^ (2 * n + 8) := by
            rw [← pow_add]; congr 1; ring
    have hlog : Real.logb 2 (256 / ((((2 : ℝ) ^ n))⁻¹) ^ 2)
        = 2 * (n : ℝ) + 8 := by
      rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      push_cast
      ring
    unfold Cp810
    rw [hlog]
    have hncast : ((n : ℝ)) = (m : ℝ) + 4 := by rw [hndef]; push_cast; ring
    rw [hncast]
    linarith [hK]

/-! ## §2. Monotonicity of the outcome in the constants -/

/-- **Outcome monotonicity**: larger `Cprog, Csize` make
`Prop810Outcome810` easier (for `r ≥ 1`, `(r:ℝ)^{-(C·r)}` decreases in
`C`). This is what lets a record with larger constants consume an
explicit-constants outcome. -/
theorem outcome_mono {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    {ε Cp Cp' Cs Cs' : ℝ} (hr : 1 ≤ r) (hCp : Cp ≤ Cp') (hCs : Cs ≤ Cs')
    (h : Prop810Outcome810 Ns A ε Cp Cs) :
    Prop810Outcome810 Ns A ε Cp' Cs' := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfacp : (r : ℝ) ^ (-(Cp' * (r : ℝ))) ≤ (r : ℝ) ^ (-(Cp * (r : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hrR
    have hmul : Cp * (r : ℝ) ≤ Cp' * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hCp (Nat.cast_nonneg _)
    linarith
  have hfacs : (r : ℝ) ^ (-(Cs' * (r : ℝ))) ≤ (r : ℝ) ^ (-(Cs * (r : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hrR
    have hmul : Cs * (r : ℝ) ≤ Cs' * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hCs (Nat.cast_nonneg _)
    linarith
  unfold Prop810Outcome810 at h ⊢
  rcases h with hmany | hrest
  · left
    refine le_trans ?_ hmany
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfacp (density261_nonneg _ _))
      (by positivity)
  · right
    obtain ⟨r', Ns', A', φ, hA'sub, hφbox, hφfree, hr'le, hsize, hbranch⟩ := hrest
    refine ⟨r', Ns', A', φ, hA'sub, hφbox, hφfree, hr'le, ?_, hbranch⟩
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_right hfacs (Nat.cast_nonneg _)

/-! ## §3. Signature-matched inputs and the amended field -/

/-- Smoothing input in Sub307's exact consumption form
(`prop810810`, lines 651-654), named for reuse. -/
def SmoothAt810 {r : ℕ} (ε : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)) : Prop :=
  ∀ p : Fin r → ℕ,
    (∀ i, ε / (2 * (r : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
      ∧ (p i : ℝ) ≤ ε / (2 * (r : ℝ)) * (Ns i : ℝ)) →
    SmoothingInput810 (ε / (2 * (r : ℝ))) ε Ns A p

/-- Alignment input in Sub307's exact consumption form
(`prop810810`, line 655). -/
def AlignAt810 (r : ℕ) (ε : ℝ) : Prop :=
  ∀ p : Fin r → ℕ, AlignmentInput810 (ε / (2 * (r : ℝ))) p

/-- **Amended B2 field** (proposed replacement for Sub302's
`KmInputs265.hProp810`): `2 ≤ r` (not `1 ≤ r`), `ε = 1/512` fixed,
constants `Cprog, Csize` record-fixed, and the three Sub307 inputs as
explicit hypotheses (prime supply, smoothing, alignment). -/
def HProp810Field' (Cprog Csize : ℝ) : Prop :=
  ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
    2 ≤ r → A ⊆ box261 Ns →
    PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns →
    SmoothAt810 (1 / 512) Ns A → AlignAt810 r (1 / 512) →
    Prop810Outcome810 Ns A (1 / 512) Cprog Csize

/-- Sub307 specialised (per-instance form): exactly `prop810810` at
`ε = 1/512`. Note the quantifier order: `∃ Cprog Csize` comes *after*
`r, Ns, A` are fixed — this alone does **not** give `HProp810Field'`
for record-fixed constants. -/
theorem prop810_of_307_at512 {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr : 2 ≤ r) (hA : A ⊆ box261 Ns)
    (hprime : PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns)
    (hsmooth : SmoothAt810 (1 / 512) Ns A) (halign : AlignAt810 r (1 / 512)) :
    ∃ Cprog Csize : ℝ, 0 ≤ Cprog ∧ 0 ≤ Csize
      ∧ Prop810Outcome810 Ns A (1 / 512) Cprog Csize :=
  prop810810 hr hA (by norm_num) (by norm_num) hprime hsmooth halign

/-- **Bridge B2, conditional on the explicit-constants form of
Sub307**: if Prop 8.10 holds at `ε = 1/512` with Sub307's own
`Cp810 (1/512) = 28`, `Cs810 (1/512) = 33 + logb 2 24` (i.e. the
statement of `prop810810` is patched to expose the constants its
proof fixes at lines 671-672, before `∃` and before `r, Ns, A`),
then the amended field `HProp810Field'` holds at those constants.
See the report: this hypothesis is *not* the literal statement of
`prop810810`, and cannot be derived from it (per-instance `∃`). -/
theorem hProp810'_of_explicit
    (Hexp : ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns →
      SmoothAt810 (1 / 512) Ns A → AlignAt810 r (1 / 512) →
      Prop810Outcome810 Ns A (1 / 512) (Cp810 (1 / 512)) (Cs810 (1 / 512))) :
    HProp810Field' (Cp810 (1 / 512)) (Cs810 (1 / 512)) := by
  unfold HProp810Field'
  intro r Ns A hr hA hprime hsmooth halign
  exact Hexp hr hA hprime hsmooth halign

/-- Amended field at any record constants dominating the explicit
ones, by `outcome_mono`. -/
theorem hProp810'_of_explicit_mono
    (Hexp : ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns →
      SmoothAt810 (1 / 512) Ns A → AlignAt810 r (1 / 512) →
      Prop810Outcome810 Ns A (1 / 512) (Cp810 (1 / 512)) (Cs810 (1 / 512)))
    {Cprog Csize : ℝ} (hCp : Cp810 (1 / 512) ≤ Cprog)
    (hCs : Cs810 (1 / 512) ≤ Csize) :
    HProp810Field' Cprog Csize := by
  unfold HProp810Field'
  intro r Ns A hr hA hprime hsmooth halign
  exact outcome_mono (by omega) hCp hCs (Hexp hr hA hprime hsmooth halign)

/-- The per-instance form of Sub307 does imply the amended field for
constants chosen *per instance* — stated here only to mark the exact
quantifier gap against `HProp810Field'`/`KmInputs265.hProp810`. -/
theorem exists_field'_per_instance {r : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} (hr : 2 ≤ r) (hA : A ⊆ box261 Ns)
    (hprime : PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns)
    (hsmooth : SmoothAt810 (1 / 512) Ns A) (halign : AlignAt810 r (1 / 512)) :
    ∃ Cprog Csize : ℝ, 0 ≤ Cprog ∧ 0 ≤ Csize ∧
      Prop810Outcome810 Ns A (1 / 512) Cprog Csize :=
  prop810_of_307_at512 hr hA hprime hsmooth halign

/-! ## §4. Prime supply at assembly scale (Sub309) -/

/-- **Prime supply at `ε = 1/512` scales**, from Sub309's
`exists_primeSupply810_eps_threshold`: there is `X₀(r)` such that
`PrimeSupply810 ((1/512)/(2r)) Ns` whenever every
`((1/512)/(2r)) * Nᵢ ≥ X₀(r)`. (The threshold genuinely depends on
`r`; small scales are false, Sub309 `primeSupply810_false_small`.) -/
theorem primeSupply810_at512_large (r : ℕ) :
    ∃ X₀ : ℝ, ∀ Ns : Fin r → ℕ,
      (∀ i, X₀ ≤ ((1 / 512) / (2 * (r : ℝ))) * (Ns i : ℝ)) →
        PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns := by
  obtain ⟨X₀, hX⟩ :=
    Erdos787Analytic.Sub309PrimeSupply.exists_primeSupply810_eps_threshold r
  exact ⟨X₀, fun Ns hlarge => hX (1 / 512) Ns hlarge⟩

/-! ## §5. The rank-1 counterexample at `ε = 1/512` -/

/-- The counterexample box sides: `Ns ≡ 2` on `Fin 1`. -/
def Ns1_268 : Fin 1 → ℕ := fun _ => 2

/-- The counterexample set `A = {1, 2} ⊆ [2]` in `Fin 1 → ℤ`. -/
def A1_268 : Finset (Fin 1 → ℤ) := {(fun _ => (1 : ℤ)), (fun _ => (2 : ℤ))}

theorem A1_268_card : A1_268.card = 2 := by decide

theorem Ns1_268_box_card : (box261 Ns1_268).card = 2 := by
  rw [card_box261]
  simp [Ns1_268]

theorem A1_268_subset : A1_268 ⊆ box261 Ns1_268 := by
  intro x hx
  rw [mem_box261]
  simp only [A1_268, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · intro i; simp [Ns1_268]
  · intro i; simp [Ns1_268]

theorem A1_268_density : density261 A1_268 (box261 Ns1_268) = 1 := by
  unfold density261
  rw [A1_268_card, Ns1_268_box_card]
  norm_num

theorem A1_268_midCount : midCount261 A1_268 = 2 := by decide

/-- **Rank-1 outcome is false at `ε = 1/512` for all constants**:
at `r = 1` both `r`-power factors are `1`; the many branch needs
`4 ≤ 2`; the second branch forces `|A'| = 2`, `A' = A`, and then
either density `≥ 1 - 5/512` on a box of odd-prime side `≥ 3`
(density `≤ 2/3`, contradiction) or density `≥ 1 + 1/1024 > 1`. -/
theorem not_prop810Outcome_r1 (Cp Cs : ℝ) :
    ¬ Prop810Outcome810 Ns1_268 A1_268 (1 / 512) Cp Cs := by
  intro h
  unfold Prop810Outcome810 at h
  rcases h with hmany | hsecond
  · rw [A1_268_density, A1_268_card, A1_268_midCount] at hmany
    norm_num at hmany
  · obtain ⟨r', Ns', A', φ, hA'sub, hφbox, hφfree, hr'le, hsize, hbranch⟩ := hsecond
    have hA'card_le : A'.card ≤ 2 := by
      have h1 := Finset.card_le_card hA'sub
      rw [A1_268_card] at h1
      exact h1
    have hA'card2 : A'.card = 2 := by
      rw [A1_268_card] at hsize
      norm_num at hsize
      omega
    have hinj : Set.InjOn φ ↑A' :=
      fun x hx y hy hxy => hφfree.injOn261 x hx y hy hxy
    have himgcard : (A'.image φ).card = 2 := by
      rw [Finset.card_image_of_injOn hinj, hA'card2]
    have himg_sub : A'.image φ ⊆ box261 Ns' := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact hφbox a ha
    have hboxge : 2 ≤ (box261 Ns').card := by
      have h1 := Finset.card_le_card himg_sub
      rw [himgcard] at h1
      exact h1
    have hboxpos : (0 : ℝ) < ((box261 Ns').card : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hboxge
    rcases hbranch with ⟨hdensret, hNice⟩ | hdensinc
    · -- nice branch
      rw [A1_268_density, hA'card2] at hdensret
      have hdensret' : (1 - 5 * (1 / 512 : ℝ))
          ≤ (2 : ℝ) / ((box261 Ns').card : ℝ) := by simpa using hdensret
      interval_cases r'
      · -- r' = 0: box card = 1 < 2
        have h1 : (box261 Ns').card = 1 := by rw [card_box261]; simp
        omega
      · -- r' = 1: Ns' 0 is an odd prime, ≥ 3; density ≤ 2/3
        have hprime0 := (hNice.1 0)
        have hge3 : 3 ≤ Ns' 0 := by
          have h2 := hprime0.1.two_le
          omega
        have hboxcard : (box261 Ns').card = Ns' 0 := by
          rw [card_box261, Fin.prod_univ_one]
        have hle : (2 : ℝ) / ((box261 Ns').card : ℝ) ≤ 2 / 3 := by
          rw [hboxcard]
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          exact_mod_cast hge3
        norm_num at hdensret'
        linarith [hdensret', hle]
    · -- increment branch: density > 1 impossible
      rw [A1_268_density, hA'card2] at hdensinc
      have hle1 : (2 : ℝ) / ((box261 Ns').card : ℝ) ≤ 1 := by
        rw [div_le_one hboxpos]
        exact_mod_cast hboxge
      norm_num at hdensinc
      linarith [hdensinc, hle1]

/-- **Sub302's `hProp810` field shape is uninhabitable**: there are no
record constants making the `1 ≤ r`, `ε = 1/512`, unconditional
outcome true for all `r, Ns, A` (instantiate `r = 1`, `A1_268`). -/
theorem not_hProp810_field_shape :
    ¬ ∃ Cprog Csize : ℝ, 0 ≤ Cprog ∧ 0 ≤ Csize ∧
      ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
        1 ≤ r → A ⊆ box261 Ns →
        Prop810Outcome810 Ns A (1 / 512) Cprog Csize := by
  rintro ⟨Cp, Cs, -, -, hfield⟩
  exact not_prop810Outcome_r1 Cp Cs
    (hfield (r := 1) (Ns := Ns1_268) (A := A1_268) le_rfl A1_268_subset)

/-- **Any `KmInputs265` is false**: its `hProp810` field at `r = 1`
contradicts `not_prop810Outcome_r1`. So Sub302's assembly theorems
over `KmInputs265` are vacuous until the record is amended. -/
theorem kmInputs265_false {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) : False :=
  not_prop810Outcome_r1 Cprog Csize
    (h.hProp810 (Ns := Ns1_268) (A := A1_268) le_rfl A1_268_subset)

/-! ## §6. What Sub302 needs at `r = 1` (step265 usage), and its falsity at coefficient 1 -/

/-- The counterexample as a Sub302 configuration `Cfg265`. -/
def cfg1_268 : Cfg265 := ⟨1, Ns1_268, A1_268⟩

theorem cfg1_268_density : density265 cfg1_268 = 1 := A1_268_density

/-- Many-progressions bound with an explicit coefficient `κ`
(Sub302's `ManyProps265` at `r = 1` is the case `κ = 1`, since the
factor `(1:ℝ)^(-(Cprog·1)) = 1`). -/
def ManyPropsWeak (κ : ℝ) (c : Cfg265) : Prop :=
  κ * density265 c * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

/-- At rank 1, Sub302's `ManyProps265` is exactly `ManyPropsWeak 1`. -/
theorem manyProps265_cfg1_iff_weak1 {Cprog : ℝ} :
    ManyProps265 (Cprog := Cprog) cfg1_268 ↔ ManyPropsWeak 1 cfg1_268 := by
  unfold ManyProps265 ManyPropsWeak density265 cfg1_268
  simp

theorem not_manyPropsWeak_one_cfg1 : ¬ ManyPropsWeak 1 cfg1_268 := by
  unfold ManyPropsWeak
  rw [cfg1_268_density]
  show ¬ ((1 : ℝ) * 1 * ((A1_268.card : ℝ)) ^ 2 ≤ ((midCount261 A1_268 : ℕ) : ℝ))
  rw [A1_268_card, A1_268_midCount]
  norm_num

/-- The weakened bound with `κ = 1/2` does hold at the counterexample
(`(1/2)·1·2² = 2 ≤ 2`): the `r = 1` terminal clause needs a
coefficient `< 1`, not Sub302's `κ = 1`. -/
theorem manyPropsWeak_half_cfg1 : ManyPropsWeak (1 / 2) cfg1_268 := by
  unfold ManyPropsWeak
  rw [cfg1_268_density]
  show (1 / 2 : ℝ) * 1 * ((A1_268.card : ℝ)) ^ 2
    ≤ ((midCount261 A1_268 : ℕ) : ℝ)
  rw [A1_268_card, A1_268_midCount]
  norm_num

/-- **Sub302's `step265` conclusion is false at rank 1** (for every
hypothetical record `h` and `d0`): many-props needs `4 ≤ 2`, and a
step needs density `≥ (1+1/1024)·1 > 1`. Since `step265` splits only
`r = 0` and then calls `hProp810` at `1 ≤ r` (Sub302 lines 780-815),
and the initial configuration of the chain is rank 1 (line 1661),
this rank-1 failure is on the main path, not an edge case. -/
theorem step265_false_at_r1 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) :
    ¬ (ManyProps265 (Cprog := Cprog) cfg1_268
      ∨ ∃ c', StepProps265 h d0 cfg1_268 c') := by
  rintro (hmany | ⟨c', hstep⟩)
  · exact not_manyPropsWeak_one_cfg1 (manyProps265_cfg1_iff_weak1.mp hmany)
  · obtain ⟨hsub', hdens', -, -, -⟩ := hstep
    rw [cfg1_268_density] at hdens'
    have hle1 : density265 c' ≤ 1 := density261_le_one hsub'
    norm_num at hdens'
    linarith [hdens', hle1]

/-- **The exact rank-1 input an amended `step265` needs**: at rank 1,
either the weakened many bound (coefficient `κ < 1` to be chosen by
the main agent) or a genuine `StepProps265` successor. This is the
statement `step265`'s `r = 1` branch must produce; with `κ = 1` it is
false (`not_rank1Needed_coeff_one` below). -/
def Rank1Needed {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 κ : ℝ) : Prop :=
  ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ManyPropsWeak κ ⟨1, Ns, A⟩ ∨ ∃ c', StepProps265 h d0 ⟨1, Ns, A⟩ c'

/-- The amended `step265` rank-1 branch, conditional on
`Rank1Needed`: the conclusion it must yield (note: weakened many
branch, so the terminal/`final_arith265` argument must be reworked
to consume coefficient `κ` at rank 1). -/
theorem step265_at_rank1_of_needed {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) {d0 κ : ℝ}
    (hneed : Rank1Needed h d0 κ) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyPropsWeak κ ⟨1, Ns, A⟩ ∨ ∃ c', StepProps265 h d0 ⟨1, Ns, A⟩ c' :=
  hneed hsub hdens

/-- `Rank1Needed` at coefficient `κ = 1` is false (counterexample
`cfg1_268`, density `1 ≥ 2^{-d0}` for `0 ≤ d0`). -/
theorem not_rank1Needed_coeff_one {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) {d0 : ℝ} (hd0 : 0 ≤ d0) :
    ¬ Rank1Needed h d0 1 := by
  intro hneed
  have hdens : (2 : ℝ) ^ (-d0) ≤ density261 A1_268 (box261 Ns1_268) := by
    rw [A1_268_density]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  rcases hneed A1_268_subset hdens with hmany | hstep
  · exact not_manyPropsWeak_one_cfg1 hmany
  · exact step265_false_at_r1 h d0 (Or.inr hstep)

end Erdos787Analytic.Sub313B2

#print axioms Erdos787Analytic.Sub313B2.Cp810_512
#print axioms Erdos787Analytic.Sub313B2.Cs810_512
#print axioms Erdos787Analytic.Sub313B2.Cp810_unbounded
#print axioms Erdos787Analytic.Sub313B2.outcome_mono
#print axioms Erdos787Analytic.Sub313B2.prop810_of_307_at512
#print axioms Erdos787Analytic.Sub313B2.hProp810'_of_explicit
#print axioms Erdos787Analytic.Sub313B2.primeSupply810_at512_large
#print axioms Erdos787Analytic.Sub313B2.not_prop810Outcome_r1
#print axioms Erdos787Analytic.Sub313B2.kmInputs265_false
#print axioms Erdos787Analytic.Sub313B2.step265_false_at_r1
#print axioms Erdos787Analytic.Sub313B2.not_rank1Needed_coeff_one
