import Erdos787Analytic.Sub304Ex73Exact
import Erdos787Analytic.Sub342Capstone2

/-!
# Sub274 (hWidth270 at assembly scales): the field is false, the
# suggested multiplicative-shrunk repair still fails width, and a
# correct exact-cube replacement via a regular dilate

Scratch only: `C:\Temp\opencode\sub274_width.lean` (+ report
`C:\Temp\opencode\sub274_width.md`). No edits to `proofs/`.

Verbatim inputs read:
* `Sub342Capstone2.KmInputs272.hWidth270` (lines 377-381):
  `∀ {r'} {Ns'} [∀i, NeZero (Ns' i)] {m} {δ},
   (∀i, Prime (Ns' i) ∧ Ns' i ≠ 2) → Injective Ns' → 0 < δ → δ ≤ 1/2 →
   (∀i, ((4mᵢ+1:ℕ):ℝ) ≤ δ·Ns'ᵢ) → Width270 Ns' m`, where
  `Width270 Ns' m := ∀i j, ((100r'+1)/(100r'-1))·sliceLo266 Ns' m i <
  sliceHi266 Ns' m j` (lines 119-121).
* `Sub304Ex73Exact.exists_regular_bohr_eq_doubledCube_shrunk266`: the
  shrunk-cube exact Ex.7.3 under that width hypothesis.
* Assembly scale at the `hEx73_270` call site (Sub342 lines
  1769-1777): `IsNice810 ((1/512)/(2r)) Ns' A₀` (so
  `δ = delta269 r = 1/(1024r)`, `r'` reduced rank `≤ r`, `Ns'` distinct
  odd primes by `IsNice810`), then `hRepair` outputs `m, δ'` with
  `(4mᵢ+1) ≤ δ'·Ns'ᵢ`, and `hWidth270` is applied to that `m, δ'`.

Findings (all formalised below):
1. **The `hWidth270` field shape is false** (`not_hWidth270_shape274`):
   `i = j` in `Width270` forces `mᵢ < 50r` (for `1 ≤ mᵢ`,
   `mᵢ+1 ≤ Nᵢ/2`), because `sin((m+1)a)/sin(ma) ≤ (m+1)/m`
   (`sin_succ_mul_le274`, via `tan x > x`).  Counterexample
   `r'=1, N'=409, m'=50, δ=1/2`: `201 = 4·50+1 ≤ 409/2`, ratio
   `≤ 51/50 < 101/99`.
2. **The suggested repair (a) (multiplicative shrink
   `⌊(δNᵢ/12)(1-1/(25r))⌋`) does not fix width**: the same necessary
   condition applies to the adjusted cube; it fails width whenever
   some `δNᵢ ≥ 700r` (`not_width_adjustedM274`), and the shrunk cube
   itself fails width whenever some `δNᵢ ≥ 600r`
   (`not_width_shrunk_large274`).  At assembly scale
   `δ = 1/(1024r)` these are `Nᵢ ≥ 716800r²` resp. `614400r²`;
   arbitrarily large prime sides occur (prime supply
   `pᵢ ∈ [δNᵢ/2, δNᵢ]` has no upper bound in `r`).  The `i=j`
   obstruction is scale-free: no cube with some `mᵢ ≥ 50r` and
   `mᵢ+1 ≤ Nᵢ/2` satisfies `Width270`, whatever its size loss.
3. **Correct replacement** (`exists_regular_bohr_eq_shrunkAdjusted274`):
   drop width; take `H = minⱼ sliceHiⱼ(shrunkM δ N)`, apply the
   in-tree regular dilate at `H/2` (`exists_isRegularBohr_dilate`)
   to get regular `ρ' ∈ [H/4, H/2]`, `ρ' < H`, and define the cube
   `m'ᵢ = ⌊(Nᵢ/π)·arcsin(ρ'/2)⌋₊`.  Then `ρ'` lies in every slice
   interval of `m'` (so `doubledCube263 N m' = bohrSet (gamma265 N) ρ'`
   by Sub304 §2), `m' ≤ shrunkM265 δ N` componentwise, `m'ᵢ ≥ 1`
   whenever `δNᵢ ≥ 96` (no scale hypothesis is needed for the
   equality/regularity/size conclusions; at small scales `m'ᵢ = 0`
   can occur), and the explicit size bound
   `∏ᵢ (m'ᵢ+1)/(shrunkMᵢ+1) ≥ (1/9)^r` (log-loss `≤ r·log 9`).
   The assignment's `∏(m'ᵢ/mᵢ) ≥ exp(-1/12)` total bound is *not*
   claimed: it is incompatible with width (§1) and unreachable from
   the factor-2 dilate; it must be absorbed into `Csize` instead
   (report §4).
4. **Amended fields** §3: `hEx73Adjusted274` (proved): the
   `hEx73_270` conclusion with `Γ = gamma265 N`, an existential
   cube `m' ≤ shrunkM265 δ N`, no width hypothesis.  This replaces
   the pair (`hEx73_270`, `hWidth270`) in `KmInputs272`.
5. **Downstream consumption** §4: safety margin and
   `bohr_isSafe_of_doubledCube_eq264` at `m' ≤ shrunkM265 δ N`
   (monotone, proved); `cubeBox263` monotonicity transfers `hinj`
   and `hvmid` from the shrunk cube to `m'` (proved).  Niceness (3)
   at `m'` does *not* transfer by monotonicity and must be supplied
   by an amended `hRepair'`/Prop810v3 at `m'` (stated as hypothesis
   in the report patch; `havg_of_niceness34_264` and
   `prop89_bohr_of_niceness34_264` are general in `m`, and
   `stage1_of_isRegular263` needs only `IsRegularBohr Γ ρ'` at the
   same `ρ'` as the cube equality, which is exactly the deliverable).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub304Ex73Exact
open Erdos787Analytic.Sub342Capstone2

namespace Erdos787Analytic.Sub346Width

/-! ## §0. One-step sine ratio bound -/

/-- `sin((m+1)a) ≤ sin(ma)(1 + 1/m)` for `0 < a`, `1 ≤ m`,
`ma < π/2`.  Proof: `sin((m+1)a) = sin(ma)cos a + cos(ma)sin a
≤ sin(ma) + cos(ma)·a`, and `cos(ma)·a ≤ sin(ma)/m` is
`ma ≤ tan(ma)`. -/
theorem sin_succ_mul_le274 {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m)
    (hhalf : (m : ℝ) * a < Real.pi / 2) :
    Real.sin (((m : ℝ) + 1) * a) ≤
      Real.sin ((m : ℝ) * a) + Real.sin ((m : ℝ) * a) / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hma : (0 : ℝ) < (m : ℝ) * a := mul_pos hmR ha
  have hcos_pos : 0 < Real.cos ((m : ℝ) * a) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hma, Real.pi_pos], hhalf⟩
  have htan : (m : ℝ) * a < Real.tan ((m : ℝ) * a) := Real.lt_tan hma hhalf
  rw [Real.tan_eq_sin_div_cos] at htan
  have hmul : (m : ℝ) * a * Real.cos ((m : ℝ) * a) < Real.sin ((m : ℝ) * a) :=
    (lt_div_iff₀ hcos_pos).mp htan
  have hsin_nonneg : 0 ≤ Real.sin ((m : ℝ) * a) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hma
      (lt_trans hhalf (by linarith [Real.pi_pos])))
  have hle : Real.cos ((m : ℝ) * a) * a ≤ Real.sin ((m : ℝ) * a) / (m : ℝ) := by
    rw [le_div_iff₀ hmR]
    have e : Real.cos ((m : ℝ) * a) * a * (m : ℝ) =
        (m : ℝ) * a * Real.cos ((m : ℝ) * a) := by ring
    linarith [hmul, e]
  calc Real.sin (((m : ℝ) + 1) * a)
      = Real.sin ((m : ℝ) * a + a) := by congr 1; ring
    _ = Real.sin ((m : ℝ) * a) * Real.cos a +
          Real.cos ((m : ℝ) * a) * Real.sin a := Real.sin_add _ _
    _ ≤ Real.sin ((m : ℝ) * a) * 1 + Real.cos ((m : ℝ) * a) * a :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.cos_le_one a) hsin_nonneg)
          (mul_le_mul_of_nonneg_left (Real.sin_le ha.le) hcos_pos.le)
    _ ≤ Real.sin ((m : ℝ) * a) + Real.sin ((m : ℝ) * a) / (m : ℝ) := by
        linarith [hle]

/-! ## §1. Width is impossible at large cube radii; the field is false -/

/-- **Necessary condition for width**: if `Width270 N m` and
`1 ≤ mᵢ`, `mᵢ+1 ≤ Nᵢ/2`, then `(mᵢ:ℝ) < 50r`.  (Take `i = j` in
width and apply §0.) -/
theorem width270_lt274 {r : ℕ} {N : Fin r → ℕ} (hr : 0 < r)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2) {m : Fin r → ℕ}
    (hw : Width270 N m) (i : Fin r) (hmi : 0 < m i)
    (hhalf : (m i : ℝ) + 1 ≤ (N i : ℝ) / 2) :
    (m i : ℝ) < 50 * (r : ℝ) := by
  have hNR : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast (hprime i).1.pos
  have hmR : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hmi
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set a : ℝ := Real.pi / (N i : ℝ) with ha_def
  have ha_pos : 0 < a := div_pos Real.pi_pos hNR
  have e_lo : Real.pi * (m i : ℝ) / (N i : ℝ) = (m i : ℝ) * a := by
    rw [ha_def]; ring
  have e_hi : Real.pi * ((m i : ℝ) + 1) / (N i : ℝ) = ((m i : ℝ) + 1) * a := by
    rw [ha_def]; ring
  have hm_lt : (m i : ℝ) < (N i : ℝ) / 2 := by linarith [hhalf]
  have hma_lt : (m i : ℝ) * a < Real.pi / 2 := by
    rw [← e_lo, div_lt_iff₀ hNR]
    have h := mul_lt_mul_of_pos_left hm_lt Real.pi_pos
    have e : Real.pi * ((N i : ℝ) / 2) = (Real.pi / 2) * (N i : ℝ) := by ring
    linarith [h, e]
  have hsin_pos : 0 < Real.sin ((m i : ℝ) * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hmR ha_pos)
      (lt_trans hma_lt (by linarith [Real.pi_pos]))
  have hlem := sin_succ_mul_le274 ha_pos hmi hma_lt
  have hh := hw i i
  simp only [sliceLo266, sliceHi266] at hh
  rw [e_lo, e_hi] at hh
  -- `C * sin(ma) < sin((m+1)a) ≤ sin(ma) + sin(ma)/m`, cancel `sin(ma)`.
  have hCs : ((100 * (r : ℝ) + 1) / (100 * (r : ℝ) - 1)) *
        Real.sin ((m i : ℝ) * a) < Real.sin (((m i : ℝ) + 1) * a) := by
    have e : ((100 * (r : ℝ) + 1) / (100 * (r : ℝ) - 1)) *
        (2 * Real.sin ((m i : ℝ) * a)) =
        2 * (((100 * (r : ℝ) + 1) / (100 * (r : ℝ) - 1)) *
          Real.sin ((m i : ℝ) * a)) := by ring
    linarith [hh, e]
  have hClt : (100 * (r : ℝ) + 1) / (100 * (r : ℝ) - 1) <
      1 + 1 / (m i : ℝ) := by
    have hlt : ((100 * (r : ℝ) + 1) / (100 * (r : ℝ) - 1)) *
          Real.sin ((m i : ℝ) * a) <
        (1 + 1 / (m i : ℝ)) * Real.sin ((m i : ℝ) * a) := by
      apply lt_of_lt_of_le hCs
      have e : (1 + 1 / (m i : ℝ)) * Real.sin ((m i : ℝ) * a) =
          Real.sin ((m i : ℝ) * a) + Real.sin ((m i : ℝ) * a) / (m i : ℝ) := by
        ring
      rw [e]
      exact hlem
    by_contra hc
    push_neg at hc
    have hle := mul_le_mul_of_nonneg_right hc hsin_pos.le
    linarith [hlt, hle]
  have hden : (0 : ℝ) < 100 * (r : ℝ) - 1 := by nlinarith [hr1]
  have h1 : (100 * (r : ℝ) + 1) <
      (1 + 1 / (m i : ℝ)) * (100 * (r : ℝ) - 1) :=
    (div_lt_iff₀ hden).mp hClt
  have e4 : (1 + 1 / (m i : ℝ)) * (100 * (r : ℝ) - 1) =
      (100 * (r : ℝ) - 1) + (100 * (r : ℝ) - 1) / (m i : ℝ) := by ring
  have h2 : (2 : ℝ) < (100 * (r : ℝ) - 1) / (m i : ℝ) := by linarith [h1, e4]
  have h3 : (2 : ℝ) * (m i : ℝ) < 100 * (r : ℝ) - 1 := (lt_div_iff₀ hmR).mp h2
  linarith [h3]

/-- **The `hWidth270` field shape (Sub342 lines 377-381) is false.**
Counterexample: `r' = 1`, `Ns' ≡ 409` (prime), `m ≡ 50`, `δ = 1/2`. -/
theorem not_hWidth270_shape274 :
    ¬ ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {m : Fin r' → ℕ} {δ : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      0 < δ → δ ≤ 1 / 2 → (∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ * (Ns' i : ℝ)) →
      Width270 Ns' m := by
  intro hfield
  haveI : ∀ i : Fin 1, NeZero ((fun _ => 409) i) := fun _ => ⟨by norm_num⟩
  have hwidth := hfield (r' := 1) (Ns' := fun _ => 409) (m := fun _ => 50)
    (δ := 1 / 2)
    (fun _ => ⟨show Nat.Prime 409 by norm_num, show (409 : ℕ) ≠ 2 by norm_num⟩)
    (fun a b _ => by fin_cases a <;> fin_cases b <;> rfl)
    (by norm_num) (by norm_num)
    (fun i => by show ((4 * 50 + 1 : ℕ) : ℝ) ≤ (1 / 2) * (409 : ℝ); norm_num)
  have h00 := hwidth (0 : Fin 1) (0 : Fin 1)
  simp only [sliceLo266, sliceHi266] at h00
  push_cast at h00
  have hcoef : ((100 * (1 : ℝ) + 1) / (100 * (1 : ℝ) - 1)) = (101 : ℝ) / 99 := by
    norm_num
  rw [hcoef] at h00
  have e1 : Real.pi * (50 : ℝ) / 409 = (50 : ℝ) * (Real.pi / 409) := by ring
  have e2 : Real.pi * ((50 : ℝ) + 1) / 409 = ((50 : ℝ) + 1) * (Real.pi / 409) := by
    ring
  rw [e1, e2] at h00
  have ha_pos : (0 : ℝ) < Real.pi / 409 := div_pos Real.pi_pos (by norm_num)
  have hhalf : (50 : ℝ) * (Real.pi / 409) < Real.pi / 2 := by
    have h1 : (50 : ℝ) / 409 < 1 / 2 := by norm_num
    have h2 := mul_lt_mul_of_pos_left h1 Real.pi_pos
    have ea : (50 : ℝ) * (Real.pi / 409) = Real.pi * (50 / 409) := by ring
    have eb : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    linarith [h2, ea, eb]
  have hsin_pos : 0 < Real.sin ((50 : ℝ) * (Real.pi / 409)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by norm_num) ha_pos)
      (lt_trans hhalf (by linarith [Real.pi_pos]))
  have hlem := sin_succ_mul_le274 (a := Real.pi / 409) (m := 50) ha_pos
    (by norm_num) hhalf
  push_cast at hlem
  -- `(101/99)·sin(50a) < sin(51a) ≤ sin(50a)·(51/50)`, cancel `sin(50a)`.
  have hlt : (101 : ℝ) / 99 * Real.sin ((50 : ℝ) * (Real.pi / 409)) <
      (51 : ℝ) / 50 * Real.sin ((50 : ℝ) * (Real.pi / 409)) := by
    refine lt_of_lt_of_le (b := Real.sin (((50 : ℝ) + 1) * (Real.pi / 409))) ?_ ?_
    · linarith [h00]
    · have e3 : (51 : ℝ) / 50 * Real.sin ((50 : ℝ) * (Real.pi / 409)) =
          Real.sin ((50 : ℝ) * (Real.pi / 409)) +
            Real.sin ((50 : ℝ) * (Real.pi / 409)) / 50 := by ring
      rw [e3]
      exact hlem
  have hlt2 : (101 : ℝ) / 99 < 51 / 50 := by
    by_contra hc
    push_neg at hc
    have hle := mul_le_mul_of_nonneg_right hc hsin_pos.le
    linarith [hlt, hle]
  norm_num at hlt2

/-- The assignment's adjusted cube:
`m'ᵢ = ⌊(δNᵢ/12)·(1 - 1/(25r))⌋₊`. -/
noncomputable def adjustedM274 {r : ℕ} (δ : ℝ) (N : Fin r → ℕ) : Fin r → ℕ :=
  fun i => ⌊(δ * (N i : ℝ) / 12) * (1 - 1 / (25 * (r : ℝ)))⌋₊

theorem adjustedM274_le_shrunk274 {r : ℕ} (hr : 0 < r) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {N : Fin r → ℕ} :
    ∀ i, adjustedM274 δ N i ≤ shrunkM265 δ N i := by
  intro i
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hf1 : (1 : ℝ) - 1 / (25 * (r : ℝ)) ≤ 1 := by
    have h : (0 : ℝ) ≤ 1 / (25 * (r : ℝ)) :=
      div_nonneg (by norm_num) (by positivity)
    linarith
  have hnn : (0 : ℝ) ≤ δ * (N i : ℝ) / 12 :=
    div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _)) (by norm_num)
  have hle : (δ * (N i : ℝ) / 12) * (1 - 1 / (25 * (r : ℝ))) ≤
      δ * (N i : ℝ) / 12 :=
    calc (δ * (N i : ℝ) / 12) * (1 - 1 / (25 * (r : ℝ)))
        ≤ (δ * (N i : ℝ) / 12) * 1 := mul_le_mul_of_nonneg_left hf1 hnn
      _ = δ * (N i : ℝ) / 12 := mul_one _
  simp only [adjustedM274, shrunkM265]
  exact Nat.floor_mono hle

theorem adjustedM274_ge274 {r : ℕ} (hr : 0 < r) {δ : ℝ} {N : Fin r → ℕ}
    (i : Fin r) (h : 700 * (r : ℝ) ≤ δ * (N i : ℝ)) :
    50 * r ≤ adjustedM274 δ N i := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hf0 : (0 : ℝ) ≤ 1 - 1 / (25 * (r : ℝ)) := by
    have h1 : (1 : ℝ) / (25 * (r : ℝ)) ≤ 1 / 25 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [hr1])
    linarith
  have hle700 : (700 * (r : ℝ) / 12) * (1 - 1 / (25 * (r : ℝ))) ≤
      (δ * (N i : ℝ) / 12) * (1 - 1 / (25 * (r : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith [h]) hf0
  have h50 : (50 : ℝ) * (r : ℝ) ≤
      (700 * (r : ℝ) / 12) * (1 - 1 / (25 * (r : ℝ))) := by
    have hrne : (r : ℝ) ≠ 0 := hrR.ne'
    have h25 : (25 : ℝ) * (r : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hrne
    have e : (1 : ℝ) - 1 / (25 * (r : ℝ)) =
        (25 * (r : ℝ) - 1) / (25 * (r : ℝ)) := by
      rw [sub_div, div_self h25]
    rw [e]
    have e2 : (700 * (r : ℝ) / 12) * ((25 * (r : ℝ) - 1) / (25 * (r : ℝ))) =
        7 * (25 * (r : ℝ) - 1) / 3 := by
      field_simp
      ring
    rw [e2]
    linarith [hr1]
  simp only [adjustedM274]
  apply Nat.le_floor
  push_cast
  exact le_trans h50 hle700

theorem adjustedM274_half274 {r : ℕ} (hr : 0 < r)
    {N : Fin r → ℕ} (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ)) :
    ∀ i, (adjustedM274 δ N i : ℝ) + 1 ≤ (N i : ℝ) / 2 := by
  intro i
  have hle := adjustedM274_le_shrunk274 (N := N) hr hδ0.le i
  have hcast : (adjustedM274 δ N i : ℝ) ≤ (shrunkM265 δ N i : ℝ) := by
    exact_mod_cast hle
  have hhalf := shrunk_add_one_le_half266 hprime hδ0 hδle hlarge i
  linarith [hcast, hhalf]

/-- **The adjusted cube still fails width** whenever some
`δNᵢ ≥ 700r` (necessary condition of §1). -/
theorem not_width_adjustedM274 {r : ℕ} (hr : 0 < r)
    {N : Fin r → ℕ} (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ))
    (hbig : ∃ i, 700 * (r : ℝ) ≤ δ * (N i : ℝ)) :
    ¬ Width270 N (adjustedM274 δ N) := by
  intro hw
  obtain ⟨i, hi⟩ := hbig
  have hge := adjustedM274_ge274 hr i hi
  have hpos : 0 < adjustedM274 δ N i := by omega
  have hlt := width270_lt274 hr hprime hw i hpos
    (adjustedM274_half274 hr hprime hδ0 hδle hlarge i)
  have hcast : ((50 * r : ℕ) : ℝ) ≤ (adjustedM274 δ N i : ℝ) := by
    exact_mod_cast hge
  push_cast at hcast
  linarith [hlt, hcast]

/-- The shrunk cube itself fails width whenever some `δNᵢ ≥ 600r`. -/
theorem not_width_shrunk_large274 {r : ℕ} (hr : 0 < r)
    {N : Fin r → ℕ} (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ))
    (hbig : ∃ i, 600 * (r : ℝ) ≤ δ * (N i : ℝ)) :
    ¬ Width270 N (shrunkM265 δ N) := by
  intro hw
  obtain ⟨i, hi⟩ := hbig
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hge : 50 * r ≤ shrunkM265 δ N i := by
    simp only [shrunkM265]
    apply Nat.le_floor
    push_cast
    linarith [hi]
  have hpos : 0 < shrunkM265 δ N i := by omega
  have hlt := width270_lt274 hr hprime hw i hpos
    (shrunk_add_one_le_half266 hprime hδ0 hδle hlarge i)
  have hcast : ((50 * r : ℕ) : ℝ) ≤ (shrunkM265 δ N i : ℝ) := by
    exact_mod_cast hge
  push_cast at hcast
  linarith [hlt, hcast]

/-! ## §2. Main deliverable: exact cube + regular radius, no width -/

/-- **Adjusted exact Ex.7.3 at `gamma265`, via a regular dilate.**
For prime `Nᵢ ≠ 2`, `0 < δ ≤ 1/2` (no scale hypothesis), there are
`m' ≤ shrunkM265 δ N` componentwise, `m'ᵢ ≥ 1` whenever
`δNᵢ ≥ 96`, and `ρ' ∈ (0,1]`
with `doubledCube263 N m' = bohrSet (gamma265 N) ρ'`,
`IsRegularBohr (gamma265 N) ρ'`, `ρ'` in every slice interval of
`m'`, `(gamma265 N).card = r`, and the explicit size bound
`∏ᵢ (m'ᵢ+1)/(shrunkMᵢ+1) ≥ (1/9)^r`. -/
theorem exists_regular_bohr_eq_shrunkAdjusted274 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hr : 0 < r)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) :
    ∃ (m' : Fin r → ℕ) (ρ' : ℝ),
      (∀ i, m' i ≤ shrunkM265 δ N i) ∧
      (∀ i, 96 ≤ δ * (N i : ℝ) → 1 ≤ m' i) ∧
      doubledCube263 N m' = bohrSet (gamma265 N) ρ' ∧
      IsRegularBohr (gamma265 N) ρ' ∧ inSliceInterval266 N m' ρ' ∧
      (gamma265 N).card = r ∧ 0 < ρ' ∧ ρ' ≤ 1 ∧
      ((1 : ℝ) / 9) ^ r ≤
        ∏ i, ((m' i : ℝ) + 1) / ((shrunkM265 δ N i : ℝ) + 1) := by
  have hNR : ∀ i, (0 : ℝ) < (N i : ℝ) :=
    fun i => by exact_mod_cast (hprime i).1.pos
  have hN3 : ∀ i, (3 : ℝ) ≤ (N i : ℝ) := by
    intro i
    have h2 := (hprime i).1.two_le
    have hne := (hprime i).2
    have h3 : 3 ≤ N i := by omega
    exact_mod_cast h3
  have hπne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hshrunk_le : ∀ i, ((shrunkM265 δ N i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 := by
    intro i
    have h := (shrunk_floor_bounds266 (δ := δ) (n := N i) hδ0.le).1
    simp only [shrunkM265]
    exact h
  -- `shrunkMᵢ + 1 ≤ Nᵢ/2` at every scale (direct proof; Sub304's
  -- `shrunk_add_one_le_half266` assumes `δNᵢ ≥ 12`).
  have hmhalf_shrunk : ∀ i, ((shrunkM265 δ N i : ℕ) : ℝ) + 1 ≤ (N i : ℝ) / 2 := by
    intro i
    have hδNle : δ * (N i : ℝ) ≤ (N i : ℝ) / 2 := by
      have h := mul_le_mul_of_nonneg_right hδle (hNR i).le
      linarith [h]
    nlinarith [hshrunk_le i, hδNle, hN3 i]
  -- Minimiser of the shrunk slice upper endpoints.
  obtain ⟨j0, -, hj0min⟩ := Finset.exists_min_image Finset.univ
    (sliceHi266 N (shrunkM265 δ N)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set H : ℝ := sliceHi266 N (shrunkM265 δ N) j0 with hHdef
  have hHle : ∀ j, H ≤ sliceHi266 N (shrunkM265 δ N) j :=
    fun j => hj0min j (Finset.mem_univ j)
  set y : ℝ := (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ) with hydef
  have hy_nonneg : (0 : ℝ) ≤ y :=
    div_nonneg (by positivity) (hNR j0).le
  have hHang : H = 2 * Real.sin (Real.pi * y) := by
    have e : Real.pi * (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ) =
        Real.pi * y := by
      rw [hydef]; ring
    rw [hHdef]
    unfold sliceHi266
    rw [e]
  have hangle_y_le : Real.pi * y ≤ Real.pi / 2 := by
    have h := pi_mul_div_le_pi_div_two266 (hNR j0) (hmhalf_shrunk j0)
    have e : Real.pi * y =
        Real.pi * (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ) := by
      rw [hydef]; ring
    linarith [h, e]
  have hHpos : 0 < H := by
    rw [hHang]
    exact mul_pos (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (by
          rw [hydef]
          exact div_pos (by positivity) (hNR j0)))
        (lt_of_le_of_lt hangle_y_le (by linarith [Real.pi_pos])))
  -- `δ/12 < y ≤ δ/6` for the minimising coordinate.
  have hshrunk_lt : δ * (N j0 : ℝ) / 12 <
      ((shrunkM265 δ N j0 : ℕ) : ℝ) + 1 := by
    have h := (shrunk_floor_bounds266 (δ := δ) (n := N j0) hδ0.le).2
    simp only [shrunkM265]
    exact h
  have hy_gt : δ / 12 < y := by
    rw [hydef, lt_div_iff₀ (hNR j0)]
    have e : δ / 12 * (N j0 : ℝ) = δ * (N j0 : ℝ) / 12 := by ring
    linarith [hshrunk_lt, e]
  -- No `y ≤ δ/6` bound is needed: the `(m'+1)`-angle bound below
  -- uses only `ρ' ≤ 1` (hence `arcsin(ρ'/2) ≤ π/6`).
  have hHgt : δ / 3 < H := by
    have hjord := Real.mul_le_sin (x := Real.pi * y)
      (mul_nonneg Real.pi_pos.le hy_nonneg) hangle_y_le
    have e : (2 : ℝ) / Real.pi * (Real.pi * y) = 2 * y := by
      field_simp
    rw [hHang]
    linarith [hjord, e, hy_gt]
  -- `ρ' ≤ 1` below follows from `H ≤ 2` alone (no `H ≤ πδ/3` needed).
  have hHle2 : H ≤ 2 := by
    rw [hHang]
    have h := Real.sin_le_one (Real.pi * y)
    linarith
  -- Regular dilate at `H/2`: `ρ' ∈ [H/4, H/2]`, in particular `ρ' < H`.
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg⟩ :=
    exists_isRegularBohr_dilate (Γ := gamma265 N) (ρ := H / 2)
      (by linarith [hHpos]) (by linarith [hHle2])
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by linarith [hHpos]) hρ'lo
  have hρ'ltH : ρ' < H := by linarith [hρ'hi, hHpos]
  have hρ'gtδ : δ / 12 < ρ' := by linarith [hρ'lo, hHgt]
  have hρ'le1 : ρ' ≤ 1 := by linarith [hρ'hi, hHle2]
  -- The adjusted cube from `ρ'`.
  set m' : Fin r → ℕ :=
    fun i => ⌊((N i : ℝ) / Real.pi) * Real.arcsin (ρ' / 2)⌋₊ with hm'def
  have harcsin_nonneg : 0 ≤ Real.arcsin (ρ' / 2) :=
    Real.arcsin_nonneg.mpr (by linarith [hρ'pos])
  have ht_nonneg : ∀ i, (0 : ℝ) ≤ ((N i : ℝ) / Real.pi) * Real.arcsin (ρ' / 2) :=
    fun i => mul_nonneg (div_nonneg (hNR i).le Real.pi_pos.le) harcsin_nonneg
  have hm'le_t : ∀ i, (m' i : ℝ) ≤ ((N i : ℝ) / Real.pi) * Real.arcsin (ρ' / 2) := by
    intro i
    rw [hm'def]
    exact Nat.floor_le (ht_nonneg i)
  have hm'gt_t : ∀ i, ((N i : ℝ) / Real.pi) * Real.arcsin (ρ' / 2) <
      (m' i : ℝ) + 1 := by
    intro i
    rw [hm'def]
    exact Nat.lt_floor_add_one _
  have harcsin_le : Real.arcsin (ρ' / 2) ≤ Real.pi * y := by
    calc Real.arcsin (ρ' / 2) ≤ Real.arcsin (H / 2) :=
          Real.arcsin_le_arcsin (by linarith [hρ'hi, hHpos])
      _ = Real.arcsin (Real.sin (Real.pi * y)) := by
          rw [hHang]; congr 1; ring
      _ = Real.pi * y :=
          Real.arcsin_sin (by linarith [mul_nonneg Real.pi_pos.le hy_nonneg,
            Real.pi_pos]) hangle_y_le
  -- `(m'ᵢ + 1) ≤ Nᵢ/2`, hence the `(m'+1)`-angle is in `[0, π/2]`.
  have hm'add1_le_Nhalf : ∀ i, (m' i : ℝ) + 1 ≤ (N i : ℝ) / 2 := by
    intro i
    have harcsin_le_pi6 : Real.arcsin (ρ' / 2) ≤ Real.pi / 6 := by
      calc Real.arcsin (ρ' / 2) ≤ Real.arcsin (1 / 2) :=
            Real.arcsin_le_arcsin (by linarith [hρ'le1])
        _ = Real.pi / 6 := by
            rw [← Real.sin_pi_div_six]
            exact Real.arcsin_sin (by linarith [Real.pi_pos])
              (by linarith [Real.pi_pos])
    have ht_le : ((N i : ℝ) / Real.pi) * Real.arcsin (ρ' / 2) ≤
        (N i : ℝ) / 6 := by
      have h1 := mul_le_mul_of_nonneg_left harcsin_le_pi6
        (div_nonneg (hNR i).le Real.pi_pos.le)
      have e : ((N i : ℝ) / Real.pi) * (Real.pi / 6) = (N i : ℝ) / 6 := by
        field_simp
      linarith [h1, e]
    linarith [hm'le_t i, ht_le, hN3 i]
  have hm'add1_angle_le : ∀ i, Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ) ≤
      Real.pi / 2 := by
    intro i
    rw [div_le_iff₀ (hNR i)]
    have h := mul_le_mul_of_nonneg_left (hm'add1_le_Nhalf i) Real.pi_pos.le
    have e : Real.pi * ((N i : ℝ) / 2) = (Real.pi / 2) * (N i : ℝ) := by ring
    linarith [h, e]
  have hangle0_le_arcsin : ∀ i, Real.pi * (m' i : ℝ) / (N i : ℝ) ≤
      Real.arcsin (ρ' / 2) := by
    intro i
    have hNi : (N i : ℝ) ≠ 0 := (hNR i).ne'
    have h1 := mul_le_mul_of_nonneg_left (hm'le_t i)
      (div_nonneg Real.pi_pos.le (hNR i).le)
    have e1 : (Real.pi / (N i : ℝ)) *
        (((N i : ℝ) / Real.pi) * Real.arcsin (ρ' / 2)) =
        Real.arcsin (ρ' / 2) := by
      field_simp
    have e2 : Real.pi * (m' i : ℝ) / (N i : ℝ) =
        (Real.pi / (N i : ℝ)) * (m' i : ℝ) := by ring
    linarith [h1, e1, e2]
  have hangle0_nonneg : ∀ i, (0 : ℝ) ≤ Real.pi * (m' i : ℝ) / (N i : ℝ) :=
    fun i => div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) (hNR i).le
  have hsin_arcsin : Real.sin (Real.arcsin (ρ' / 2)) = ρ' / 2 :=
    Real.sin_arcsin (by linarith [hρ'pos]) (by linarith [hρ'le1])
  have hsliceLo_le : ∀ i, sliceLo266 N m' i ≤ ρ' := by
    intro i
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := Real.pi * (m' i : ℝ) / (N i : ℝ)) (y := Real.arcsin (ρ' / 2))
      (by linarith [hangle0_nonneg i, Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) (hangle0_le_arcsin i)
    rw [hsin_arcsin] at hsin
    unfold sliceLo266
    linarith [hsin]
  have hsliceHi_gt : ∀ i, ρ' < sliceHi266 N m' i := by
    intro i
    have hNi : (N i : ℝ) ≠ 0 := (hNR i).ne'
    have h1 := mul_lt_mul_of_pos_left (hm'gt_t i)
      (div_pos Real.pi_pos (hNR i))
    have e1 : (Real.pi / (N i : ℝ)) *
        (((N i : ℝ) / Real.pi) * Real.arcsin (ρ' / 2)) =
        Real.arcsin (ρ' / 2) := by
      field_simp
    have e2 : Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ) =
        (Real.pi / (N i : ℝ)) * ((m' i : ℝ) + 1) := by ring
    have hgt : Real.arcsin (ρ' / 2) <
        Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ) := by linarith [h1, e1, e2]
    have hsinlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (x := Real.arcsin (ρ' / 2))
      (y := Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ))
      (Real.neg_pi_div_two_le_arcsin _) (hm'add1_angle_le i) hgt
    rw [hsin_arcsin] at hsinlt
    unfold sliceHi266
    linarith [hsinlt]
  have hinSlice : inSliceInterval266 N m' ρ' :=
    fun i => ⟨hsliceLo_le i, hsliceHi_gt i⟩
  -- `m' ≤ shrunkM` componentwise, since `ρ' < H ≤ sliceHiᵢ(shrunk)`.
  have hm'le_shrunk : ∀ i, m' i ≤ shrunkM265 δ N i := by
    intro i
    by_contra hcon
    push_neg at hcon
    have hn : shrunkM265 δ N i + 1 ≤ m' i := by omega
    have hcast : ((shrunkM265 δ N i : ℕ) : ℝ) + 1 ≤ (m' i : ℝ) := by
      have h2 : ((shrunkM265 δ N i + 1 : ℕ) : ℝ) ≤ (m' i : ℝ) := by
        exact_mod_cast hn
      push_cast at h2
      exact h2
    have hangle_s_le_m : Real.pi * (((shrunkM265 δ N i : ℕ) : ℝ) + 1) / (N i : ℝ) ≤
        Real.pi * (m' i : ℝ) / (N i : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hcast
        (div_nonneg Real.pi_pos.le (hNR i).le)
      have e1 : Real.pi * (((shrunkM265 δ N i : ℕ) : ℝ) + 1) / (N i : ℝ) =
          (Real.pi / (N i : ℝ)) * (((shrunkM265 δ N i : ℕ) : ℝ) + 1) := by ring
      have e2 : Real.pi * (m' i : ℝ) / (N i : ℝ) =
          (Real.pi / (N i : ℝ)) * (m' i : ℝ) := by ring
      linarith [h, e1, e2]
    have hangle_s_nonneg :
        (0 : ℝ) ≤ Real.pi * (((shrunkM265 δ N i : ℕ) : ℝ) + 1) / (N i : ℝ) :=
      div_nonneg (mul_nonneg Real.pi_pos.le (by positivity)) (hNR i).le
    have hangle_m_le_half : Real.pi * (m' i : ℝ) / (N i : ℝ) ≤ Real.pi / 2 :=
      le_trans (hangle0_le_arcsin i) (Real.arcsin_le_pi_div_two _)
    have hsinle := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := Real.pi * (((shrunkM265 δ N i : ℕ) : ℝ) + 1) / (N i : ℝ))
      (y := Real.pi * (m' i : ℝ) / (N i : ℝ))
      (by linarith [hangle_s_nonneg, Real.pi_pos]) hangle_m_le_half hangle_s_le_m
    have h1 : sliceHi266 N (shrunkM265 δ N) i ≤ sliceLo266 N m' i := by
      unfold sliceHi266 sliceLo266
      linarith [hsinle]
    linarith [h1, hsliceLo_le i, hρ'ltH, hHle i]
  have hmhalf' : ∀ i, (m' i : ℝ) + 1 ≤ (N i : ℝ) / 2 := by
    intro i
    have hcast : (m' i : ℝ) ≤ ((shrunkM265 δ N i : ℕ) : ℝ) := by
      exact_mod_cast hm'le_shrunk i
    linarith [hcast, hmhalf_shrunk i]
  have hEq : bohrSet (gamma265 N) ρ' = doubledCube263 N m' :=
    bohrSet_gamma265_eq_doubledCube_of_mem266 hprime hmhalf' hinSlice
  -- `m'ᵢ ≥ 1` at scale `δNᵢ ≥ 96`: `ρ' ≥ H/4 > sliceLoᵢ(shrunk)/4
  -- ≥ shrunkᵢ/Nᵢ ≥ 8/Nᵢ > 2π/Nᵢ ≥ 2sin(π/Nᵢ)` (shrunkᵢ ≥ 8), where
  -- the cross inequality `sliceLoᵢ(shrunk) < H` is reproved directly
  -- from floor bounds (Sub304's version assumes `δN ≥ 12`).
  have hm'ge1 : ∀ i, 96 ≤ δ * (N i : ℝ) → 1 ≤ m' i := by
    intro i hi96
    have hNi : (N i : ℝ) ≠ 0 := (hNR i).ne'
    have hshrunk8 : (8 : ℝ) ≤ ((shrunkM265 δ N i : ℕ) : ℝ) := by
      have h8 : 8 ≤ shrunkM265 δ N i := by
        simp only [shrunkM265]
        apply Nat.le_floor
        push_cast
        linarith [hi96]
      exact_mod_cast h8
    have hHgtLo : sliceLo266 N (shrunkM265 δ N) i < H := by
      rw [hHdef]
      have hcross_lt : ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) <
          (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ) := by
        have h1 : ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) ≤ δ / 12 := by
          rw [div_le_iff₀ (hNR i)]
          have e : δ / 12 * (N i : ℝ) = δ * (N i : ℝ) / 12 := by ring
          linarith [hshrunk_le i, e]
        have h2 : δ / 12 <
            (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ) := by
          rw [lt_div_iff₀ (hNR j0)]
          have e : δ / 12 * (N j0 : ℝ) = δ * (N j0 : ℝ) / 12 := by ring
          linarith [hshrunk_lt, e]
        linarith [h1, h2]
      have hangle_lt : Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) <
          Real.pi * (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ) := by
        have h := mul_lt_mul_of_pos_left hcross_lt Real.pi_pos
        have e1 : Real.pi * (((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ)) =
            Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) := by ring
        have e2 : Real.pi * ((((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ)) =
            Real.pi * (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ) := by ring
        linarith [h, e1, e2]
      have hangle_j0_le : Real.pi * (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) /
          (N j0 : ℝ) ≤ Real.pi / 2 :=
        pi_mul_div_le_pi_div_two266 (hNR j0) (hmhalf_shrunk j0)
      have hangle_i_nn : (0 : ℝ) ≤
          Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) :=
        div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) (hNR i).le
      have hsinlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (x := Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ))
        (y := Real.pi * (((shrunkM265 δ N j0 : ℕ) : ℝ) + 1) / (N j0 : ℝ))
        (by linarith [hangle_i_nn, Real.pi_pos]) hangle_j0_le hangle_lt
      unfold sliceLo266 sliceHi266
      linarith [hsinlt]
    have hLo_ge : 4 * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) ≤
        sliceLo266 N (shrunkM265 δ N) i := by
      have hangle_le : Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) ≤
          Real.pi / 2 :=
        pi_mul_div_le_pi_div_two266 (hNR i) (by linarith [hmhalf_shrunk i])
      have hangle_nn : (0 : ℝ) ≤
          Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) :=
        div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) (hNR i).le
      have hjord := Real.mul_le_sin hangle_nn hangle_le
      have e : (2 : ℝ) / Real.pi *
          (Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ)) =
          2 * (((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ)) := by
        field_simp
      unfold sliceLo266
      have h2 := mul_le_mul_of_nonneg_left hjord (by norm_num : (0 : ℝ) ≤ 2)
      have e2 : (2 : ℝ) * ((2 : ℝ) / Real.pi *
          (Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ))) =
          4 * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) := by
        rw [e]; ring
      exact le_trans (le_of_eq e2.symm) h2
    have hsin1 : 2 * Real.sin (Real.pi / (N i : ℝ)) ≤ 2 * Real.pi / (N i : ℝ) := by
      have h := Real.sin_le (x := Real.pi / (N i : ℝ))
        (div_nonneg Real.pi_pos.le (hNR i).le)
      have e : (2 : ℝ) * (Real.pi / (N i : ℝ)) = 2 * Real.pi / (N i : ℝ) := by ring
      linarith [h, e]
    have h2pi8 : 2 * Real.pi / (N i : ℝ) ≤ 8 / (N i : ℝ) := by
      rw [div_le_div_iff₀ (hNR i) (hNR i)]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (hNR i).le
    have h8shrunk : (8 : ℝ) / (N i : ℝ) ≤
        ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) := by
      rw [div_le_div_iff₀ (hNR i) (hNR i)]
      exact mul_le_mul_of_nonneg_right hshrunk8 (hNR i).le
    have e4 : (4 : ℝ) * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) =
        4 * (((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ)) := by ring
    have hρ'ge_s1 : 2 * Real.sin (Real.pi / (N i : ℝ)) ≤ ρ' := by
      linarith [hsin1, h2pi8, h8shrunk, hLo_ge, e4, hHgtLo, hρ'lo]
    by_contra hcon
    push_neg at hcon
    have hm'0 : m' i = 0 := by omega
    have hhi := hsliceHi_gt i
    have hhi_eq : sliceHi266 N m' i = 2 * Real.sin (Real.pi / (N i : ℝ)) := by
      unfold sliceHi266
      rw [hm'0]
      push_cast
      have e : Real.pi * ((0 : ℝ) + 1) / (N i : ℝ) = Real.pi / (N i : ℝ) := by
        ring
      rw [e]
    rw [hhi_eq] at hhi
    linarith [hhi, hρ'ge_s1]
  -- Lower floor bound: `⌊ρ'Nᵢ/(2π)⌋₊ ≤ m'ᵢ`, hence `δNᵢ/96 < m'ᵢ + 1`.
  have hm'lb : ∀ i, δ * (N i : ℝ) / 96 < (m' i : ℝ) + 1 := by
    intro i
    have ht2_nn : (0 : ℝ) ≤ ρ' * (N i : ℝ) / (2 * Real.pi) :=
      div_nonneg (mul_nonneg hρ'pos.le (hNR i).le)
        (mul_nonneg (by norm_num) Real.pi_pos.le)
    have hk_le : ∀ k : ℕ, (k : ℝ) ≤ ρ' * (N i : ℝ) / (2 * Real.pi) →
        k ≤ m' i := by
      intro k hk
      by_contra hcon
      push_neg at hcon
      have hmk : (m' i : ℝ) + 1 ≤ (k : ℝ) := by
        have hn : m' i + 1 ≤ k := by omega
        have h2 : ((m' i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
        push_cast at h2
        exact h2
      have hanglek_le_rho2 : Real.pi * (k : ℝ) / (N i : ℝ) ≤ ρ' / 2 := by
        rw [div_le_iff₀ (hNR i)]
        have h1 := mul_le_mul_of_nonneg_left hk Real.pi_pos.le
        have e1 : Real.pi * (ρ' * (N i : ℝ) / (2 * Real.pi)) =
            ρ' * (N i : ℝ) / 2 := by
          field_simp
        have e2 : ρ' / 2 * (N i : ℝ) = ρ' * (N i : ℝ) / 2 := by ring
        linarith [h1, e1, e2]
      have hanglek_half : Real.pi * (k : ℝ) / (N i : ℝ) ≤ Real.pi / 2 := by
        linarith [hanglek_le_rho2, hρ'le1, Real.pi_gt_three]
      have hangle_m1_le_k : Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ) ≤
          Real.pi * (k : ℝ) / (N i : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hmk
          (div_nonneg Real.pi_pos.le (hNR i).le)
        have e1 : Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ) =
            (Real.pi / (N i : ℝ)) * ((m' i : ℝ) + 1) := by ring
        have e2 : Real.pi * (k : ℝ) / (N i : ℝ) =
            (Real.pi / (N i : ℝ)) * (k : ℝ) := by ring
        linarith [h, e1, e2]
      have hangle_m1_nn : (0 : ℝ) ≤
          Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ) :=
        div_nonneg (mul_nonneg Real.pi_pos.le (by positivity)) (hNR i).le
      have hsinle := Real.sin_le_sin_of_le_of_le_pi_div_two
        (x := Real.pi * ((m' i : ℝ) + 1) / (N i : ℝ))
        (y := Real.pi * (k : ℝ) / (N i : ℝ))
        (by linarith [hangle_m1_nn, Real.pi_pos]) hanglek_half hangle_m1_le_k
      have hsink_le : Real.sin (Real.pi * (k : ℝ) / (N i : ℝ)) ≤ ρ' / 2 :=
        le_trans (Real.sin_le (div_nonneg
          (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) (hNR i).le))
          hanglek_le_rho2
      have h1 : sliceHi266 N m' i ≤ ρ' := by
        unfold sliceHi266
        linarith [hsinle, hsink_le]
      linarith [h1, hsliceHi_gt i]
    have hk_floor : ⌊ρ' * (N i : ℝ) / (2 * Real.pi)⌋₊ ≤ m' i :=
      hk_le _ (Nat.floor_le ht2_nn)
    have hk1 : δ * (N i : ℝ) / 96 <
        (⌊ρ' * (N i : ℝ) / (2 * Real.pi)⌋₊ : ℝ) + 1 := by
      have hfloor := Nat.lt_floor_add_one (ρ' * (N i : ℝ) / (2 * Real.pi))
      have hgt1 : δ * (N i : ℝ) / (24 * Real.pi) <
          ρ' * (N i : ℝ) / (2 * Real.pi) := by
        have h := mul_lt_mul_of_pos_right hρ'gtδ (hNR i)
        have hh : (δ / 12) * (N i : ℝ) / (2 * Real.pi) <
            ρ' * (N i : ℝ) / (2 * Real.pi) := by
          rw [div_lt_div_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)
            (show (0 : ℝ) < 2 * Real.pi by positivity)]
          exact mul_lt_mul_of_pos_right h (by positivity)
        have e : δ * (N i : ℝ) / (24 * Real.pi) =
            (δ / 12) * (N i : ℝ) / (2 * Real.pi) := by
          field_simp
          ring
        linarith [hh, e]
      have hle96 : δ * (N i : ℝ) / 96 ≤ δ * (N i : ℝ) / (24 * Real.pi) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 96)
          (by positivity : (0 : ℝ) < 24 * Real.pi)]
        have hδN : (0 : ℝ) ≤ δ * (N i : ℝ) :=
          mul_nonneg hδ0.le (hNR i).le
        have h := mul_le_mul_of_nonneg_left
          (show (24 : ℝ) * Real.pi ≤ 96 by linarith [Real.pi_lt_four]) hδN
        linarith [h]
      linarith [hfloor, hgt1, hle96]
    have hcast : ((⌊ρ' * (N i : ℝ) / (2 * Real.pi)⌋₊ : ℕ) : ℝ) ≤ (m' i : ℝ) := by
      exact_mod_cast hk_floor
    linarith [hk1, hcast]
  have hratio : ∀ i, (1 : ℝ) / 9 ≤
      ((m' i : ℝ) + 1) / (((shrunkM265 δ N i : ℕ) : ℝ) + 1) := by
    intro i
    rw [le_div_iff₀ (by positivity : (0 : ℝ) <
      ((shrunkM265 δ N i : ℕ) : ℝ) + 1)]
    by_cases h96 : 96 ≤ δ * (N i : ℝ)
    · have hshrunk1 : (((shrunkM265 δ N i : ℕ) : ℝ) + 1) ≤
          δ * (N i : ℝ) / 12 + δ * (N i : ℝ) / 96 := by
        have h1le : (1 : ℝ) ≤ δ * (N i : ℝ) / 96 := by linarith [h96]
        linarith [hshrunk_le i, h1le]
      have hmul := mul_le_mul_of_nonneg_left hshrunk1
        (by norm_num : (0 : ℝ) ≤ 1 / 9)
      have e : (1 : ℝ) / 9 * (δ * (N i : ℝ) / 12 + δ * (N i : ℝ) / 96) =
          δ * (N i : ℝ) / 96 := by ring
      linarith [hmul, e, hm'lb i]
    · push_neg at h96
      have hshrunk9 : (((shrunkM265 δ N i : ℕ) : ℝ) + 1) ≤ 9 := by
        linarith [hshrunk_le i, h96]
      have hmul := mul_le_mul_of_nonneg_left hshrunk9
        (by norm_num : (0 : ℝ) ≤ 1 / 9)
      have hcast : (0 : ℝ) ≤ (m' i : ℝ) := Nat.cast_nonneg _
      linarith [hmul, hcast]
  have hprod : ((1 : ℝ) / 9) ^ r ≤
      ∏ i, ((m' i : ℝ) + 1) / (((shrunkM265 δ N i : ℕ) : ℝ) + 1) := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ => (1 : ℝ) / 9)
      (g := fun i => ((m' i : ℝ) + 1) / (((shrunkM265 δ N i : ℕ) : ℝ) + 1))
      (fun i _ => by norm_num) (fun i _ => hratio i)
    simpa [Finset.prod_const] using h
  exact ⟨m', ρ', hm'le_shrunk, hm'ge1, hEq.symm, hreg, hinSlice,
    gamma265_card265 hprime, hρ'pos, hρ'le1, hprod⟩

/-! ## §3. Amended Ex73 field (replaces `hEx73_270` + `hWidth270`) -/

/-- Amended Ex73 interface: existential adjusted cube below the
shrunk cube, no width hypothesis. -/
def Ex73Adjusted274 : Prop :=
  ∀ {r : ℕ} {N : Fin r → ℕ} [∀ i, NeZero (N i)], 0 < r →
    (∀ i, Nat.Prime (N i) ∧ N i ≠ 2) →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
    ∃ (Γ : Finset (AddChar (∀ i, ZMod (N i)) ℂ)) (ρ : ℝ),
      (∃ m' : Fin r → ℕ, (∀ i, m' i ≤ shrunkM265 δ N i) ∧
        doubledCube263 N m' = bohrSet Γ ρ) ∧
      IsRegularBohr Γ ρ ∧ 1 ≤ Γ.card ∧ (Γ.card : ℝ) ≤ (r : ℝ) ∧
      0 < ρ ∧ ρ ≤ 1

theorem ex73Adjusted274_proved : Ex73Adjusted274 := by
  intro r N _ hr hprime δ hδ0 hδle
  obtain ⟨m', ρ', hm'le, -, hEq, hreg, -, hcard, hρpos, hρle1, -⟩ :=
    exists_regular_bohr_eq_shrunkAdjusted274 hr hprime hδ0 hδle
  exact ⟨gamma265 N, ρ', ⟨m', hm'le, hEq⟩, hreg,
    by omega, by exact_mod_cast (le_of_eq hcard), hρpos, hρle1⟩

/-! ## §4. Downstream transfers to the adjusted cube -/

/-- Safety margin at any `m' ≤ shrunkM265 δ N` (monotone). -/
theorem adjusted_safe_margin274 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ}
    {m' : Fin r → ℕ} (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hlarge : ∀ i, 3 ≤ δ * (N i : ℝ)) :
    ∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ) := by
  intro i
  have h := shrunkM_safe_margin265 hδ0 hlarge i
  have hle : 4 * m' i + 1 ≤ 4 * shrunkM265 δ N i + 1 := by
    have := hm'le i
    omega
  have hcast : ((4 * m' i + 1 : ℕ) : ℝ) ≤
      ((4 * shrunkM265 δ N i + 1 : ℕ) : ℝ) := by exact_mod_cast hle
  linarith [hcast, h]

theorem cubeBox_mono274 {r : ℕ} {m' m0 : Fin r → ℕ}
    (h : ∀ i, m' i ≤ m0 i) {b : Fin r → ℤ} (hb : b ∈ cubeBox263 m') :
    b ∈ cubeBox263 m0 := by
  rw [mem_cubeBox263] at hb ⊢
  intro i
  have hi := hb i
  have hcast : ((m' i : ℕ) : ℤ) ≤ ((m0 i : ℕ) : ℤ) := by exact_mod_cast h i
  constructor <;> linarith [hi.1, hi.2, hcast]

/-- `hinj` (doubled-point injectivity) and `hvmid` transfer from the
shrunk cube to any smaller cube; safety transfers via Sub295.
(Niceness (3) at `m'` is *not* transferred here: it must come from
the amended `hRepair'` at `m'`; see report.) -/
theorem adjusted_downstream274 {r : ℕ} {N : Fin r → ℕ} [∀ i, NeZero (N i)]
    {m' : Fin r → ℕ} {δ : ℝ}
    (hN : ∀ i, 0 < N i) (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    {A₀ : Finset (Fin r → ℤ)} (hA₀U : A₀ ⊆ upperBox262 δ N)
    {Γ : Finset (AddChar (∀ i, ZMod (N i)) ℂ)} {ρ : ℝ}
    (hEq : doubledCube263 N m' = bohrSet Γ ρ)
    (hinj_shrunk : Set.InjOn (doubledPt264 N) ↑(cubeBox263 (shrunkM265 δ N)))
    {v : Fin r → ℤ} {M : Finset (Fin r → ℤ)}
    (hvmid_shrunk : ∀ b ∈ cubeBox263 (shrunkM265 δ N),
      ∀ b' ∈ cubeBox263 (shrunkM265 δ N), v + b - b' ∈ M) :
    IsSafe262 A₀ (modMap262 N) (bohrSet Γ ρ) ∧
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
    (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
    (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ)) := by
  have hmono : ∀ {b : Fin r → ℤ}, b ∈ cubeBox263 m' →
      b ∈ cubeBox263 (shrunkM265 δ N) :=
    fun hb => cubeBox_mono274 hm'le hb
  refine ⟨?_, ?_, ?_, adjusted_safe_margin274 hm'le hδ0.le hlarge3⟩
  · exact bohr_isSafe_of_doubledCube_eq264 hN hδ0 hδle
      (adjusted_safe_margin274 hm'le hδ0.le hlarge3) hA₀U hEq
  · intro x hx y hy hxy
    exact hinj_shrunk (hmono hx) (hmono hy) hxy
  · intro b hb b' hb'
    exact hvmid_shrunk b (hmono hb) b' (hmono hb')

end Erdos787Analytic.Sub346Width

#print axioms Erdos787Analytic.Sub346Width.not_hWidth270_shape274
#print axioms Erdos787Analytic.Sub346Width.not_width_adjustedM274
#print axioms Erdos787Analytic.Sub346Width.exists_regular_bohr_eq_shrunkAdjusted274
#print axioms Erdos787Analytic.Sub346Width.ex73Adjusted274_proved
#print axioms Erdos787Analytic.Sub346Width.adjusted_downstream274
