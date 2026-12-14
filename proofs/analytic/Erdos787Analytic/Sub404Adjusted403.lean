import Erdos787Analytic.Sub347Red810
import Erdos787Analytic.Sub383Repair278

/-! Scratch for Ember. Adjust the cube BEFORE selecting the translate.
Adapted from Sub347 prop810810_explicit272 and the geometric parts of Sub383.
Only the nice-output predicate changes; the constants Cp272 and Cs272 do not.
The large-side hypothesis is explicit, not inferred from generic niceness. -/
open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub346Width
open Erdos787Analytic.Sub347Red810

namespace Erdos787Analytic.Sub404Adjusted403


/-! A one-conjunct strengthening of Sub346: export the already established lower radius. -/
section Width
open Erdos787Analytic
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub304Ex73Exact
open Erdos787Analytic.Sub342Capstone2

theorem exists_adjusted_with_floor {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hr : 0 < r)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) :
    ∃ (m' : Fin r → ℕ) (ρ' : ℝ),
      (∀ i, m' i ≤ shrunkM265 δ N i) ∧
      (∀ i, 96 ≤ δ * (N i : ℝ) → 1 ≤ m' i) ∧
      doubledCube263 N m' = bohrSet (gamma265 N) ρ' ∧
      IsRegularBohr (gamma265 N) ρ' ∧ inSliceInterval266 N m' ρ' ∧
      (gamma265 N).card = r ∧ 0 < ρ' ∧ ρ' ≤ 1 ∧ δ / 12 < ρ' ∧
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
    gamma265_card265 hprime, hρ'pos, hρ'le1, hρ'gtδ, hprod⟩
#print axioms exists_adjusted_with_floor
end Width

variable {r : ℕ}

def IsNiceAt {r : ℕ} (δ : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)) (m : Fin r → ℕ) :
    Prop :=
  (∀ i, Nat.Prime (Ns i) ∧ Ns i ≠ 2) ∧ Function.Injective Ns
    ∧ A ⊆ box261 Ns
    ∧ (∀ x ∈ A, ∀ i, 2 * δ * (Ns i : ℝ) ≤ (x i : ℝ))
    ∧ (density261 A (box261 Ns)) / 2
        ≤ ((cubeBox263 m).card : ℝ)⁻¹
          * ((cubeBox263 m).card : ℝ)⁻¹
          * ∑ b ∈ cubeBox263 m,
            ∑ b' ∈ cubeBox263 m,
              (if (fun i => ⌊(1 / 2 + δ / 2) * (Ns i : ℝ)⌋) + b - b' ∈ A
                then (1 : ℝ) else 0)
    ∧ ∀ z ∈ A, (rPlus262 A (z + z) : ℝ)
        ≤ (density261 A (box261 Ns) / 4) * (A.card : ℝ)

def AdjustedNice (δ : ℝ) (p : Fin r → ℕ) (A : Finset (Fin r → ℤ)) : Prop :=
  ∃ m : Fin r → ℕ, IsNiceAt δ p A m ∧ (∀ i, m i ≤ shrunkM265 δ p i) ∧
    (∀ i, 3 ≤ δ * (p i : ℝ)) ∧
    ∀ [_inst : ∀ i, NeZero (p i)], ∃ ρ : ℝ,
      doubledCube263 p m = bohrSet (gamma265 p) ρ ∧
      IsRegularBohr (gamma265 p) ρ ∧ (gamma265 p).card = r ∧ 0 < ρ ∧ ρ ≤ 1 ∧ δ / 12 < ρ

def Outcome {r' : ℕ} (Ns' : Fin r' → ℕ) (A' : Finset (Fin r' → ℤ))
    (ε δ : ℝ) (Cp Cs : ℝ) : Prop :=
  (r' : ℝ) ^ (-(Cp * (r' : ℝ))) * density261 A' (box261 Ns') * (A'.card : ℝ) ^ 2
      ≤ (midCount261 A' : ℝ)
    ∨ ∃ (r'' : ℕ) (Ns'' : Fin r'' → ℕ) (A'' : Finset (Fin r' → ℤ))
        (φ : (Fin r' → ℤ) → (Fin r'' → ℤ)),
        A'' ⊆ A' ∧ (∀ a ∈ A'', φ a ∈ box261 Ns'') ∧ Freiman2Hom261 A'' φ
          ∧ r'' ≤ r'
          ∧ (r' : ℝ) ^ (-(Cs * (r' : ℝ))) * (A'.card : ℝ) ≤ (A''.card : ℝ)
          ∧ (((1 - 5 * ε) * density261 A' (box261 Ns')
                ≤ (A''.card : ℝ) / ((box261 Ns'').card : ℝ)
              ∧ AdjustedNice δ Ns'' (A''.image φ))
            ∨ ((1 + ε / 2) * density261 A' (box261 Ns')
                ≤ (A''.card : ℝ) / ((box261 Ns'').card : ℝ)))

noncomputable def muAdj (m : Fin r → ℕ) (δ : ℝ) (A' : Finset (Fin r → ℤ)) (a : Fin r → ℤ)
    (p : Fin r → ℕ) : ℝ :=
  ((cubeBox263 m).card : ℝ)⁻¹
    * ((cubeBox263 m).card : ℝ)⁻¹
    * ∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
        (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0)

/-- The product bound is essential; no individual lower bound on m is assumed. -/
theorem adjusted_volume {δ : ℝ} {p m : Fin r → ℕ} (hδ : 0 ≤ δ)
    (hprod : ((1:ℝ)/9)^r ≤ ∏ i, ((m i:ℝ)+1)/((shrunkM265 δ p i:ℝ)+1)) :
    (∏ i, (δ * (p i : ℝ) / 108)) ≤ ∏ i, ((2*m i+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < ∏ i, ((shrunkM265 δ p i:ℝ)+1) :=
    Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_div_distrib] at hprod
  have h1 := (le_div_iff₀ hp).mp hprod
  calc
    _ ≤ ∏ i, ((1:ℝ)/9) * ((shrunkM265 δ p i:ℝ)+1) := by
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      unfold shrunkM265
      linarith [Nat.lt_floor_add_one (δ * (p i:ℝ) / 12)]
    _ = ((1:ℝ)/9)^r * ∏ i, ((shrunkM265 δ p i:ℝ)+1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i, ((m i:ℝ)+1) := h1
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      exact_mod_cast (by omega : m i + 1 ≤ 2 * m i + 1)

/-- The slack log₂(8/ε) in the original size ledger pays for 36, since ε ≤ 1/10. -/
theorem size_slack {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    3 + Real.logb 2 (864 / ε^2) ≤ Cs810 ε := by
  have h : Real.logb 2 (36:ℝ) ≤ Real.logb 2 (8 / ε) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hε0).mpr (by linarith))
  rw [show (864:ℝ) / ε^2 = 24/ε^2 * 36 by ring,
    Real.logb_mul (by positivity) (by norm_num), Cs810]
  linarith

set_option maxHeartbeats 4800000 in
/-- Adjusted version of Sub347. No Ratio, WideRatio, or prescribed-centre transfer. -/
theorem adjusted810 {R : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)}
    (hr : 2 ≤ r) (hrR : r ≤ R) (hA : A ⊆ box261 Ns)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hprime : PrimeSupply810 (ε / (2 * (R : ℝ))) Ns)
    (hscale : ∀ i, 6 ≤ (ε / (2 * (R : ℝ))) ^ 2 * (Ns i : ℝ))
    (halign : ∀ p : Fin r → ℕ,
      (∀ i, ε / (2 * (R : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ ε / (2 * (R : ℝ)) * (Ns i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      AlignmentInput810 (ε / (2 * (R : ℝ))) p) :
    Outcome Ns A ε (ε / (2 * (R : ℝ)))
      (Cp272 ε R r) (Cs272 ε R r) := by
  classical
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have hε2le : ε ^ 2 ≤ 1 := by
    have h := mul_le_mul hε1 hε1 hε0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith [h]
  have hlog24 : (0 : ℝ) ≤ Real.logb 2 (24 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le]))
  have hlog8 : (0 : ℝ) ≤ Real.logb 2 (8 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr (by linarith))
  have hlog256 : (0 : ℝ) ≤ Real.logb 2 (256 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le]))
  have hRge2 : 2 ≤ R := le_trans hr hrR
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR0
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRge2
  have hrRle : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
  have hrR1 : (r : ℝ) / (R : ℝ) ≤ 1 := by
    rw [div_le_one hR0]; exact hrRle
  have hlogRrnn : (0 : ℝ) ≤ Real.logb 2 ((R : ℝ) / (r : ℝ)) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (by exact_mod_cast (show 0 < r by omega))).mpr hrRle)
  set Cp : ℝ := Cp272 ε R r with hCpdef
  set Cs : ℝ := Cs272 ε R r with hCsdef
  have hCpE : Cp = Cp810 ε + 2 * Real.logb 2 ((R : ℝ) / (r : ℝ)) := rfl
  have hCsE : Cs = Cs810 ε + 2 * Real.logb 2 ((R : ℝ) / (r : ℝ)) := rfl
  have hCpOld : Cp810 ε = 2 + Real.logb 2 (256 / ε ^ 2) := rfl
  have hCsOld : Cs810 ε
      = 3 + Real.logb 2 (24 / ε ^ 2) + Real.logb 2 (8 / ε) := rfl
  by_cases hAempty : A = ∅
  · subst hAempty
    unfold Outcome
    left
    simp [density261]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    -- abbreviations and basic bounds
    set δ : ℝ := ε / (2 * (R : ℝ)) with hδdef
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hδpos : 0 < δ := by
      rw [hδdef]
      positivity
    have hδle : δ ≤ 1 / 40 := by
      rw [hδdef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (R : ℝ))]
      linarith [hε1, hR2]
    have hδhalf : δ / 2 = ε / (4 * (R : ℝ)) := by
      rw [hδdef]
      field_simp
      ring
    have hδr_le : (r : ℝ) * δ ≤ ε / 2 := by
      have heq : (r : ℝ) * δ = (ε / 2) * ((r : ℝ) / (R : ℝ)) := by
        rw [hδdef]
        field_simp
      rw [heq]
      exact mul_le_of_le_one_right (by linarith [hε0.le]) hrR1
    set εd : ℝ := (4 / 3) * ε with hεddef
    have hεdle : εd ≤ 2 / 15 := by rw [hεddef]; linarith [hε1]
    have hεleεd : ε ≤ εd := by rw [hεddef]; linarith [hε0.le]
    have hNpos : ∀ i, 0 < Ns i := by
      obtain ⟨a0, ha0⟩ := hAne
      have h := hA ha0
      rw [mem_box261] at h
      intro i
      have hi1 := (h i).1
      have hi2 := (h i).2
      omega
    obtain ⟨p, hpinj, hp⟩ := hprime
    have hpbound : ∀ i, δ * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ δ * (Ns i : ℝ) :=
      fun i => ⟨(hp i).2.2.1, (hp i).2.2.2⟩
    have hppos : ∀ i, 0 < (p i : ℝ) := by
      intro i
      exact_mod_cast (hp i).1.pos
    set Apr : Finset (Fin r → ℤ) := prune810 A ε with hAprdef
    set μ : ℝ := density261 A (box261 Ns) with hμdef
    set μ' : ℝ := density261 Apr (box261 Ns) with hμ'def
    have hboxposR : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
      rw [card_box261]
      exact_mod_cast Finset.prod_pos (fun i _ => hNpos i)
    have hμpos : 0 < μ := by
      rw [hμdef]
      unfold density261
      exact div_pos (by exact_mod_cast Finset.card_pos.mpr hAne) hboxposR
    have hμnn : 0 ≤ μ := hμpos.le
    have hμ'nn : 0 ≤ μ' := density261_nonneg _ _
    have hprune_card : (1 - ε / 4) * (A.card : ℝ) ≤ (Apr.card : ℝ) := by
      have h := prune_card_ge810 hε0 hAne
      rwa [← hAprdef] at h
    have hμ'ge : (1 - ε / 4) * μ ≤ μ' := by
      rw [hμdef, hμ'def]
      unfold density261
      rw [← mul_div_assoc]
      gcongr
    have hμ'pos : 0 < μ' := by
      have h1 : (0 : ℝ) < (1 - ε / 4) * μ :=
        mul_pos (by linarith) hμpos
      linarith [hμ'ge]
    -- factor `μ ≤ (1+ε)μ'` (used in both increment branches)
    have hfac1 : (1 : ℝ) ≤ (1 + ε) * (1 - ε / 4) :=
      le_trans (by linarith) (factor_increment810 hε0.le (by linarith))
    have hμleμ' : μ ≤ (1 + εd) * μ' := by
      calc μ = 1 * μ := (one_mul μ).symm
        _ ≤ ((1 + ε) * (1 - ε / 4)) * μ :=
            mul_le_mul_of_nonneg_right hfac1 hμnn
        _ = (1 + ε) * ((1 - ε / 4) * μ) := by ring
        _ ≤ (1 + ε) * μ' :=
            mul_le_mul_of_nonneg_left hμ'ge (by linarith)
        _ ≤ (1 + εd) * μ' :=
            mul_le_mul_of_nonneg_right (by linarith [hεleεd]) hμ'nn
    -- products
    have hboxNsR : ((box261 Ns).card : ℝ) = ∏ i, (Ns i : ℝ) := by
      rw [card_box261]
      push_cast
      rfl
    have hprodNspos : (0 : ℝ) < ∏ i, (Ns i : ℝ) :=
      Finset.prod_pos (fun i _ => by exact_mod_cast hNpos i)
    have hprod_p_ge : (δ / 2) ^ r * (∏ i, (Ns i : ℝ)) ≤ ∏ i, (p i : ℝ) := by
      have h1 : ∏ i, (δ * (Ns i : ℝ) / 2) ≤ ∏ i, (p i : ℝ) :=
        Finset.prod_le_prod₀
          (fun i _ => by positivity) (fun i _ => (hpbound i).1)
      have h2 : (∏ i, (δ * (Ns i : ℝ) / 2))
          = (δ / 2) ^ r * ∏ i, (Ns i : ℝ) := by
        have h3 : ∀ i : Fin r, δ * (Ns i : ℝ) / 2 = (δ / 2) * (Ns i : ℝ) :=
          fun i => by ring
        rw [Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rwa [h2] at h1
    have hAcard_eq : (A.card : ℝ) = μ * ∏ i, (Ns i : ℝ) := by
      rw [hμdef]
      unfold density261
      rw [hboxNsR, div_mul_cancel₀ _ (ne_of_gt hprodNspos)]
    have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    -- upper-portion lengths
    have hflp : ∀ i, (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) ≤ 2 * δ * (p i : ℝ) :=
      fun i => Nat.floor_le (by positivity)
    have hlo_le : ∀ i, lo810 δ p i ≤ p i + 1 := by
      intro i
      have hle2 : 2 * δ * (p i : ℝ) ≤ (p i : ℝ) := by
        calc 2 * δ * (p i : ℝ) ≤ 1 * (p i : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith [hδle]) (by positivity)
          _ = (p i : ℝ) := one_mul _
      have hle : (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) ≤ (p i : ℝ) :=
        le_trans (hflp i) hle2
      have hnat : ⌊2 * δ * (p i : ℝ)⌋₊ ≤ p i := by exact_mod_cast hle
      unfold lo810
      omega
    have hup_ge : ∀ i, (1 - 2 * δ) * (p i : ℝ)
        ≤ ((upLen810 δ p i : ℕ) : ℝ) := by
      intro i
      have hcast : ((upLen810 δ p i : ℕ) : ℝ)
          = (p i : ℝ) + 1 - (lo810 δ p i : ℝ) := by
        unfold upLen810
        rw [Nat.cast_sub (hlo_le i)]
        push_cast
        ring
      have hloR : ((lo810 δ p i : ℕ) : ℝ)
          = (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) + 1 := by
        unfold lo810
        push_cast
        ring
      rw [hcast, hloR]
      have h := hflp i
      linarith
    have hup_pos : ∀ i, 0 < upLen810 δ p i := by
      intro i
      have hpos : (0 : ℝ) < (1 - 2 * δ) * (p i : ℝ) :=
        mul_pos (by linarith [hδle]) (hppos i)
      have h : (0 : ℝ) < ((upLen810 δ p i : ℕ) : ℝ) :=
        lt_of_lt_of_le hpos (hup_ge i)
      exact_mod_cast h
    have hUcardR : ∀ a : Fin r → ℤ,
        ((upperSubBox810 δ a p).card : ℝ)
          = ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
      intro a
      rw [card_upperSubBox810]
      push_cast
      rfl
    have hPcardR : ∀ a : Fin r → ℤ,
        ((subBox810 a p).card : ℝ) = ∏ i, (p i : ℝ) := by
      intro a
      rw [card_subBox810]
      push_cast
      rfl
    have hprod_p_pos : (0 : ℝ) < ∏ i, (p i : ℝ) :=
      Finset.prod_pos (fun i _ => hppos i)
    have hUP_ratio_ge : (1 - ε) * (∏ i, (p i : ℝ))
        ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
      have h1 : ∏ i, ((1 - 2 * δ) * (p i : ℝ))
          ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) :=
        Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (by linarith [hδle]) (by positivity))
          (fun i _ => hup_ge i)
      have h2 : (∏ i, ((1 - 2 * δ) * (p i : ℝ)))
          = (1 - 2 * δ) ^ r * ∏ i, (p i : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hbern : (1 : ℝ) - ε ≤ (1 - 2 * δ) ^ r := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -2 * δ by linarith) r
        have hbase : (1 : ℝ) + -2 * δ = 1 - 2 * δ := by ring
        rw [hbase] at h
        have h2δr : (2 : ℝ) * (r : ℝ) * δ ≤ ε := by linarith [hδr_le]
        linarith [h, h2δr]
      calc (1 - ε) * (∏ i, (p i : ℝ))
          ≤ (1 - 2 * δ) ^ r * (∏ i, (p i : ℝ)) :=
            mul_le_mul_of_nonneg_right hbern hprod_p_pos.le
        _ = ∏ i, ((1 - 2 * δ) * (p i : ℝ)) := h2.symm
        _ ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := h1
    -- `r`-power constants for the outcome factors
    have hrpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := by
      intro x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrpow3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := by
      intro x
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    -- enlarged-constant comparison: `(r)^{-(2log₂(R/r))} ≤ (r/R)²`
    have hRrpow : (r : ℝ) ^ (-(2 * Real.logb 2 ((R : ℝ) / (r : ℝ))))
        ≤ ((r : ℝ) / (R : ℝ)) ^ 2 := by
      have ht1 : (1 : ℝ) ≤ (R : ℝ) / (r : ℝ) :=
        (one_le_div hr0).mpr hrRle
      have hlogt : (0 : ℝ) ≤ Real.logb 2 ((R : ℝ) / (r : ℝ)) :=
        Real.logb_nonneg (by norm_num) ht1
      have htle : (R : ℝ) / (r : ℝ)
          ≤ (r : ℝ) ^ (Real.logb 2 ((R : ℝ) / (r : ℝ))) := by
        calc (R : ℝ) / (r : ℝ)
            = (2 : ℝ) ^ (Real.logb 2 ((R : ℝ) / (r : ℝ))) :=
              (Real.rpow_logb (by norm_num) (by norm_num)
                (by linarith [ht1])).symm
          _ ≤ (r : ℝ) ^ (Real.logb 2 ((R : ℝ) / (r : ℝ))) :=
              Real.rpow_le_rpow (by norm_num) hr2 hlogt
      have hpowge : ((R : ℝ) / (r : ℝ)) ^ 2
          ≤ (r : ℝ) ^ (2 * Real.logb 2 ((R : ℝ) / (r : ℝ))) := by
        have heq : (r : ℝ) ^ (2 * Real.logb 2 ((R : ℝ) / (r : ℝ)))
            = ((r : ℝ) ^ (Real.logb 2 ((R : ℝ) / (r : ℝ)))) ^ 2 := by
          have hexp : (2 * Real.logb 2 ((R : ℝ) / (r : ℝ)))
              = Real.logb 2 ((R : ℝ) / (r : ℝ)) * ((2 : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hexp, Real.rpow_mul hr0.le, Real.rpow_natCast]
        rw [heq]
        exact pow_le_pow_left₀ (by linarith [ht1]) htle 2
      have htpos : (0 : ℝ) < (R : ℝ) / (r : ℝ) := by linarith [ht1]
      have h1 : ((r : ℝ) ^ (2 * Real.logb 2 ((R : ℝ) / (r : ℝ))))⁻¹
          ≤ (((R : ℝ) / (r : ℝ)) ^ 2)⁻¹ :=
        (inv_le_inv₀ (Real.rpow_pos_of_pos hr0 _) (pow_pos htpos 2)).mpr hpowge
      have h2 : (r : ℝ) ^ (-(2 * Real.logb 2 ((R : ℝ) / (r : ℝ))))
          = ((r : ℝ) ^ (2 * Real.logb 2 ((R : ℝ) / (r : ℝ))))⁻¹ := by
        rw [Real.rpow_neg hr0.le]
      have heq2 : (((R : ℝ) / (r : ℝ)) ^ 2)⁻¹ = ((r : ℝ) / (R : ℝ)) ^ 2 := by
        rw [← inv_pow, inv_div]
      exact le_trans (le_of_eq h2) (le_trans h1 (le_of_eq heq2))
    have hsplitCp : (r : ℝ) ^ (-Cp)
        = (r : ℝ) ^ (-Cp810 ε)
          * (r : ℝ) ^ (-(2 * Real.logb 2 ((R : ℝ) / (r : ℝ)))) := by
      rw [hCpE, ← Real.rpow_add hr0]
      congr 1
      ring
    have hsplitCs : (r : ℝ) ^ (-Cs)
        = (r : ℝ) ^ (-Cs810 ε)
          * (r : ℝ) ^ (-(2 * Real.logb 2 ((R : ℝ) / (r : ℝ)))) := by
      rw [hCsE, ← Real.rpow_add hr0]
      congr 1
      ring
    -- old (Sub328) bounds at `Cp810 ε`/`Cs810 ε`, proof rank `r`
    have hrsize1_old : (r : ℝ) ^ (-Cs810 ε) ≤ ε / (8 * (r : ℝ)) := by
      have ht : (1 : ℝ) ≤ 8 / ε := (one_le_div hε0).mpr (by linarith)
      have h1 := rpow_neg_le810 (t := 8 / ε) (k := 2) ht (by norm_num) hr2
      have hCs2 : 2 + Real.logb 2 (8 / ε) ≤ Cs810 ε := by
        rw [hCsOld]; linarith [hlog24]
      have h2 : (r : ℝ) ^ (-Cs810 ε)
          ≤ (r : ℝ) ^ (-(2 + Real.logb 2 (8 / ε))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [hCs2])
      have h3 : (1 : ℝ) / ((8 / ε) * (r : ℝ) ^ (2 : ℝ))
          ≤ ε / (8 * (r : ℝ)) := by
        rw [hrpow2]
        have heq : (1 : ℝ) / ((8 / ε) * (r : ℝ) ^ 2)
            = ε / (8 * (r : ℝ) ^ 2) := by
          field_simp
        rw [heq]
        exact div_le_div_of_nonneg_left hε0.le (by positivity)
          (by nlinarith [hr1, hr0])
      exact le_trans h2 (le_trans h1 h3)
    have hrsize2_old : (r : ℝ) ^ (-Cs810 ε)
        ≤ ε ^ 2 / (864 * (r : ℝ) ^ 2) := by
      have ht : (1 : ℝ) ≤ 864 / ε ^ 2 :=
        (one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le])
      have h1 := rpow_neg_le810 (t := 864 / ε ^ 2) (k := 3) ht (by norm_num) hr2
      have hCs3 : 3 + Real.logb 2 (864 / ε ^ 2) ≤ Cs810 ε := by
        exact size_slack hε0 hε1
      have h2 : (r : ℝ) ^ (-Cs810 ε)
          ≤ (r : ℝ) ^ (-(3 + Real.logb 2 (864 / ε ^ 2))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [hCs3])
      have h3 : (1 : ℝ) / ((864 / ε ^ 2) * (r : ℝ) ^ (3 : ℝ))
          ≤ ε ^ 2 / (864 * (r : ℝ) ^ 2) := by
        rw [hrpow3]
        have heq : (1 : ℝ) / ((864 / ε ^ 2) * (r : ℝ) ^ 3)
            = ε ^ 2 / (864 * (r : ℝ) ^ 3) := by
          field_simp
        rw [heq]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hrr : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
          calc (r : ℝ) ^ 2 = (r : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (r : ℝ) ^ 2 * (r : ℝ) :=
                mul_le_mul_of_nonneg_left hr1 (by positivity)
            _ = (r : ℝ) ^ 3 := by ring
        nlinarith [hrr]
      exact le_trans h2 (le_trans h1 h3)
    have hrprog_old : (r : ℝ) ^ (-Cp810 ε)
        ≤ (ε / 64) * (ε / (4 * (r : ℝ))) := by
      have ht : (1 : ℝ) ≤ 256 / ε ^ 2 :=
        (one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le])
      have h1 := rpow_neg_le810 (t := 256 / ε ^ 2) (k := 2) ht (by norm_num) hr2
      have h3 : (1 : ℝ) / ((256 / ε ^ 2) * (r : ℝ) ^ (2 : ℝ))
          ≤ (ε / 64) * (ε / (4 * (r : ℝ))) := by
        rw [hrpow2]
        have heq : (1 : ℝ) / ((256 / ε ^ 2) * (r : ℝ) ^ 2)
            = ε ^ 2 / (256 * (r : ℝ) ^ 2) := by
          field_simp
        have heq2 : ε ^ 2 / (256 * (r : ℝ) ^ 2) ≤ ε ^ 2 / (256 * (r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [hr1, hr0])
        have heq3 : ε ^ 2 / (256 * (r : ℝ))
            = (ε / 64) * (ε / (4 * (r : ℝ))) := by
          field_simp
          ring
        rw [heq]
        exact le_trans heq2 (le_of_eq heq3)
      have hCp' : (r : ℝ) ^ (-Cp810 ε)
          ≤ (r : ℝ) ^ (-(2 + Real.logb 2 (256 / ε ^ 2))) :=
        le_of_eq (by rw [hCpOld])
      exact le_trans hCp' (le_trans h1 h3)
    -- new bounds at the enlarged constants, δ-rank `R`
    have hrsize1 : (r : ℝ) ^ (-Cs) ≤ ε / (8 * (R : ℝ)) := by
      rw [hsplitCs]
      have hle := mul_le_mul hrsize1_old hRrpow
        (Real.rpow_nonneg hr0.le _) (by positivity)
      have heq : (ε / (8 * (r : ℝ))) * ((r : ℝ) / (R : ℝ)) ^ 2
          = (ε / (8 * (R : ℝ))) * ((r : ℝ) / (R : ℝ)) := by
        field_simp
      have hfin : (ε / (8 * (R : ℝ))) * ((r : ℝ) / (R : ℝ))
          ≤ ε / (8 * (R : ℝ)) := by
        calc (ε / (8 * (R : ℝ))) * ((r : ℝ) / (R : ℝ))
            ≤ (ε / (8 * (R : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hrR1 (by positivity)
          _ = ε / (8 * (R : ℝ)) := mul_one _
      exact le_trans hle (by rw [heq]; exact hfin)
    have hrsize2 : (r : ℝ) ^ (-Cs) ≤ ε ^ 2 / (864 * (R : ℝ) ^ 2) := by
      rw [hsplitCs]
      have hle := mul_le_mul hrsize2_old hRrpow
        (Real.rpow_nonneg hr0.le _) (by positivity)
      have heq : (ε ^ 2 / (864 * (r : ℝ) ^ 2)) * ((r : ℝ) / (R : ℝ)) ^ 2
          = ε ^ 2 / (864 * (R : ℝ) ^ 2) := by
        field_simp
      exact le_trans hle (le_of_eq heq)
    have hrprog : (r : ℝ) ^ (-Cp) ≤ (ε / 64) * (ε / (4 * (R : ℝ))) := by
      rw [hsplitCp]
      have hle := mul_le_mul hrprog_old hRrpow
        (Real.rpow_nonneg hr0.le _) (by positivity)
      have heq : ((ε / 64) * (ε / (4 * (r : ℝ)))) * ((r : ℝ) / (R : ℝ)) ^ 2
          = ((ε / 64) * (ε / (4 * (R : ℝ)))) * ((r : ℝ) / (R : ℝ)) := by
        field_simp
      have hfin : ((ε / 64) * (ε / (4 * (R : ℝ)))) * ((r : ℝ) / (R : ℝ))
          ≤ (ε / 64) * (ε / (4 * (R : ℝ))) := by
        calc ((ε / 64) * (ε / (4 * (R : ℝ)))) * ((r : ℝ) / (R : ℝ))
            ≤ ((ε / 64) * (ε / (4 * (R : ℝ)))) * 1 :=
              mul_le_mul_of_nonneg_left hrR1 (by positivity)
          _ = (ε / 64) * (ε / (4 * (R : ℝ))) := mul_one _
      exact le_trans hle (by rw [heq]; exact hfin)
    have hfacsize : ((r : ℝ) ^ (-Cs)) ^ r
        ≤ (1 / 2) * (ε / (4 * (R : ℝ))) ^ r := by
      have h1 : ((r : ℝ) ^ (-Cs)) ^ r ≤ (ε / (8 * (R : ℝ))) ^ r :=
        pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrsize1 r
      have h2 : (ε / (8 * (R : ℝ))) ^ r
          ≤ (1 / 2) * (ε / (4 * (R : ℝ))) ^ r := by
        have heq : ε / (8 * (R : ℝ)) = (1 / 2) * (ε / (4 * (R : ℝ))) := by
          field_simp
          ring
        rw [heq, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_self810 (by norm_num) (by norm_num) (by omega))
          (by positivity)
      exact le_trans h1 h2
    -- smoothing averages and the dichotomy (self-proved smoothing
    -- at `εd = 4ε/3`; the bounded-`p` hypothesis `hsmooth` is not
    -- needed since it does not cover `pᵢ+1 > δ·Nsᵢ`)
    have hp3 : ∀ i, 3 ≤ p i := by
      intro i
      have hprime_i := (hp i).1
      have hne2 := (hp i).2.1
      have hge2 : 2 ≤ p i := hprime_i.two_le
      omega
    obtain ⟨hsm1, hsm2⟩ := smoothing810_272 hA hNpos hδpos.le hδpos hδle
      hp3 (fun i => (hpbound i).2) hδr_le hε0.le Apr
      (prune810_subset810 A ε)
    rw [← hμ'def] at hsm1 hsm2
    have instp : ∀ i, NeZero (p i) := fun i => ⟨(hp i).1.ne_zero⟩
    obtain ⟨m, ρ, hm, _, hEq, hreg, _, hcardΓ, hρ, hρ1, hfloorρ, hprodM⟩ :=
      exists_adjusted_with_floor
        (N := p) (by omega : 0 < r) (fun i => ⟨(hp i).1, (hp i).2.1⟩)
        hδpos (by linarith)
    have hsmall : ∀ i, m i ≤ m810 δ p i := by
      intro i
      refine (hm i).trans ?_
      unfold shrunkM265 m810
      exact Nat.floor_mono (by linarith [mul_nonneg hδpos.le (hppos i).le])
    have hmv1 : ∀ i, 2 * (m i : ℤ) ≤ v810 δ p i := by
      intro i
      have := two_m810_le_v810_268 hδpos.le hδle hp3 i
      have := hsmall i
      omega
    have hmv2 : ∀ i, v810 δ p i + 2 * (m i : ℤ) ≤ (p i : ℤ) + 1 := by
      intro i
      have := v810_add_two_m810_le_268 hδpos.le hδle hp3 i
      have := hsmall i
      omega
    have hlarge : ∀ i, 3 ≤ δ * (p i : ℝ) := by
      intro i
      have hs : 6 ≤ δ ^ 2 * (Ns i : ℝ) := hscale i
      nlinarith [mul_le_mul_of_nonneg_left (hpbound i).1 hδpos.le]
    have hAprBox : Apr ⊆ box261 Ns := (prune810_subset810 A ε).trans hA
    have hsumAdj : (∑ a ∈ transBox810 Ns p, muAdj m δ Apr a p)
        = ∑ a ∈ transBox810 Ns p, mu2_810 δ Apr a p := by
      rw [sum_mu2_810_eq_268 hAprBox (two_m810_le_v810_268 hδpos.le hδle hp3)
        (v810_add_two_m810_le_268 hδpos.le hδle hp3)]
      exact sum_mu2_general_268 hAprBox hmv1 hmv2
    rw [← hsumAdj] at hsm2
    have hTne : (transBox810 Ns p).Nonempty := by
      refine ⟨0, ?_⟩
      unfold transBox810
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      simp
    obtain hdich := dichotomy810 (transBox810 Ns p) hTne
      (fun a => mu1_810 δ Apr a p) (fun a => muAdj m δ Apr a p) μ' εd
      hμ'pos hsm1 hsm2
    rcases hdich with ⟨a, _haT, hinc⟩ | ⟨a, _haT, hmu1le, hmu2le, hmu1ge, hmu2ge⟩
    · -- increment cases
      rcases hinc with hinc1 | hinc2
      · -- μ₁'' increment onto U_a, box = upLen810
        have hUpos : (0 : ℝ) < ((upperSubBox810 δ a p).card : ℝ) := by
          rw [hUcardR]
          exact Finset.prod_pos (fun i _ => by exact_mod_cast hup_pos i)
        have hmu1nn : 0 ≤ mu1_810 δ Apr a p := by
          have hle : (1 + ε) * μ' ≤ (1 + εd) * μ' :=
            mul_le_mul_of_nonneg_right (by linarith [hεleεd]) hμ'nn
          have h := mul_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith) hμ'nn
          linarith [hinc1, hle, h]
        have hcard_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
            = mu1_810 δ Apr a p * ((upperSubBox810 δ a p).card : ℝ) := by
          unfold mu1_810 density261
          rw [div_mul_cancel₀ _ (ne_of_gt hUpos)]
        have hdens_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
              / ((box261 (upLen810 δ p)).card : ℝ)
            = mu1_810 δ Apr a p := by
          have hboxup : ((box261 (upLen810 δ p)).card : ℝ)
              = ((upperSubBox810 δ a p).card : ℝ) := by
            rw [card_box261, hUcardR]
            push_cast
            rfl
          rw [hboxup, hcard_eq]
          exact mul_div_cancel_right₀ _ (ne_of_gt hUpos)
        have hsize : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
            ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
          rw [rpow_neg_mul_eq_pow810]
          have step1 : μ * ((1 - ε) * (ε / (4 * (R : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ)) ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
            rw [hcard_eq, hUcardR]
            have hc1 : μ ≤ mu1_810 δ Apr a p := le_trans hμleμ' hinc1
            have hc2 : (1 - ε) * (ε / (4 * (R : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
              have hge : (1 - ε) * (∏ i, (p i : ℝ))
                  ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := hUP_ratio_ge
              have hpge : (ε / (4 * (R : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                  ≤ ∏ i, (p i : ℝ) := by
                rw [← hδhalf]
                exact hprod_p_ge
              calc (1 - ε) * (ε / (4 * (R : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                  = (1 - ε) * ((ε / (4 * (R : ℝ))) ^ r * ∏ i, (Ns i : ℝ)) := by ring
                _ ≤ (1 - ε) * ∏ i, (p i : ℝ) :=
                    mul_le_mul_of_nonneg_left hpge (by linarith)
                _ ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := hge
            have hc2nn : (0 : ℝ) ≤ (1 - ε) * (ε / (4 * (R : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ) :=
              mul_nonneg (mul_nonneg (by linarith) (by positivity))
                (Finset.prod_nonneg fun i _ => by positivity)
            exact mul_le_mul hc1 hc2 hc2nn hmu1nn
          have step2 : ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
              ≤ μ * ((1 - ε) * (ε / (4 * (R : ℝ))) ^ r
                  * ∏ i, (Ns i : ℝ)) := by
            rw [hAcard_eq]
            have hfac : ((r : ℝ) ^ (-Cs)) ^ r
                ≤ (1 - ε) * (ε / (4 * (R : ℝ))) ^ r := by
              have h := hfacsize
              have h12 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
              calc ((r : ℝ) ^ (-Cs)) ^ r
                  ≤ (1 / 2) * (ε / (4 * (R : ℝ))) ^ r := h
                _ ≤ (1 - ε) * (ε / (4 * (R : ℝ))) ^ r :=
                    mul_le_mul_of_nonneg_right h12 (by positivity)
            calc ((r : ℝ) ^ (-Cs)) ^ r * (μ * ∏ i, (Ns i : ℝ))
                = μ * (((r : ℝ) ^ (-Cs)) ^ r * ∏ i, (Ns i : ℝ)) := by ring
              _ ≤ μ * ((1 - ε) * (ε / (4 * (R : ℝ))) ^ r
                    * ∏ i, (Ns i : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hfac hprodNspos.le) hμnn
          exact le_trans step2 step1
        have hdens_inc : (1 + ε / 2) * μ
            ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
              / ((box261 (upLen810 δ p)).card : ℝ) := by
          rw [hdens_eq]
          calc (1 + ε / 2) * μ ≤ (1 + ε) * ((1 - ε / 4) * μ) := by
                have h := mul_le_mul_of_nonneg_right
                  (factor_increment810 hε0.le (by linarith)) hμnn
                have heq : ((1 + ε) * (1 - ε / 4)) * μ
                    = (1 + ε) * ((1 - ε / 4) * μ) := by ring
                rwa [heq] at h
            _ ≤ (1 + ε) * μ' :=
                mul_le_mul_of_nonneg_left hμ'ge (by linarith)
            _ ≤ (1 + εd) * μ' :=
                mul_le_mul_of_nonneg_right (by linarith [hεleεd]) hμ'nn
            _ ≤ mu1_810 δ Apr a p := hinc1
        unfold Outcome
        refine Or.inr ⟨r, upLen810 δ p, Apr ∩ upperSubBox810 δ a p,
          fun x => x - (a + shift810 δ p), ?_, ?_, ?_, le_refl r, hsize,
          Or.inr ?_⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxU
          have hxy : x - (a + shift810 δ p) = y := by
            rw [← hyx]
            exact add_sub_cancel_left _ _
          show x - (a + shift810 δ p) ∈ box261 (upLen810 δ p)
          rw [hxy]
          exact hy
        · exact freiman2_sub_const810 _
        · rw [← hμdef]
          exact hdens_inc
      · -- μ₂'' increment onto a translate of B, box = 2m+1
        have hBmne : (cubeBox263 m).Nonempty := by
          refine ⟨0, ?_⟩
          rw [mem_cubeBox263]
          intro i
          simp
        have hBmcardpos : (0 : ℝ) < ((cubeBox263 m).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hBmne
        set g : (Fin r → ℤ) → ℝ := fun b' =>
          ((cubeBox263 m).card : ℝ)⁻¹
            * ∑ b ∈ cubeBox263 m,
                (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) with hgdef
        have hmu2eq : muAdj m δ Apr a p
            = (∑ b' ∈ cubeBox263 m, g b')
              / ((cubeBox263 m).card : ℝ) := by
          have hsumg : (∑ b' ∈ cubeBox263 m, g b')
              = ((cubeBox263 m).card : ℝ)⁻¹
                * ∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
                    (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
            rw [hgdef]
            simp only []
            rw [← Finset.mul_sum, Finset.sum_comm]
          rw [hsumg]
          unfold muAdj
          rw [div_eq_inv_mul]
          ring
        obtain ⟨b', hb', hgle⟩ := exists_ge_avg810 _ hBmne g
        rw [← hmu2eq] at hgle
        set c0 : Fin r → ℤ := a + v810 δ p - b' with hc0def
        set Sbox : Finset (Fin r → ℤ) :=
          (cubeBox263 m).image (fun b => c0 + b) with hSdef
        have hScard : (Sbox.card : ℝ) = ((cubeBox263 m).card : ℝ) := by
          rw [hSdef, Finset.card_image_of_injective _ (add_right_injective c0)]
        have hBcard : ((cubeBox263 m).card : ℝ)
            = ∏ i, ((2 * m i + 1 : ℕ) : ℝ) := by
          rw [card_cubeBox810]
          push_cast
          rfl
        have hApre_eq : Apr ∩ Sbox
            = ((cubeBox263 m).filter
                (fun b => a + v810 δ p + b - b' ∈ Apr)).image
                (fun b => c0 + b) := by
          ext x
          simp only [hSdef, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          have hcb : ∀ b : Fin r → ℤ, c0 + b = a + v810 δ p + b - b' := by
            intro b
            rw [hc0def]
            abel
          constructor
          · rintro ⟨hxApr, b, hb, hbx⟩
            refine ⟨b, ⟨hb, ?_⟩, hbx⟩
            rw [← hcb b, hbx]
            exact hxApr
          · rintro ⟨b, ⟨hb, hbApr⟩, hbx⟩
            refine ⟨?_, b, hb, hbx⟩
            rw [← hbx, hcb b]
            exact hbApr
        have hAprecard : ((Apr ∩ Sbox).card : ℝ)
            = g b' * ((cubeBox263 m).card : ℝ) := by
          have h1 : ((Apr ∩ Sbox).card : ℝ)
              = ((cubeBox263 m).filter
                  (fun b => a + v810 δ p + b - b' ∈ Apr)).card := by
            rw [hApre_eq, Finset.card_image_of_injective _
              (add_right_injective c0)]
          rw [h1]
          have h2 : g b' * ((cubeBox263 m).card : ℝ)
              = ∑ b ∈ cubeBox263 m,
                  (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
            rw [hgdef]
            simp only []
            have hcne : ((cubeBox263 m).card : ℝ) ≠ 0 :=
              ne_of_gt hBmcardpos
            rw [mul_comm (((cubeBox263 m).card : ℝ)⁻¹ * _)
              ((cubeBox263 m).card : ℝ), ← mul_assoc,
              mul_inv_cancel₀ hcne, one_mul]
          rw [h2, Finset.sum_boole]
        have hmu2nn : 0 ≤ muAdj m δ Apr a p := by
          have hle : (1 + ε) * μ' ≤ (1 + εd) * μ' :=
            mul_le_mul_of_nonneg_right (by linarith [hεleεd]) hμ'nn
          have h := mul_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith) hμ'nn
          linarith [hinc2, hle, h]
        have hdens_eq : ((Apr ∩ Sbox).card : ℝ)
              / ((box261 (fun i => 2 * m i + 1)).card : ℝ) = g b' := by
          have hbox : ((box261 (fun i => 2 * m i + 1)).card : ℝ)
              = ((cubeBox263 m).card : ℝ) := by
            rw [card_box261, hBcard]
            push_cast
            rfl
          rw [hbox, hAprecard]
          exact mul_div_cancel_right₀ _ (ne_of_gt hBmcardpos)
        have hdens_inc : (1 + ε / 2) * μ
            ≤ ((Apr ∩ Sbox).card : ℝ)
              / ((box261 (fun i => 2 * m i + 1)).card : ℝ) := by
          rw [hdens_eq]
          calc (1 + ε / 2) * μ ≤ (1 + ε) * ((1 - ε / 4) * μ) := by
                have h := mul_le_mul_of_nonneg_right
                  (factor_increment810 hε0.le (by linarith)) hμnn
                have heq : ((1 + ε) * (1 - ε / 4)) * μ
                    = (1 + ε) * ((1 - ε / 4) * μ) := by ring
                rwa [heq] at h
            _ ≤ (1 + ε) * μ' :=
                mul_le_mul_of_nonneg_left hμ'ge (by linarith)
            _ ≤ (1 + εd) * μ' :=
                mul_le_mul_of_nonneg_right (by linarith [hεleεd]) hμ'nn
            _ ≤ muAdj m δ Apr a p := hinc2
            _ ≤ g b' := hgle
        have hsize : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
            ≤ ((Apr ∩ Sbox).card : ℝ) := by
          rw [rpow_neg_mul_eq_pow810, hAprecard]
          have hprod1 : ∏ i, (δ * (p i : ℝ) / 108)
              ≤ ∏ i, ((2 * m i + 1 : ℕ) : ℝ) :=
            adjusted_volume hδpos.le hprodM
          have hprod2 : (∏ i, (δ * (p i : ℝ) / 108))
              = (δ / 108) ^ r * ∏ i, (p i : ℝ) := by
            have h3 : ∀ i : Fin r, δ * (p i : ℝ) / 108 = (δ / 108) * (p i : ℝ) :=
              fun i => by ring
            rw [Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hgnn : (0 : ℝ) ≤ g b' := le_trans hmu2nn hgle
          have hstep : μ * ((δ ^ 2 / 216) ^ r * ∏ i, (Ns i : ℝ))
              ≤ g b' * ((cubeBox263 m).card : ℝ) := by
            rw [hBcard]
            have hgle' : (1 + εd) * μ' ≤ g b' := le_trans hinc2 hgle
            have hc1 : μ ≤ g b' := le_trans hμleμ' hgle'
            have hc2 : (δ ^ 2 / 216) ^ r * ∏ i, (Ns i : ℝ)
                ≤ ∏ i, ((2 * m i + 1 : ℕ) : ℝ) := by
              have heq : (δ ^ 2 / 216) ^ r * ∏ i, (Ns i : ℝ)
                  = ((δ / 108) * (δ / 2)) ^ r * ∏ i, (Ns i : ℝ) := by ring_nf
              rw [heq, mul_pow]
              calc ((δ / 108) ^ r * (δ / 2) ^ r) * ∏ i, (Ns i : ℝ)
                  = (δ / 108) ^ r * ((δ / 2) ^ r * ∏ i, (Ns i : ℝ)) := by ring
                _ ≤ (δ / 108) ^ r * ∏ i, (p i : ℝ) :=
                    mul_le_mul_of_nonneg_left hprod_p_ge (by positivity)
                _ = ∏ i, (δ * (p i : ℝ) / 108) := hprod2.symm
                _ ≤ ∏ i, ((2 * m i + 1 : ℕ) : ℝ) := hprod1
            exact mul_le_mul hc1 hc2 (by positivity) hgnn
          have hδ6 : δ ^ 2 / 216 = ε ^ 2 / (864 * (R : ℝ) ^ 2) := by
            rw [hδdef]
            field_simp
            ring
          calc ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
              = μ * (((r : ℝ) ^ (-Cs)) ^ r * ∏ i, (Ns i : ℝ)) := by
                rw [hAcard_eq]; ring
            _ ≤ μ * ((ε ^ 2 / (864 * (R : ℝ) ^ 2)) ^ r * ∏ i, (Ns i : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrsize2 r)
                    hprodNspos.le) hμnn
            _ = μ * ((δ ^ 2 / 216) ^ r * ∏ i, (Ns i : ℝ)) := by rw [← hδ6]
            _ ≤ g b' * ((cubeBox263 m).card : ℝ) := hstep
        unfold Outcome
        refine Or.inr ⟨r, fun i => 2 * m i + 1, Apr ∩ Sbox,
          fun x => x + (-c0 + (fun i => ((m i : ℤ) + 1))), ?_, ?_, ?_,
          le_refl r, hsize, Or.inr ?_⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxS : x ∈ Sbox := (Finset.mem_inter.mp hx).2
          rw [hSdef] at hxS
          obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hxS
          show x + (-c0 + (fun i => ((m i : ℤ) + 1))) ∈ _
          rw [mem_box261]
          intro i
          have hbi := (mem_cubeBox263.mp hb) i
          have hxi : x i = c0 i + b i := by
            have h := congrFun hbx i
            simpa only [Pi.add_apply] using h.symm
          have hφi : (x + (-c0 + (fun i => ((m i : ℤ) + 1)))) i
              = b i + (m i : ℤ) + 1 := by
            simp only [Pi.add_apply, Pi.neg_apply]
            rw [hxi]
            ring
          have hcast : (((2 * m i + 1 : ℕ)) : ℤ)
              = 2 * (m i : ℤ) + 1 := by
            push_cast
            ring
          rw [hφi, hcast]
          constructor <;> omega
        · exact freiman2_add_const810 _
        · rw [← hμdef]
          exact hdens_inc
    · -- dichotomy right case: nice configuration or many progressions
      have hUpos : (0 : ℝ) < ((upperSubBox810 δ a p).card : ℝ) := by
        rw [hUcardR]
        exact Finset.prod_pos (fun i _ => by exact_mod_cast hup_pos i)
      have hPpos : (0 : ℝ) < ((subBox810 a p).card : ℝ) := by
        rw [hPcardR]
        exact hprod_p_pos
      have hdens_ratio := dens_eq810 (A' := Apr) (a := a) (p := p) hUpos hPpos
      have hratio_ge : (1 - ε)
          ≤ ((upperSubBox810 δ a p).card : ℝ) / ((subBox810 a p).card : ℝ) := by
        rw [le_div_iff₀ hPpos, hUcardR, hPcardR]
        exact hUP_ratio_ge
      have hupcast : ∀ i, ((upLen810 δ p i : ℕ) : ℝ)
          = (p i : ℝ) + 1 - (lo810 δ p i : ℝ) := by
        intro i
        unfold upLen810
        rw [Nat.cast_sub (hlo_le i)]
        push_cast
        ring
      have hratio_le : ((upperSubBox810 δ a p).card : ℝ)
          / ((subBox810 a p).card : ℝ) ≤ 1 := by
        rw [div_le_one hPpos, hUcardR, hPcardR]
        apply Finset.prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        rw [hupcast i]
        have hlo1 : (1 : ℝ) ≤ ((lo810 δ p i : ℕ) : ℝ) := by
          unfold lo810
          have hnn : (0 : ℝ) ≤ (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) := by positivity
          push_cast
          linarith
        linarith
      have hmu1nn : 0 ≤ mu1_810 δ Apr a p := by
        have h := mul_pos (show (0 : ℝ) < 1 - 2 * εd by linarith [hεdle]) hμ'pos
        linarith [hmu1ge]
      have hdens_ge : (1 - ε) * mu1_810 δ Apr a p ≤ dens_810 δ Apr a p := by
        rw [hdens_ratio]
        exact mul_le_mul_of_nonneg_right hratio_ge hmu1nn
      have hdens_le : dens_810 δ Apr a p ≤ mu1_810 δ Apr a p := by
        rw [hdens_ratio]
        calc ((upperSubBox810 δ a p).card : ℝ)
              / ((subBox810 a p).card : ℝ) * mu1_810 δ Apr a p
            ≤ 1 * mu1_810 δ Apr a p :=
              mul_le_mul_of_nonneg_right hratio_le hmu1nn
          _ = mu1_810 δ Apr a p := one_mul _
      have hμdens_ge : (1 - 5 * ε) * μ ≤ dens_810 δ Apr a p := by
        calc (1 - 5 * ε) * μ
            ≤ (1 - ε) * (1 - 2 * εd) * (1 - ε / 4) * μ :=
              mul_le_mul_of_nonneg_right
                (factor_nice272 hε0.le hε1 (le_of_eq hεddef)) hμnn
          _ = ((1 - ε) * (1 - 2 * εd)) * ((1 - ε / 4) * μ) := by ring
          _ ≤ ((1 - ε) * (1 - 2 * εd)) * μ' :=
              mul_le_mul_of_nonneg_left hμ'ge
                (mul_nonneg (by linarith) (by linarith [hεdle]))
          _ = (1 - ε) * ((1 - 2 * εd) * μ') := by ring
          _ ≤ (1 - ε) * mu1_810 δ Apr a p :=
              mul_le_mul_of_nonneg_left hmu1ge (by linarith)
          _ ≤ dens_810 δ Apr a p := hdens_ge
      have hcardApre_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
          = dens_810 δ Apr a p * ((subBox810 a p).card : ℝ) := by
        unfold dens_810 density261
        rw [div_mul_cancel₀ _ (ne_of_gt hPpos)]
      have hApre_size : (1 / 2) * (ε / (4 * (R : ℝ))) ^ r * (A.card : ℝ)
          ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
        rw [hcardApre_eq, hPcardR]
        have hd1 : (1 / 2) * μ ≤ dens_810 δ Apr a p :=
          le_trans (mul_le_mul_of_nonneg_right
            (show (1 / 2 : ℝ) ≤ 1 - 5 * ε by linarith) hμnn) hμdens_ge
        have hpge : (ε / (4 * (R : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
            ≤ ∏ i, (p i : ℝ) := by
          rw [← hδhalf]
          exact hprod_p_ge
        have hdnn : (0 : ℝ) ≤ dens_810 δ Apr a p :=
          le_trans (mul_nonneg (by linarith) hmu1nn) hdens_ge
        calc (1 / 2) * (ε / (4 * (R : ℝ))) ^ r * (A.card : ℝ)
            = ((1 / 2) * μ) * ((ε / (4 * (R : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ)) := by
              rw [hAcard_eq]; ring
          _ ≤ dens_810 δ Apr a p * ∏ i, (p i : ℝ) :=
              mul_le_mul hd1 hpge (by positivity) hdnn
      have hsize_out : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
          ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
        rw [rpow_neg_mul_eq_pow810]
        calc ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
            ≤ ((1 / 2) * (ε / (4 * (R : ℝ))) ^ r) * (A.card : ℝ) :=
              mul_le_mul_of_nonneg_right hfacsize hAcardnn
          _ = (1 / 2) * (ε / (4 * (R : ℝ))) ^ r * (A.card : ℝ) := by ring
          _ ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := hApre_size
      have himage_card :
          ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)).card
            = (Apr ∩ upperSubBox810 δ a p).card :=
        Finset.card_image_of_injective _
          (fun x y h => by linear_combination h)
      have hdens_image : density261
            ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)) (box261 p)
          = dens_810 δ Apr a p := by
        unfold dens_810 density261
        rw [himage_card, card_box261, card_subBox810]
      by_cases hnice4 : ∀ w ∈ (Apr ∩ upperSubBox810 δ a p).image
            (fun x => x - a),
          (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
            (w + w) : ℝ)
            ≤ (density261 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                (box261 p) / 4)
              * (((Apr ∩ upperSubBox810 δ a p).image
                  (fun x => x - a)).card : ℝ)
      · -- nice branch: verify IsNiceAt (1)--(4)
        have hnice : IsNiceAt δ p
            ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)) m := by
          unfold IsNiceAt
          refine ⟨?_, hpinj, ?_, ?_, ?_, hnice4⟩
          · intro i
            exact ⟨(hp i).1, (hp i).2.1⟩
          · intro w hw
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
            have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
            have hxP := upper_subset_subBox810 hlo_le a hxU
            unfold subBox810 at hxP
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxP
            have hxy : x - a = y := by linear_combination -hyx
            show x - a ∈ box261 p
            rw [hxy]
            exact hy
          · intro w hw i
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
            have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
            rw [mem_upper_iff810 hlo_le] at hxU
            have h1 := (hxU i).1
            have h2 : (2 * δ * (p i : ℝ)) ≤ ((lo810 δ p i : ℕ) : ℝ) := by
              have hlt := Nat.lt_floor_add_one (2 * δ * (p i : ℝ))
              have hloR : ((lo810 δ p i : ℕ) : ℝ)
                  = (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) + 1 := by
                unfold lo810
                push_cast
                ring
              rw [hloR]
              linarith
            have hcast : ((lo810 δ p i : ℕ) : ℝ)
                ≤ (((x - a) i : ℤ) : ℝ) := by
              have h1' : ((lo810 δ p i : ℕ) : ℝ) ≤ ((x i - a i : ℤ) : ℝ) := by
                exact_mod_cast h1
              simpa only [Pi.sub_apply] using h1'
            linarith [h2, hcast]
          · show density261 ((Apr ∩ upperSubBox810 δ a p).image
                  (fun x => x - a)) (box261 p) / 2
                ≤ ((cubeBox263 m).card : ℝ)⁻¹
                  * ((cubeBox263 m).card : ℝ)⁻¹
                  * ∑ b ∈ cubeBox263 m,
                      ∑ b' ∈ cubeBox263 m,
                        (if v810 δ p + b - b'
                          ∈ (Apr ∩ upperSubBox810 δ a p).image
                            (fun x => x - a) then (1 : ℝ) else 0)
            have hsum_eq : (∑ b ∈ cubeBox263 m,
                  ∑ b' ∈ cubeBox263 m,
                    (if v810 δ p + b - b'
                      ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)
                      then (1 : ℝ) else 0))
                = ∑ b ∈ cubeBox263 m,
                    ∑ b' ∈ cubeBox263 m,
                      (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro b' hb'
              have hiff : (v810 δ p + b - b'
                    ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                  ↔ (a + v810 δ p + b - b' ∈ Apr) := by
                constructor
                · intro hw
                  obtain ⟨x, hx, hxx⟩ := Finset.mem_image.mp hw
                  have hxeq : x = a + v810 δ p + b - b' := by
                    linear_combination hxx
                  rw [hxeq] at hx
                  exact (Finset.mem_inter.mp hx).1
                · intro hw
                  refine Finset.mem_image.mpr ⟨a + v810 δ p + b - b',
                    Finset.mem_inter.mpr ⟨hw, (halign p hpbound hp3) a b b'
                       (cubeBox_mono274 hsmall hb) (cubeBox_mono274 hsmall hb')⟩, ?_⟩
                  abel
              by_cases hmem : v810 δ p + b - b'
                  ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)
              · rw [if_pos hmem, if_pos (hiff.mp hmem)]
              · rw [if_neg hmem, if_neg (fun h => hmem (hiff.mpr h))]
            have hmu2form : muAdj m δ Apr a p
                = ((cubeBox263 m).card : ℝ)⁻¹
                  * ((cubeBox263 m).card : ℝ)⁻¹
                  * ∑ b ∈ cubeBox263 m,
                      ∑ b' ∈ cubeBox263 m,
                        (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) :=
              rfl
            rw [hdens_image, hsum_eq, ← hmu2form]
            have hd1 : dens_810 δ Apr a p ≤ (1 + εd) * μ' :=
              le_trans hdens_le hmu1le
            have hd2 : ((1 + εd) / 2) * μ' ≤ (1 - 2 * εd) * μ' :=
              mul_le_mul_of_nonneg_right (by linarith [hεdle]) hμ'nn
            linarith [hd1, hd2, hmu2ge]
        unfold Outcome
        refine Or.inr ⟨r, p, Apr ∩ upperSubBox810 δ a p, fun x => x - a,
          ?_, ?_, ?_, le_refl r, hsize_out, Or.inl ⟨?_, m, hnice, hm, hlarge, fun {_} => ⟨ρ, hEq, hreg, hcardΓ, hρ, hρ1, hfloorρ⟩⟩⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
          have hxP := upper_subset_subBox810 hlo_le a hxU
          unfold subBox810 at hxP
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxP
          have hxy : x - a = y := by linear_combination -hyx
          show x - a ∈ box261 p
          rw [hxy]
          exact hy
        · exact freiman2_sub_const810 _
        · rw [← hμdef]
          have hdens_out : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
                / ((box261 p).card : ℝ) = dens_810 δ Apr a p := by
            unfold dens_810 density261
            rw [card_box261, card_subBox810]
          rw [hdens_out]
          exact hμdens_ge
      · -- many progressions: niceness (4) fails
        push Not at hnice4
        obtain ⟨w, hw, hlt⟩ := hnice4
        obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
        have hzApr : z ∈ Apr := (Finset.mem_inter.mp hz).1
        have hRimg : rPlus262 ((Apr ∩ upperSubBox810 δ a p).image
              (fun x => x - a)) (w + w)
            = rPlus262 (Apr ∩ upperSubBox810 δ a p) (z + z) := by
          have hφeq : (fun x : Fin r → ℤ => x - a) = (fun x => x + (-a)) := by
            funext x i
            simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
          have hz2 : z - a = z + (-a) := by
            funext i
            simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
          rw [← hzw, hφeq, hz2]
          exact rPlus_image_add_const810 (Apr ∩ upperSubBox810 δ a p) (-a) z
        have hRle : (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image
              (fun x => x - a)) (w + w) : ℝ) ≤ (4 / ε) * avgR810 A := by
          calc (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                (w + w) : ℝ)
              = (rPlus262 (Apr ∩ upperSubBox810 δ a p) (z + z) : ℝ) := by
                rw [hRimg]
            _ ≤ (rPlus262 Apr (z + z) : ℝ) := by
                exact_mod_cast rPlus_mono810 Finset.inter_subset_left _
            _ ≤ (rPlus262 A (z + z) : ℝ) := by
                exact_mod_cast rPlus_mono810 (prune810_subset810 A ε) _
            _ ≤ (4 / ε) * avgR810 A := prune_spec810 hzApr
        have hlt' : (dens_810 δ Apr a p / 4)
              * (((Apr ∩ upperSubBox810 δ a p).card : ℝ))
            < (4 / ε) * avgR810 A := by
          have h1 := lt_of_lt_of_le hlt hRle
          rwa [hdens_image, himage_card] at h1
        have hSumge : (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
              * (((Apr ∩ upperSubBox810 δ a p).card : ℝ))
            ≤ ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := by
          have hAposR : (0 : ℝ) < (A.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hAne
          have h1 := mul_lt_mul_of_pos_right hlt' hAposR
          have h2 := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < ε / 4 by linarith)
          have hRHS : ((4 / ε) * avgR810 A) * (A.card : ℝ) * (ε / 4)
              = ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := by
            rw [sum_rPlus_eq_avg810 hAne]
            field_simp
          have hLHS : ((dens_810 δ Apr a p / 4)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)))
                * (A.card : ℝ) * (ε / 4)
              = (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by ring
          rw [hRHS, hLHS] at h2
          exact le_of_lt h2
        have hSumge2 : (r : ℝ) ^ (-(Cp * (r : ℝ))) * μ * (A.card : ℝ) ^ 2
            ≤ (midCount261 A : ℝ) := by
          rw [midCount_eq_sum_rPlus810, rpow_neg_mul_eq_pow810]
          have hd1 : μ / 2 ≤ dens_810 δ Apr a p := by
            have h := mul_le_mul_of_nonneg_right
              (show (1 / 2 : ℝ) ≤ 1 - 5 * ε by linarith) hμnn
            have h2 : (1 / 2) * μ ≤ dens_810 δ Apr a p :=
              le_trans h hμdens_ge
            linarith
          have hstep1 : ((r : ℝ) ^ (-Cp)) ^ r
              ≤ (ε / 64) * (ε / (4 * (R : ℝ))) ^ r := by
            calc ((r : ℝ) ^ (-Cp)) ^ r
                ≤ ((ε / 64) * (ε / (4 * (R : ℝ)))) ^ r :=
                  pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrprog r
              _ = (ε / 64) ^ r * (ε / (4 * (R : ℝ))) ^ r := mul_pow _ _ _
              _ ≤ (ε / 64) * (ε / (4 * (R : ℝ))) ^ r :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_self810 (by linarith) (by linarith [hε1]) (by omega))
                    (by positivity)
          have hdn : (0 : ℝ) ≤ dens_810 δ Apr a p :=
            le_trans (mul_nonneg (by linarith) hmu1nn) hdens_ge
          have hstep2 : (ε / 64) * (ε / (4 * (R : ℝ))) ^ r * μ
                * (A.card : ℝ) ^ 2
              ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by
            have hprod : (ε / 16) * (μ / 2) * (A.card : ℝ)
                  * ((1 / 2) * (ε / (4 * (R : ℝ))) ^ r * (A.card : ℝ))
                ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                  * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by
              apply mul_le_mul _ hApre_size _ _
              · have h := mul_le_mul_of_nonneg_left hd1
                  (show (0 : ℝ) ≤ ε / 16 by linarith)
                exact mul_le_mul_of_nonneg_right h hAcardnn
              · positivity
              · exact mul_nonneg (mul_nonneg (by linarith) hdn) hAcardnn
            have heq : (ε / 16) * (μ / 2) * (A.card : ℝ)
                  * ((1 / 2) * (ε / (4 * (R : ℝ))) ^ r * (A.card : ℝ))
                = (ε / 64) * (ε / (4 * (R : ℝ))) ^ r * μ
                  * (A.card : ℝ) ^ 2 := by ring
            rwa [heq] at hprod
          calc ((r : ℝ) ^ (-Cp)) ^ r * μ * (A.card : ℝ) ^ 2
              = (((r : ℝ) ^ (-Cp)) ^ r) * (μ * (A.card : ℝ) ^ 2) := by ring
            _ ≤ ((ε / 64) * (ε / (4 * (R : ℝ))) ^ r) * (μ * (A.card : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hstep1
                  (mul_nonneg hμnn (by positivity))
            _ = (ε / 64) * (ε / (4 * (R : ℝ))) ^ r * μ * (A.card : ℝ) ^ 2 := by
                ring
            _ ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                  * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := hstep2
            _ ≤ ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := hSumge
        unfold Outcome
        refine Or.inl ?_
        rw [← hμdef]
        exact hSumge2

open Erdos787Analytic.Sub338PrimeStrong Erdos787Analytic.Sub324PrimeSmall

/-- The existing strong-coordinate cutoff already implies the new scale test. -/
theorem scale_at_strong {R N : ℕ} (hR : 1 ≤ R)
    (hlarge : T271Strong273 R ≤ delta269 R * (N:ℝ)) :
    6 ≤ (delta269 R)^2 * (N:ℝ) := by
  have hT : 16384 * ((R:ℝ) + 1) ≤ T271Strong273 R := by
    unfold T271Strong273
    have hsum := Finset.sum_le_sum (s := Finset.range (R+1))
      (f := fun _ => (16384:ℝ)) (g := fun i => X0S273 i + 1)
      (fun i _ => by linarith [X0S273_ge_16384273 i])
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
  have hR' : (1:ℝ) ≤ (R:ℝ) := by exact_mod_cast hR
  have hδ : 6 ≤ delta269 R * (16384 * ((R:ℝ) + 1)) := by
    unfold delta269
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < 2 * (R:ℝ))]
    linarith
  rw [sq, mul_assoc]
  exact hδ.trans (mul_le_mul_of_nonneg_left (hT.trans hlarge) (by unfold delta269; positivity))

/-- Direct reduced call for the r' ≥ 2 branch. -/
theorem reduced_at_strong {R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr : 2 ≤ r) (hrR : r ≤ R) (hA : A ⊆ box261 Ns)
    (hlarge : ∀ i, T271Strong273 R ≤ delta269 R * (Ns i:ℝ)) :
    Outcome Ns A (1/512) (delta269 R) (Cp272_512 R r) (Cs272_512 R r) := by
  have hp := exists_primeSupply810_threshold_strong273 r (delta269 R) Ns
    (fun i => (Erdos787Analytic.Sub343D12Uncond.X0S273_le_T271Strong273_274 hrR).trans (hlarge i))
  have hR : (2:ℝ) ≤ (R:ℝ) := by exact_mod_cast hr.trans hrR
  have hd : delta269 R ≤ 1 / 40 := by
    unfold delta269
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * (R:ℝ))]
    linarith
  exact adjusted810 (r := r) (R := R) (ε := 1/512)
    hr hrR hA (by norm_num) (by norm_num) hp
    (fun i => scale_at_strong (R := R) (N := Ns i) (by omega) (hlarge i))
    (fun _ _ hp3 => Erdos787Analytic.Sub379Capstone9.hAlign270_bounded_proved
      (by positivity) hd hp3)

#print axioms reduced_at_strong

/-! Sub383 geometry uses no old-scale density clause. -/
theorem hinjMod_of_isNice403 {r : ℕ} {N m : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} (hNice : IsNiceAt δ N A₀ m) :
    Set.InjOn (modMap262 N) ↑A₀ := by
  unfold IsNiceAt at hNice
  obtain ⟨hprime, _, hAbox, _, _, _⟩ := hNice
  intro x hx y hy hxy
  have hxA : x ∈ A₀ := Finset.mem_coe.mp hx
  have hyA : y ∈ A₀ := Finset.mem_coe.mp hy
  funext i
  have hxi := (mem_box261 N x).mp (hAbox hxA) i
  have hyi := (mem_box261 N y).mp (hAbox hyA) i
  have hx1 := hxi.1
  have hx2 := hxi.2
  have hy1 := hyi.1
  have hy2 := hyi.2
  have hmod : x i ≡ y i [ZMOD ((N i : ℕ) : ℤ)] := by
    have hi := congrFun hxy i
    simp only [modMap262] at hi
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hi
  have hNi : 0 < N i := (hprime i).1.pos
  have habs : |x i - y i| < ((N i : ℕ) : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  exact eq_of_modEq_of_abs_lt262 hNi hmod habs

/-- Clause (9): card of the image under `modMap262 N` equals
`|A₀|`, from clause (6). -/
theorem cardIm_of_isNice403 {r : ℕ} {N m : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} (hNice : IsNiceAt δ N A₀ m) :
    (A₀.image (modMap262 N)).card = A₀.card :=
  Finset.card_image_of_injOn (hinjMod_of_isNice403 hNice)
theorem exists_delta403 {r : ℕ} {N m : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hNice : IsNiceAt δ N A₀ m) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N := by
  unfold IsNiceAt at hNice
  obtain ⟨_, _, hAbox, hupper, _, _⟩ := hNice
  refine ⟨δ, hδ0, hδle, adjusted_safe_margin274 hm'le hδ0.le hlarge3, ?_⟩
  intro x hx
  rw [mem_upperBox262]
  have hxbox := (mem_box261 N x).mp (hAbox hx)
  refine ⟨hxbox, fun i => ?_⟩
  have hup := hupper x hx i
  have hnn : (0 : ℝ) ≤ δ * (N i : ℝ) :=
    mul_nonneg hδ0.le (Nat.cast_nonneg _)
  linarith
theorem hRmid_of_isNice403 {r : ℕ} {N m : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    (hδ0 : 0 < δ) (hNice : IsNiceAt δ N A₀ m) :
    ∀ z ∈ A₀, z ∈ midBox265 δ N →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z) := by
  classical
  have hinjMod : Set.InjOn (modMap262 N) ↑A₀ :=
    hinjMod_of_isNice403 hNice
  have hφadd : ∀ a b, modMap262 N (a + b)
      = modMap262 N a + modMap262 N b :=
    fun a b => modMap_add264 a b
  unfold IsNiceAt at hNice
  obtain ⟨hprime, _, hAbox, hupper, _, _⟩ := hNice
  intro z hzA hzM
  have hlocal : ∀ {a b : Fin r → ℤ}, a ∈ A₀ → b ∈ A₀ →
      modMap262 N a + modMap262 N b = modMap262 N z + modMap262 N z →
      a + b = z + z := by
    intro a b ha hb hsum
    funext i
    have hi := congrFun hsum i
    simp only [modMap262, Pi.add_apply] at hi
    have hcast : (((a i + b i : ℤ)) : ZMod (N i))
        = (((z i + z i : ℤ)) : ZMod (N i)) := by
      push_cast
      exact hi
    have hmod : a i + b i ≡ 2 * z i [ZMOD ((N i : ℕ) : ℤ)] := by
      rw [show (2 : ℤ) * z i = z i + z i by ring]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast
    have haBox := (mem_box261 N a).mp (hAbox ha) i
    have hbBox := (mem_box261 N b).mp (hAbox hb) i
    have hzmid := mem_midBox265.mp hzM i
    have hNiZ : (0 : ℤ) < ((N i : ℕ) : ℤ) := by
      exact_mod_cast (hprime i).1.pos
    have hzlt : (((N i : ℕ) : ℤ) : ℝ) / 2 < (z i : ℝ) := by
      have hle : (N i : ℝ) / 2 ≤ (z i : ℝ) := hzmid.1
      have hne : (N i : ℝ) / 2 ≠ (z i : ℝ) := by
        intro heq
        obtain ⟨k, hk⟩ := (hprime i).1.odd_of_ne_two (hprime i).2
        have hcastE : ((N i : ℕ) : ℤ) = 2 * z i := by
          have hR : (((N i : ℕ) : ℤ) : ℝ) = (((2 * z i : ℤ)) : ℝ) := by
            push_cast
            linarith [heq]
          exact_mod_cast hR
        have hkZ : ((N i : ℕ) : ℤ) = 2 * ((k : ℕ) : ℤ) + 1 := by
          exact_mod_cast hk
        omega
      have hlt := lt_of_le_of_ne hle hne
      simpa using hlt
    have heqi := modEq_add_eq_of_mid262 (N := ((N i : ℕ) : ℤ))
      (δ := δ) (x := a i) (y := b i) (z := z i) hNiZ hδ0
      (by push_cast; exact hupper a ha i)
      (by exact_mod_cast haBox.2)
      (by push_cast; exact hupper b hb i)
      (by exact_mod_cast hbBox.2)
      hzlt
      (by push_cast; exact hzmid.2)
      hmod
    simp only [Pi.add_apply]
    omega
  unfold rPlus262
  have hbij : ((A₀ ×ˢ A₀).filter (fun p : (Fin r → ℤ) × (Fin r → ℤ) =>
        p.1 + p.2 = z + z)).card
      = (((A₀.image (modMap262 N)) ×ˢ (A₀.image (modMap262 N))).filter
        (fun p : (∀ i, ZMod (N i)) × (∀ i, ZMod (N i)) =>
          p.1 + p.2 = modMap262 N z + modMap262 N z)).card := by
    apply Finset.card_bij (fun p _ => (modMap262 N p.1, modMap262 N p.2))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨Finset.mem_image.mpr ⟨p.1, hp.1.1, rfl⟩,
        Finset.mem_image.mpr ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
      rw [← hφadd, hp.2, hφadd]
    · intro p hp q hq hpq
      rw [Finset.mem_filter, Finset.mem_product] at hp hq
      have h1 : modMap262 N p.1 = modMap262 N q.1 :=
        congrArg Prod.fst hpq
      have h2 : modMap262 N p.2 = modMap262 N q.2 :=
        congrArg Prod.snd hpq
      exact Prod.ext
        (hinjMod (Finset.mem_coe.mpr hp.1.1) (Finset.mem_coe.mpr hq.1.1) h1)
        (hinjMod (Finset.mem_coe.mpr hp.1.2) (Finset.mem_coe.mpr hq.1.2) h2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hp.1.1
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hp.1.2
      have hsum : modMap262 N a + modMap262 N b
          = modMap262 N z + modMap262 N z := by
        have h := hp.2
        rw [← haeq, ← hbeq] at h
        exact h
      refine ⟨(a, b), ?_, Prod.ext haeq hbeq⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb⟩, hlocal ha hb hsum⟩
  exact hbij.symm

/-- All ten clauses at the same cube, with no post-selection density assumption. -/
theorem repair {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    [∀ i, NeZero (N i)] (hδ0 : 0 < δ) (hδle : δ ≤ 1/2)
    (h : AdjustedNice δ N A₀) :
    ∃ (m' : Fin r → ℕ) (ρ : ℝ), (∀ i, m' i ≤ shrunkM265 δ N i) ∧
      (∀ i, 3 ≤ δ * (N i : ℝ)) ∧
      doubledCube263 N m' = bohrSet (gamma265 N) ρ ∧
      IsRegularBohr (gamma265 N) ρ ∧ (gamma265 N).card = r ∧ 0 < ρ ∧ ρ ≤ 1 ∧ δ / 12 < ρ ∧
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
        0 < δ' ∧ δ' ≤ 1 / 2 ∧
        (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
        A₀ ⊆ upperBox262 δ' N ∧
        Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
        Set.InjOn (modMap262 N) ↑A₀ ∧
        (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
        (∀ z ∈ A₀, z ∈ M →
          rPlus262 (A₀.image (modMap262 N))
              (modMap262 N z + modMap262 N z)
            = rPlus262 A₀ (z + z)) ∧
        (A₀.image (modMap262 N)).card = A₀.card ∧
        density261 A₀ (box261 N) / 2
          ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
              if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
            / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨m, hn, hm, hlarge, hreg⟩ := h
  obtain ⟨ρ, heq, hr, hc, hpos, hle, hfloor⟩ := hreg
  obtain ⟨δ', h1, h2, h3, h4⟩ := exists_delta403 hδ0 hδle hlarge hm hn
  refine ⟨m, ρ, hm, hlarge, heq, hr, hc, hpos, hle, hfloor, paperV265 δ N, midBox265 δ N, δ',
    h1, h2, h3, h4,
    Erdos787Analytic.Sub383Repair278.hinjCube_of_bounds283
      (fun i => (hn.1 i).1.pos) hδ0.le hδle hm,
    hinjMod_of_isNice403 hn,
    Erdos787Analytic.Sub349Ex73Adj.hvmid_at_adjusted275 hm hδ0.le hlarge,
    hRmid_of_isNice403 hδ0 hn, cardIm_of_isNice403 hn, ?_⟩
  rw [div_eq_mul_inv _ (((cubeBox263 m).card : ℝ) ^ 2), sq, mul_inv, mul_comm _ (_ * _)]
  exact hn.2.2.2.2.1

#print axioms repair

#print axioms adjusted810
end Erdos787Analytic.Sub404Adjusted403
