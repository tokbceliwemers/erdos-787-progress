import Erdos787Analytic.BohrSets

/-!
# Covering bound for Bohr sets

This module proves the covering bound `|Bohr(Γ, 2ρ)| ≤ 10^d |Bohr(Γ, ρ)|`
for `0 < ρ ≤ 1`, by the arc-partition method: the elements of
`Bohr(Γ, 2ρ)` have character arguments in `[-πρ, πρ]`, so their
`argBin` values (with `M = ⌈2π/ρ⌉₊` bins) lie in at most `10` allowed
bin indices per character; within each fibre, translation by a fixed
element injects into `Bohr(Γ, ρ)`.  This is the "dimension" bound
`µ(B_{2ρ}) ≤ C^d µ(B_ρ)` used in Bourgain's proof of the existence of
regular dilates (Beker Lemma B.10); that covering argument itself is
not formalized here.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- For a unit complex number, `|arg z| ≤ (π/2) ‖z - 1‖` (Jordan's
inequality applied to `‖exp (tI) - 1‖ = 2|sin (t/2)|`). -/
theorem abs_arg_le {z : ℂ} (hz : ‖z‖ = 1) :
    |Complex.arg z| ≤ (Real.pi / 2) * ‖z - 1‖ := by
  have hzeq : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    simpa using h.symm
  have hnormsq : ‖z - 1‖ ^ 2 = 2 - 2 * Real.cos (Complex.arg z) := by
    nth_rewrite 1 [hzeq]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.cos_sq_add_sin_sq (Complex.arg z)
  have hnorm : ‖z - 1‖ = 2 * |Real.sin (Complex.arg z / 2)| := by
    have h1 : ‖z - 1‖ ^ 2 = (2 * |Real.sin (Complex.arg z / 2)|) ^ 2 := by
      rw [hnormsq, mul_pow, sq_abs, Real.sin_sq_eq_half_sub]
      ring_nf
    calc ‖z - 1‖ = Real.sqrt (‖z - 1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt ((2 * |Real.sin (Complex.arg z / 2)|) ^ 2) := by rw [h1]
      _ = 2 * |Real.sin (Complex.arg z / 2)| :=
          Real.sqrt_sq (by positivity)
  have hargpi : |Complex.arg z| ≤ Real.pi := by
    rw [abs_le]
    constructor
    · have h := Complex.neg_pi_lt_arg z
      linarith
    · exact Complex.arg_le_pi z
  have hsin : (2 / Real.pi) * |Complex.arg z / 2| ≤
      |Real.sin (Complex.arg z / 2)| := by
    have h1 : (2 / Real.pi) * |Complex.arg z / 2| ≤
        Real.sin |Complex.arg z / 2| := by
      refine Real.mul_le_sin (abs_nonneg _) ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      linarith [hargpi, hpi]
    rwa [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (show |Complex.arg z / 2| ≤ Real.pi by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      linarith [hargpi, hpi])] at h1
  have h2 : (2 / Real.pi) * |Complex.arg z| ≤ ‖z - 1‖ := by
    rw [hnorm]
    have h3 := mul_le_mul_of_nonneg_left hsin (show (0 : ℝ) ≤ 2 by norm_num)
    have h4 : (2 : ℝ) * ((2 / Real.pi) * |Complex.arg z / 2|) =
        (2 / Real.pi) * |Complex.arg z| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith [h3, h4]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h5 : 2 * |Complex.arg z| ≤ Real.pi * ‖z - 1‖ := by
    have h3 := mul_le_mul_of_nonneg_right h2 hpi.le
    have h6 : (2 / Real.pi) * |Complex.arg z| * Real.pi = 2 * |Complex.arg z| := by
      field_simp
    rw [h6] at h3
    linarith [h3]
  calc |Complex.arg z| = (2 * |Complex.arg z|) / 2 := by ring
    _ ≤ (Real.pi * ‖z - 1‖) / 2 := by linarith [h5]
    _ = (Real.pi / 2) * ‖z - 1‖ := by ring

/-- Covering bound: `|Bohr(Γ, 2ρ)| ≤ 10^d |Bohr(Γ, ρ)|` for
`0 < ρ ≤ 1`, where `d = Γ.card`. -/
theorem card_bohrSet_two_mul_le {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ((bohrSet Γ (2 * ρ)).card : ℝ) ≤
      (10 : ℝ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ) := by
  classical
  set M : ℕ := ⌈2 * Real.pi / ρ⌉₊ with hMdef
  have hMposR : (0 : ℝ) < (M : ℝ) := by
    have h : (0 : ℝ) < 2 * Real.pi / ρ := by positivity
    exact_mod_cast Nat.ceil_pos.mpr h
  have hM1 : 1 ≤ M := by exact_mod_cast hMposR
  have hMge : 2 * Real.pi / ρ ≤ (M : ℝ) := Nat.le_ceil _
  have hMlt : (M : ℝ) < 2 * Real.pi / ρ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hπ : Real.pi < 4 := Real.pi_lt_four
  -- The allowed bin indices for elements of `Bohr(Γ, 2ρ)`.
  set L : ℕ := ⌊(M : ℝ) * (1 - ρ) / 2⌋₊ with hLdef
  set U : ℕ := min (M - 1) ⌊(M : ℝ) * (1 + ρ) / 2⌋₊ with hUdef
  set A : Finset ℕ := Finset.Icc L U with hAdef
  have hMρ : (M : ℝ) * ρ < 2 * Real.pi + ρ := by
    have h := mul_lt_mul_of_pos_right hMlt hρ0
    have heq : (2 * Real.pi / ρ + 1) * ρ = 2 * Real.pi + ρ := by
      rw [add_mul, div_mul_cancel₀ _ hρ0.ne', one_mul]
    linarith [h, heq]
  have hLU : L ≤ U := by
    have h1 : L ≤ M - 1 := by
      have h2 : ((L : ℝ)) ≤ (M : ℝ) * (1 - ρ) / 2 :=
        Nat.floor_le (by positivity)
      have h3 : (M : ℝ) * (1 - ρ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hM1, Nat.cast_one]
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by
          have h4 : (2 : ℝ) ≤ 2 * Real.pi / ρ := by
            rw [le_div_iff₀ hρ0]
            nlinarith [Real.pi_gt_three, hρ1, hρ0]
          linarith [hMge, h4]
        nlinarith [hM2, hρ0]
      have h4 : (L : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := le_trans h2 h3
      exact_mod_cast h4
    have h2 : L ≤ ⌊(M : ℝ) * (1 + ρ) / 2⌋₊ := by
      apply Nat.floor_mono
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      nlinarith [hMnn, hρ0]
    exact Nat.le_min.mpr ⟨h1, h2⟩
  have hAcard : A.card ≤ 10 := by
    have hcard : A.card = U + 1 - L := by
      rw [hAdef, Nat.card_Icc]
    have hUle : ((U : ℝ)) ≤ (M : ℝ) * (1 + ρ) / 2 := by
      have h1 : U ≤ ⌊(M : ℝ) * (1 + ρ) / 2⌋₊ := Nat.min_le_right _ _
      have h1R : ((U : ℝ)) ≤ ((⌊(M : ℝ) * (1 + ρ) / 2⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast h1
      exact le_trans h1R (Nat.floor_le (by positivity))
    have hLge : (M : ℝ) * (1 - ρ) / 2 - 1 < (L : ℝ) := by
      have h := Nat.lt_floor_add_one ((M : ℝ) * (1 - ρ) / 2)
      have hcast : ((⌊(M : ℝ) * (1 - ρ) / 2⌋₊ : ℕ) : ℝ) = (L : ℝ) := by rw [hLdef]
      linarith [h, hcast]
    have hcast : ((A.card : ℝ)) = (U : ℝ) + 1 - (L : ℝ) := by
      rw [hcard]
      have h : L ≤ U + 1 := by omega
      rw [Nat.cast_sub h]
      push_cast
      ring
    have hlt : (A.card : ℝ) < 11 := by
      rw [hcast]
      nlinarith [hUle, hLge, hMρ, hπ, hρ1]
    have : A.card < 11 := by exact_mod_cast hlt
    omega
  -- The bin map.
  set Φ : G → (Γ → Fin M) := fun x γ =>
    ⟨argBin M (γ.1 x), argBin_lt hM1 _⟩ with hΦdef
  have hbin_mem : ∀ x ∈ bohrSet Γ (2 * ρ), ∀ γ ∈ Γ,
      argBin M (γ x) ∈ A := by
    intro x hx γ hγ
    have hxγ : ‖γ x - 1‖ ≤ 2 * ρ := mem_bohrSet.mp hx γ hγ
    have harg : |Complex.arg (γ x)| ≤ Real.pi * ρ := by
      have h := abs_arg_le (z := γ x) (AddChar.norm_apply γ x)
      have h2 : (Real.pi / 2) * ‖γ x - 1‖ ≤ Real.pi * ρ := by
        have h3 := mul_le_mul_of_nonneg_left hxγ
          (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
        have heq : (Real.pi / 2) * (2 * ρ) = Real.pi * ρ := by ring
        linarith [h3, heq]
      exact le_trans h h2
    set t : ℝ := (M : ℝ) / (2 * Real.pi) * (Complex.arg (γ x) + Real.pi) with htdef
    have htlo : (M : ℝ) * (1 - ρ) / 2 ≤ t := by
      have h1 : -Real.pi * ρ ≤ Complex.arg (γ x) := by
        have := neg_le_of_abs_le harg
        linarith [this]
      have h2 : (M : ℝ) * (1 - ρ) / 2 =
          (M : ℝ) / (2 * Real.pi) * (Real.pi * (1 - ρ)) := by
        field_simp
      rw [htdef, h2]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
      linarith [h1]
    have hthi : t ≤ (M : ℝ) * (1 + ρ) / 2 := by
      have h1 : Complex.arg (γ x) ≤ Real.pi * ρ := le_of_abs_le harg
      have h2 : (M : ℝ) * (1 + ρ) / 2 =
          (M : ℝ) / (2 * Real.pi) * (Real.pi * (1 + ρ)) := by
        field_simp
      rw [htdef, h2]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
      linarith [h1]
    have hk1 : L ≤ argBin M (γ x) := by
      have h1 : L ≤ M - 1 := by
        have h2 : ((L : ℝ)) ≤ (M : ℝ) * (1 - ρ) / 2 :=
          Nat.floor_le (by positivity)
        have h3 : (M : ℝ) * (1 - ρ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hM1, Nat.cast_one]
          have hM2 : (2 : ℝ) ≤ (M : ℝ) := by
            have h4 : (2 : ℝ) ≤ 2 * Real.pi / ρ := by
              rw [le_div_iff₀ hρ0]
              nlinarith [Real.pi_gt_three, hρ1, hρ0]
            linarith [hMge, h4]
          nlinarith [hM2, hρ0]
        have h4 : (L : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := le_trans h2 h3
        exact_mod_cast h4
      have h2 : L ≤ ⌊t⌋₊ :=
        Nat.le_floor (le_trans (Nat.floor_le (by
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (by linarith [hρ1])) (by norm_num))) htlo)
      have h3 : argBin M (γ x) = min (M - 1) ⌊t⌋₊ := rfl
      rw [h3]
      exact Nat.le_min.mpr ⟨h1, h2⟩
    have hk2 : argBin M (γ x) ≤ U := by
      have h1 : argBin M (γ x) ≤ M - 1 := Nat.min_le_left _ _
      have h2 : argBin M (γ x) ≤ ⌊(M : ℝ) * (1 + ρ) / 2⌋₊ := by
        have h3 : argBin M (γ x) ≤ ⌊t⌋₊ := Nat.min_le_right _ _
        exact le_trans h3 (Nat.floor_mono hthi)
      exact Nat.le_min.mpr ⟨h1, h2⟩
    rw [hAdef, Finset.mem_Icc]
    exact ⟨hk1, hk2⟩
  -- Count the image of `Bohr(Γ, 2ρ)` under `Φ`.
  have hImcard : (((bohrSet Γ (2 * ρ)).image Φ).card : ℝ) ≤
      (10 : ℝ) ^ Γ.card := by
    have hsub : (bohrSet Γ (2 * ρ)).image Φ ⊆
        Fintype.piFinset (fun γ : Γ =>
          Finset.univ.filter (fun j : Fin M => j.val ∈ A)) := by
      intro c hc
      obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hc
      rw [Fintype.mem_piFinset]
      intro γ
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hbin_mem x hxB γ.1 γ.2⟩
    have hcardle : ((bohrSet Γ (2 * ρ)).image Φ).card ≤
        (Fintype.piFinset (fun γ : Γ =>
          Finset.univ.filter (fun j : Fin M => j.val ∈ A))).card :=
      Finset.card_le_card hsub
    have hfiltercard : ∀ γ : Γ,
        (Finset.univ.filter (fun j : Fin M => j.val ∈ A)).card = A.card := by
      intro γ
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        exact (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ hij
        exact Fin.ext hij
      · intro k hk
        have hkM : k < M := by
          have hkU : k ≤ U := (Finset.mem_Icc.mp hk).2
          have hUle : U ≤ M - 1 := Nat.min_le_left _ _
          omega
        exact ⟨⟨k, hkM⟩, by simp [hk], rfl⟩
    have hpicard : (Fintype.piFinset (fun γ : Γ =>
          Finset.univ.filter (fun j : Fin M => j.val ∈ A))).card =
        A.card ^ Γ.card := by
      rw [Fintype.card_piFinset]
      rw [Finset.prod_congr rfl (fun γ _ => hfiltercard γ)]
      simp
    have hnat : ((bohrSet Γ (2 * ρ)).image Φ).card ≤ 10 ^ Γ.card := by
      refine le_trans hcardle ?_
      rw [hpicard]
      exact Nat.pow_le_pow_left hAcard _
    have hcast : (((bohrSet Γ (2 * ρ)).image Φ).card : ℝ) ≤
        ((10 ^ Γ.card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  -- Bound each fibre by `|Bohr(Γ, ρ)|`.
  have hfiber : ∀ c ∈ (bohrSet Γ (2 * ρ)).image Φ,
      ((bohrSet Γ (2 * ρ)).filter (fun x => Φ x = c)).card ≤
        (bohrSet Γ ρ).card := by
    intro c hc
    obtain ⟨x0, hx0B, hx0Φ⟩ := Finset.mem_image.mp hc
    refine Finset.card_le_card_of_injOn (fun x => x - x0) ?_ ?_
    · intro x hx
      have hxΦ : Φ x = c := (Finset.mem_filter.mp hx).2
      show x - x0 ∈ bohrSet Γ ρ
      rw [mem_bohrSet]
      intro γ hγ
      have hbin : argBin M (γ x) = argBin M (γ x0) := by
        have h1 : Φ x ⟨γ, hγ⟩ = Φ x0 ⟨γ, hγ⟩ := by rw [hxΦ, hx0Φ]
        exact congrArg Fin.val h1
      have hnorm : ‖γ (x - x0) - 1‖ = ‖γ x - γ x0‖ := by
        have hne : γ x0 ≠ 0 :=
          norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
        have heq : γ (x - x0) - 1 = (γ x - γ x0) / γ x0 := by
          rw [AddChar.map_sub_eq_div]
          field_simp
        rw [heq, norm_div, AddChar.norm_apply, div_one]
      rw [hnorm]
      have hle1 : ‖γ x - γ x0‖ ≤
          |Complex.arg (γ x) - Complex.arg (γ x0)| :=
        norm_sub_le_abs_arg_sub (AddChar.norm_apply γ x) (AddChar.norm_apply γ x0)
      have hle2 : |Complex.arg (γ x) - Complex.arg (γ x0)| ≤
          2 * Real.pi / (M : ℝ) :=
        abs_arg_sub_le_of_argBin_eq hM1 hbin
      have hle3 : 2 * Real.pi / (M : ℝ) ≤ ρ := by
        rw [div_le_iff₀ hMposR]
        have h := (div_le_iff₀ hρ0).mp hMge
        linarith [h]
      exact le_trans hle1 (le_trans hle2 hle3)
    · intro a _ b _ hab
      have h := congrArg (· + x0) hab
      simpa using h
  -- Sum over fibres.
  have hnat : (bohrSet Γ (2 * ρ)).card ≤
      10 ^ Γ.card * (bohrSet Γ ρ).card := by
    calc (bohrSet Γ (2 * ρ)).card
        = ∑ c ∈ (bohrSet Γ (2 * ρ)).image Φ,
          ((bohrSet Γ (2 * ρ)).filter (fun x => Φ x = c)).card :=
          Finset.card_eq_sum_card_image Φ _
      _ ≤ ∑ _c ∈ (bohrSet Γ (2 * ρ)).image Φ, (bohrSet Γ ρ).card :=
          Finset.sum_le_sum hfiber
      _ = ((bohrSet Γ (2 * ρ)).image Φ).card * (bohrSet Γ ρ).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 10 ^ Γ.card * (bohrSet Γ ρ).card := by
          refine Nat.mul_le_mul_right _ ?_
          have hImnat : ((bohrSet Γ (2 * ρ)).image Φ).card ≤ 10 ^ Γ.card := by
            have h := hImcard
            have hcast : (((bohrSet Γ (2 * ρ)).image Φ).card : ℝ) ≤
                ((10 ^ Γ.card : ℕ) : ℝ) := by
              push_cast
              push_cast at h
              exact h
            exact_mod_cast hcast
          exact hImnat
  have hcast : ((bohrSet Γ (2 * ρ)).card : ℝ) ≤
      ((10 ^ Γ.card * (bohrSet Γ ρ).card : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- One-sided (upper) regularity of a Bohr set: dilating the width by
`1 + δ` with `δ ≤ 1 / (100d)` grows the size by at most `1 + 100δd`. -/
def IsUpperRegularBohr (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / (100 * (Γ.card : ℝ)) →
    ((bohrSet Γ ((1 + δ) * ρ)).card : ℝ) ≤
      (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ)

/-- Ratio maximizer: some width `ρ' ∈ [ρ/2, ρ]` maximizes
`|Bohr(Γ, t)| / t^d` over `t ∈ [ρ/2, ρ]`.  The temperature function
`t ↦ |Bohr(Γ, t)| / t^d` is maximized at a threshold width
`max_γ ‖γx - 1‖` (or at `ρ/2`), since between consecutive thresholds
the numerator is constant and the denominator increases. -/
theorem exists_bohrSet_ratio_max {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
      ∀ t : ℝ, ρ / 2 ≤ t → t ≤ ρ →
        ((bohrSet Γ t).card : ℝ) / t ^ Γ.card ≤
          ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card := by
  classical
  rcases Γ.eq_empty_or_nonempty with hΓempty | hΓne
  · subst hΓempty
    refine ⟨ρ / 2, le_refl _, by linarith [hρ0], ?_⟩
    intro t _ _
    have hB : ∀ s : ℝ, bohrSet (∅ : Finset (AddChar G ℂ)) s = Finset.univ := by
      intro s
      ext x
      simp [mem_bohrSet]
    rw [hB t, hB (ρ / 2)]
    simp
  · set a : G → ℝ := fun x => Γ.sup' hΓne (fun γ => ‖γ x - 1‖) with hadef
    have ha_mem : ∀ x t, x ∈ bohrSet Γ t ↔ a x ≤ t := by
      intro x t
      simp only [hadef, mem_bohrSet, Finset.sup'_le_iff]
    set C : Finset ℝ := insert (ρ / 2)
      ((Finset.univ.image a).filter (fun t => ρ / 2 ≤ t ∧ t ≤ ρ)) with hCdef
    have hCne : C.Nonempty :=
      ⟨ρ / 2, by rw [hCdef]; exact Finset.mem_insert_self _ _⟩
    obtain ⟨ρ', hρ'C, hmax⟩ := Finset.exists_max_image C
      (fun t => ((bohrSet Γ t).card : ℝ) / t ^ Γ.card) hCne
    have hρ'bounds : ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ := by
      rw [hCdef, Finset.mem_insert] at hρ'C
      rcases hρ'C with rfl | hρ'f
      · exact ⟨le_refl _, by linarith [hρ0]⟩
      · exact (Finset.mem_filter.mp hρ'f).2
    refine ⟨ρ', hρ'bounds.1, hρ'bounds.2, ?_⟩
    intro t ht1 ht2
    have hcard_eq : ∀ u0 : ℝ, ρ / 2 ≤ u0 → u0 ≤ t →
        (∀ x, a x ≤ t → a x ≤ u0) →
        ((bohrSet Γ t).card : ℝ) = ((bohrSet Γ u0).card : ℝ) := by
      intro u0 _ hu2 hle
      have hBeq : bohrSet Γ t = bohrSet Γ u0 := by
        ext x
        rw [ha_mem x t, ha_mem x u0]
        constructor
        · intro hx
          exact hle x hx
        · intro hx
          linarith [hx, hu2]
      rw [hBeq]
    set S_t : Finset ℝ := (Finset.univ.image a).filter
      (fun u => ρ / 2 ≤ u ∧ u ≤ t) with hStdef
    rcases S_t.eq_empty_or_nonempty with hStempty | hStne
    · have hle : ∀ x, a x ≤ t → a x ≤ ρ / 2 := by
        intro x hx
        by_contra hc
        push_neg at hc
        have hxS : a x ∈ S_t := by
          rw [hStdef, Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, le_of_lt hc, hx⟩
        rw [hStempty] at hxS
        simp at hxS
      have hcardeq := hcard_eq (ρ / 2) le_rfl ht1 hle
      have hρ'2mem : ρ / 2 ∈ C := by
        rw [hCdef]
        exact Finset.mem_insert_self _ _
      calc ((bohrSet Γ t).card : ℝ) / t ^ Γ.card
          = ((bohrSet Γ (ρ / 2)).card : ℝ) / t ^ Γ.card := by rw [hcardeq]
        _ ≤ ((bohrSet Γ (ρ / 2)).card : ℝ) / (ρ / 2) ^ Γ.card :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (pow_pos (by linarith [hρ0]) _)
              (pow_le_pow_left₀ (by linarith [hρ0]) ht1 _)
        _ ≤ ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card := hmax (ρ / 2) hρ'2mem
    · set u0 : ℝ := S_t.max' hStne with hu0def
      have hu0mem : u0 ∈ S_t := S_t.max'_mem hStne
      have hu0props := Finset.mem_filter.mp hu0mem
      have hle : ∀ x, a x ≤ t → a x ≤ u0 := by
        intro x hx
        by_cases hx2 : ρ / 2 ≤ a x
        · have hxS : a x ∈ S_t := by
            rw [hStdef, Finset.mem_filter]
            exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, hx2, hx⟩
          exact Finset.le_max' S_t (a x) hxS
        · push_neg at hx2
          linarith [hx2, hu0props.2.1]
      have hcardeq := hcard_eq u0 hu0props.2.1 hu0props.2.2 hle
      have hu0C : u0 ∈ C := by
        rw [hCdef]
        refine Finset.mem_insert_of_mem ?_
        rw [Finset.mem_filter]
        exact ⟨hu0props.1, hu0props.2.1, le_trans hu0props.2.2 ht2⟩
      calc ((bohrSet Γ t).card : ℝ) / t ^ Γ.card
          = ((bohrSet Γ u0).card : ℝ) / t ^ Γ.card := by rw [hcardeq]
        _ ≤ ((bohrSet Γ u0).card : ℝ) / u0 ^ Γ.card :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (pow_pos (by linarith [hu0props.2.1, hρ0]) _)
              (pow_le_pow_left₀ (by linarith [hu0props.2.1, hρ0]) hu0props.2.2 _)
        _ ≤ ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card := hmax u0 hu0C

/-- Exponential linear bound: `exp x ≤ 1 + 2x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith [h]
  have h3 : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith [hx2]) h1
  have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith [hx2] : (0 : ℝ) < 1 - x)]
    nlinarith [mul_nonneg hx0 (show (0 : ℝ) ≤ 1 - 2 * x by linarith [hx2])]
  calc Real.exp x = (Real.exp (-x))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - x)⁻¹ := h3
    _ ≤ 1 + 2 * x := h4

/-- Upper regularity at a ratio maximizer, for dilates staying within
the base width: if `ρ'` maximizes `|Bohr(Γ, t)| / t^d` over
`t ∈ [ρ/2, ρ]` and `(1 + δ) ρ' ≤ ρ` with `δ ≤ 1 / (100d)`, then
`|Bohr(Γ, (1+δ)ρ')| ≤ (1 + 100δd) |Bohr(Γ, ρ')|`. -/
theorem card_bohrSet_dilate_le_of_ratio_max {Γ : Finset (AddChar G ℂ)} {ρ' δ : ℝ}
    (hρ'pos : 0 < ρ') (hδ0 : 0 < δ) (hδle : δ ≤ 1 / (100 * (Γ.card : ℝ)))
    (hratio : ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) / ((1 + δ) * ρ') ^ Γ.card ≤
      ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card) :
    ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) ≤
      (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ').card : ℝ) := by
  have hcross : ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) * ρ' ^ Γ.card ≤
      ((bohrSet Γ ρ').card : ℝ) * ((1 + δ) * ρ') ^ Γ.card :=
    (div_le_div_iff₀ (pow_pos (mul_pos (by linarith [hδ0]) hρ'pos) _)
      (pow_pos hρ'pos _)).mp hratio
  rw [mul_pow] at hcross
  have hle1 : ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) ≤
      (1 + δ) ^ Γ.card * ((bohrSet Γ ρ').card : ℝ) := by
    have hpos2 : (0 : ℝ) < ρ' ^ Γ.card := pow_pos hρ'pos _
    have h3 : ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) * ρ' ^ Γ.card ≤
        ((1 + δ) ^ Γ.card * ((bohrSet Γ ρ').card : ℝ)) * ρ' ^ Γ.card := by
      linarith [hcross]
    exact le_of_mul_le_mul_right h3 hpos2
  have hle2 : (1 + δ) ^ Γ.card ≤ 1 + 100 * δ * (Γ.card : ℝ) := by
    rcases Nat.eq_zero_or_pos Γ.card with hd | hd
    · simp [hd]
    · have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by exact_mod_cast hd
      have hδd : δ * (Γ.card : ℝ) ≤ 1 / 100 := by
        have h := mul_le_mul_of_nonneg_right hδle hdpos.le
        have heq : (1 / (100 * (Γ.card : ℝ))) * (Γ.card : ℝ) = 1 / 100 := by
          field_simp
        linarith [h, heq]
      calc (1 + δ) ^ Γ.card ≤ (Real.exp δ) ^ Γ.card := by
            have hab : (1 : ℝ) + δ ≤ Real.exp δ := by
              linarith [Real.add_one_le_exp δ]
            exact pow_le_pow_left₀ (by linarith [hδ0]) hab _
        _ = Real.exp (δ * (Γ.card : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
        _ ≤ 1 + 2 * (δ * (Γ.card : ℝ)) :=
            exp_le_one_add_two_mul (mul_nonneg hδ0.le hdpos.le) (by linarith [hδd])
        _ ≤ 1 + 100 * δ * (Γ.card : ℝ) := by
            have hnn : (0 : ℝ) ≤ δ * (Γ.card : ℝ) :=
              mul_nonneg hδ0.le hdpos.le
            linarith [hnn]
  exact le_trans hle1 (mul_le_mul_of_nonneg_right hle2 (Nat.cast_nonneg _))

/-- Growth over one doubling, the form used in the regular-dilate
argument: `|Bohr(Γ, ρ)| ≤ 10^d |Bohr(Γ, ρ/2)|` for `ρ ∈ (0, 2]`. -/
theorem card_bohrSet_le_mul_card_bohrSet_half {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    ((bohrSet Γ ρ).card : ℝ) ≤
      (10 : ℝ) ^ Γ.card * ((bohrSet Γ (ρ / 2)).card : ℝ) := by
  have h := card_bohrSet_two_mul_le (Γ := Γ) (ρ := ρ / 2)
    (by linarith) (by linarith)
  have heq : (2 : ℝ) * (ρ / 2) = ρ := by ring
  rw [heq] at h
  exact h

end Erdos787Analytic
