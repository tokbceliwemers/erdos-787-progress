import Erdos787Analytic.ChangDissociated
import Erdos787Analytic.SamplerTupleCounting

/-!
# Bohr sets: basics, size bound, and Fourier-bootstrap inputs

This module formalizes Bohr sets in a finite abelian group following
Beker's Appendix B (`Bohr(Γ; ρ) = {x | |γ(x) - 1| ≤ ρ for all γ ∈ Γ}`):
the basic closure properties, the size lower bound of Lemma B.7
(`|B| ≥ (ρ/10)^d |G|`, proved by partitioning the circle of character
values into arcs and pigeonholing, with constant `10` in place of
Beker's `8`), Beker's regularity predicate (Definition B.8, existence
of regular dilates is Lemma B.10, not proved here), the on-Bohr-set
deviation estimate `|μ̂_X(γ) - 1| ≤ ρ` for `γ ∈ Γ` used in the A.5
Fourier bootstrap, and the spectral-mass Cauchy--Schwarz bound
`∑_γ |μ̂_{A₁}(γ)| |μ̂_{A₂}(γ)| ≤ |G| / √(|A₁| |A₂|)` of equation (19)
in the proof of Beker's Theorem A.5.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The Bohr set of frequency set `Γ` and width `ρ`. -/
noncomputable def bohrSet (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  Finset.univ.filter (fun x => ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ)

theorem mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ bohrSet Γ ρ ↔ ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ := by
  simp [bohrSet]

theorem zero_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : G) ∈ bohrSet Γ ρ := by
  rw [mem_bohrSet]
  intro γ _
  simp [hρ]

theorem bohrSet_mono {Γ : Finset (AddChar G ℂ)} {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    bohrSet Γ ρ ⊆ bohrSet Γ ρ' := by
  intro x hx
  rw [mem_bohrSet] at hx ⊢
  intro γ hγ
  exact le_trans (hx γ hγ) h

theorem neg_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G}
    (hx : x ∈ bohrSet Γ ρ) : (-x) ∈ bohrSet Γ ρ := by
  rw [mem_bohrSet] at hx ⊢
  intro γ hγ
  have h := hx γ hγ
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  have heq : (starRingEnd ℂ) (γ x) - 1 = (starRingEnd ℂ) (γ x - 1) := by
    rw [map_sub]
    simp
  rw [heq, Complex.norm_conj]
  exact h

theorem add_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ ρ' : ℝ} {x y : G}
    (hx : x ∈ bohrSet Γ ρ) (hy : y ∈ bohrSet Γ ρ') :
    x + y ∈ bohrSet Γ (ρ + ρ') := by
  rw [mem_bohrSet] at hx hy ⊢
  intro γ hγ
  have heq : γ (x + y) - 1 = (γ x - 1) * γ y + (γ y - 1) := by
    rw [AddChar.map_add_eq_mul]
    ring
  calc ‖γ (x + y) - 1‖ = ‖(γ x - 1) * γ y + (γ y - 1)‖ := by rw [heq]
    _ ≤ ‖(γ x - 1) * γ y‖ + ‖γ y - 1‖ := norm_add_le _ _
    _ = ‖γ x - 1‖ + ‖γ y - 1‖ := by
        rw [norm_mul, AddChar.norm_apply, mul_one]
    _ ≤ ρ + ρ' := add_le_add (hx γ hγ) (hy γ hγ)

/-- Sums of elements of a Bohr set lie in the correspondingly widened
Bohr set. -/
theorem sum_mem_bohrSet {Γ : Finset (AddChar G ℂ)} :
    ∀ {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → G} {ρ : ℝ},
      (∀ i ∈ s, x i ∈ bohrSet Γ ρ) →
        (∑ i ∈ s, x i) ∈ bohrSet Γ ((s.card : ℝ) * ρ) := by
  intro ι _ s
  induction s using Finset.induction with
  | empty =>
      intro x ρ _
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact zero_mem_bohrSet le_rfl
  | insert a s ha ih =>
      intro x ρ hs
      have h1 : x a ∈ bohrSet Γ ρ := hs a (Finset.mem_insert_self a s)
      have h2 : (∑ i ∈ s, x i) ∈ bohrSet Γ ((s.card : ℝ) * ρ) :=
        ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have heq : (((insert a s).card : ℝ) * ρ) = ρ + (s.card : ℝ) * ρ := by
        rw [Finset.card_insert_of_notMem ha]
        push_cast
        ring
      rw [heq, Finset.sum_insert ha]
      exact add_mem_bohrSet h1 h2

/-- Beker's regularity predicate for Bohr sets (Definition B.8). -/
def IsRegularBohr (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / (100 * (Γ.card : ℝ)) →
    (1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ) ≤
        ((bohrSet Γ ((1 - δ) * ρ)).card : ℝ) ∧
      ((bohrSet Γ ((1 + δ) * ρ)).card : ℝ) ≤
        (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ)

/-- `‖exp (tI) - 1‖ ≤ |t|`. -/
theorem norm_exp_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 =
      2 - 2 * Real.cos t := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.cos_sq_add_sin_sq t
  have hle : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [hsq]
    have h := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith
  calc ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖
      = Real.sqrt (‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hle
    _ = |t| := Real.sqrt_sq_eq_abs t

/-- Chordal distance between unit complex numbers is at most their
argument difference. -/
theorem norm_sub_le_abs_arg_sub {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ≤ |Complex.arg z - Complex.arg w| := by
  have hzeq : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    simpa using h.symm
  have hweq : w = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at h
    simpa using h.symm
  have hexp : z - w = Complex.exp ((Complex.arg w : ℂ) * Complex.I) *
      (Complex.exp (((Complex.arg z - Complex.arg w : ℝ) : ℂ) * Complex.I) - 1) := by
    have hmul : Complex.exp ((Complex.arg w : ℂ) * Complex.I) *
        Complex.exp (((Complex.arg z - Complex.arg w : ℝ) : ℂ) * Complex.I) = z := by
      rw [← Complex.exp_add]
      conv_rhs => rw [hzeq]
      congr 1
      push_cast
      ring
    rw [mul_sub, hmul, mul_one]
    nth_rewrite 1 [hweq]
    rfl
  calc ‖z - w‖ = ‖Complex.exp (((Complex.arg z - Complex.arg w : ℝ) : ℂ) *
        Complex.I) - 1‖ := by
        rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ |Complex.arg z - Complex.arg w| :=
        norm_exp_mul_I_sub_one_le _

/-- The arc bin of a complex number: `⌊M (arg + π) / (2π)⌋₊`, clamped
to `M - 1`. -/
noncomputable def argBin (M : ℕ) (z : ℂ) : ℕ :=
  min (M - 1) ⌊(M : ℝ) / (2 * Real.pi) * (Complex.arg z + Real.pi)⌋₊

theorem argBin_lt {M : ℕ} (hM : 1 ≤ M) (z : ℂ) : argBin M z < M := by
  have h : argBin M z ≤ M - 1 := Nat.min_le_left _ _
  omega

theorem abs_arg_sub_le_of_argBin_eq {M : ℕ} (hM : 1 ≤ M) {z w : ℂ}
    (h : argBin M z = argBin M w) :
    |Complex.arg z - Complex.arg w| ≤ 2 * Real.pi / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set a : ℝ := (M : ℝ) / (2 * Real.pi) * (Complex.arg z + Real.pi) with hadef
  set b : ℝ := (M : ℝ) / (2 * Real.pi) * (Complex.arg w + Real.pi) with hbdef
  have ha0 : 0 ≤ a := by
    rw [hadef]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (by linarith [Complex.neg_pi_lt_arg z])
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (by linarith [Complex.neg_pi_lt_arg w])
  have haM : a ≤ (M : ℝ) := by
    have h1 : a ≤ (M : ℝ) / (2 * Real.pi) * (2 * Real.pi) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
      have := Complex.arg_le_pi z
      linarith
    have h2 : (M : ℝ) / (2 * Real.pi) * (2 * Real.pi) = (M : ℝ) :=
      div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)
    linarith [h1, h2]
  have hbM : b ≤ (M : ℝ) := by
    have h1 : b ≤ (M : ℝ) / (2 * Real.pi) * (2 * Real.pi) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
      have := Complex.arg_le_pi w
      linarith
    have h2 : (M : ℝ) / (2 * Real.pi) * (2 * Real.pi) = (M : ℝ) :=
      div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)
    linarith [h1, h2]
  set k : ℕ := argBin M z with hkdef
  have hk_le_floor_a : k ≤ ⌊a⌋₊ := Nat.min_le_right _ _
  have hk_le_floor_b : k ≤ ⌊b⌋₊ := by
    have hkb : (argBin M w) ≤ ⌊b⌋₊ := Nat.min_le_right _ _
    rwa [← h] at hkb
  have ha_lower : (k : ℝ) ≤ a :=
    le_trans (by exact_mod_cast hk_le_floor_a) (Nat.floor_le ha0)
  have hb_lower : (k : ℝ) ≤ b :=
    le_trans (by exact_mod_cast hk_le_floor_b) (Nat.floor_le hb0)
  have ha_upper : a ≤ (k : ℝ) + 1 := by
    rcases min_choice (M - 1) ⌊a⌋₊ with hmin | hmin
    · have hkeq : k = M - 1 := hmin
      have hcast : ((k : ℝ)) = (M : ℝ) - 1 := by
        rw [hkeq, Nat.cast_sub hM, Nat.cast_one]
      linarith [haM, hcast]
    · have hkeq : k = ⌊a⌋₊ := hmin
      have h1 := Nat.lt_floor_add_one a
      have hcast : ((⌊a⌋₊ : ℕ) : ℝ) = (k : ℝ) := by rw [hkeq]
      linarith [h1, hcast]
  have hb_upper : b ≤ (k : ℝ) + 1 := by
    rcases min_choice (M - 1) ⌊b⌋₊ with hmin | hmin
    · have hkeq : k = M - 1 := h.trans hmin
      have hcast : ((k : ℝ)) = (M : ℝ) - 1 := by
        rw [hkeq, Nat.cast_sub hM, Nat.cast_one]
      linarith [hbM, hcast]
    · have hkeq : k = ⌊b⌋₊ := h.trans hmin
      have h1 := Nat.lt_floor_add_one b
      have hcast : ((⌊b⌋₊ : ℕ) : ℝ) = (k : ℝ) := by rw [hkeq]
      linarith [h1, hcast]
  have habs : |a - b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ha_lower, ha_upper, hb_lower, hb_upper]
  have hdiff : a - b = ((M : ℝ) / (2 * Real.pi)) *
      (Complex.arg z - Complex.arg w) := by
    rw [hadef, hbdef]
    ring
  have harg_eq : |Complex.arg z - Complex.arg w| =
      (2 * Real.pi / (M : ℝ)) * |a - b| := by
    rw [hdiff, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (M : ℝ) / (2 * Real.pi) from
        div_nonneg (Nat.cast_nonneg M) (by positivity))]
    field_simp
  rw [harg_eq]
  calc (2 * Real.pi / (M : ℝ)) * |a - b|
      ≤ (2 * Real.pi / (M : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 2 * Real.pi / (M : ℝ) := mul_one _

/-- Size bound for Bohr sets (Beker Lemma B.7, with constant `10` in
place of `8`): `|Bohr(Γ, ρ)| ≥ (ρ/10)^d |G|` for `ρ ∈ [0, 2]`. -/
theorem pow_card_mul_le_card_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    ((ρ / 10) ^ Γ.card) * (Fintype.card G : ℝ) ≤
      ((bohrSet Γ ρ).card : ℝ) := by
  classical
  obtain rfl | hρpos := hρ0.eq_or_lt
  · rcases Nat.eq_zero_or_pos Γ.card with hd | hd
    · have hΓ : Γ = ∅ := Finset.card_eq_zero.mp hd
      subst hΓ
      simp [bohrSet]
    · have h0 : ((0 : ℝ) / 10) ^ Γ.card = 0 := by
        simp [zero_pow (show Γ.card ≠ 0 by omega)]
      rw [h0, zero_mul]
      exact Nat.cast_nonneg _
  · set M : ℕ := ⌈2 * Real.pi / ρ⌉₊ with hMdef
    have hMposR : (0 : ℝ) < (M : ℝ) := by
      have h : (0 : ℝ) < 2 * Real.pi / ρ := by positivity
      have h2 : (0 : ℝ) < ((⌈2 * Real.pi / ρ⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast Nat.ceil_pos.mpr h
      exact h2
    have hM1 : 1 ≤ M := by exact_mod_cast hMposR
    have hMge : 2 * Real.pi / ρ ≤ (M : ℝ) := Nat.le_ceil _
    have hMmax : (M : ℝ) ≤ 10 / ρ := by
      have h1 : (M : ℝ) < 2 * Real.pi / ρ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hπ : Real.pi < 4 := Real.pi_lt_four
      rw [le_div_iff₀ hρpos]
      have h2 : (M : ℝ) * ρ < 2 * Real.pi + ρ := by
        have h3 := mul_lt_mul_of_pos_right h1 hρpos
        have h4 : (2 * Real.pi / ρ + 1) * ρ = 2 * Real.pi + ρ := by
          rw [add_mul, div_mul_cancel₀ _ hρpos.ne', one_mul]
        linarith [h3, h4]
      linarith [h2, hπ, hρ2]
    set Φ : G → (Γ → Fin M) := fun x γ =>
      ⟨argBin M (γ.1 x), argBin_lt hM1 _⟩ with hΦdef
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos
    obtain ⟨b, hb, hfib⟩ := exists_card_image_mul_fiber_ge
      (s := Finset.univ) ⟨0, Finset.mem_univ 0⟩ Φ
    have hIm : (((Finset.univ.image Φ).card : ℝ)) ≤ (M : ℝ) ^ Γ.card := by
      have hcard : (Finset.univ.image Φ).card ≤ (Finset.univ : Finset (Γ → Fin M)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have huniv : (Finset.univ : Finset (Γ → Fin M)).card = M ^ Γ.card := by
        simp [Fintype.card_pi]
      have hcast : ((Finset.univ.image Φ).card : ℝ) ≤
          ((Finset.univ : Finset (Γ → Fin M)).card : ℝ) := by exact_mod_cast hcard
      rw [huniv] at hcast
      exact_mod_cast hcast
    have hfiber_pos_real : (0 : ℝ) <
        ((Finset.univ.filter (fun x => Φ x = b)).card : ℝ) := by
      have h1 : (Fintype.card G : ℝ) ≤
          ((Finset.univ.image Φ).card : ℝ) *
            ((Finset.univ.filter (fun x => Φ x = b)).card : ℝ) := by
        simpa using hfib
      have h2 : ((Finset.univ.image Φ).card : ℝ) *
          ((Finset.univ.filter (fun x => Φ x = b)).card : ℝ) ≤
          (M : ℝ) ^ Γ.card *
            ((Finset.univ.filter (fun x => Φ x = b)).card : ℝ) :=
        mul_le_mul_of_nonneg_right hIm (Nat.cast_nonneg _)
      have h3 : (0 : ℝ) < (M : ℝ) ^ Γ.card := pow_pos hMposR _
      by_contra hc
      push_neg at hc
      have hc0 : ((Finset.univ.filter (fun x => Φ x = b)).card : ℝ) = 0 :=
        le_antisymm hc (Nat.cast_nonneg _)
      rw [hc0, mul_zero] at h1
      linarith [h1, hGpos]
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ Finset.univ.filter (fun x => Φ x = b) := by
      by_contra hc
      push_neg at hc
      have : (Finset.univ.filter (fun x => Φ x = b)) = ∅ := by
        ext x
        simp [hc x]
      rw [this] at hfiber_pos_real
      simp at hfiber_pos_real
    have hx0Φ : Φ x0 = b := (Finset.mem_filter.mp hx0).2
    set S : Finset G := Finset.univ.filter (fun x => Φ x = b) with hSdef
    have hsub : S.image (fun x => x - x0) ⊆ bohrSet Γ ρ := by
      intro y hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
      have hxΦ : Φ x = b := (Finset.mem_filter.mp hxS).2
      rw [mem_bohrSet]
      intro γ hγ
      have hbin : argBin M (γ x) = argBin M (γ x0) := by
        have hγ' : γ ∈ Γ := hγ
        have h1 : Φ x ⟨γ, hγ'⟩ = Φ x0 ⟨γ, hγ'⟩ := by rw [hxΦ, hx0Φ]
        have h2 := congrArg Fin.val h1
        exact h2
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
        have h := (div_le_iff₀ hρpos).mp hMge
        linarith [h]
      exact le_trans hle1 (le_trans hle2 hle3)
    have hcardT : (S.image (fun x => x - x0)).card = S.card := by
      refine Finset.card_image_of_injective S (fun a b hab => ?_)
      have h := congrArg (· + x0) hab
      simpa using h
    have hfiber_ge : (Fintype.card G : ℝ) / (M : ℝ) ^ Γ.card ≤ (S.card : ℝ) := by
      have h1 : (Fintype.card G : ℝ) ≤
          ((Finset.univ.image Φ).card : ℝ) * (S.card : ℝ) := by
        simpa [hSdef] using hfib
      have h2 : ((Finset.univ.image Φ).card : ℝ) * (S.card : ℝ) ≤
          (M : ℝ) ^ Γ.card * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right hIm (Nat.cast_nonneg _)
      rw [div_le_iff₀ (pow_pos hMposR _)]
      linarith [h1, h2]
    have hρM : ρ / 10 ≤ 1 / (M : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) hMposR]
      have h : ρ * (M : ℝ) ≤ 10 := by
        have h1 : (M : ℝ) ≤ 10 / ρ := hMmax
        have h2 := (le_div_iff₀ hρpos).mp h1
        linarith [h2]
      linarith [h]
    have hpow : (ρ / 10) ^ Γ.card ≤ 1 / ((M : ℝ) ^ Γ.card) := by
      calc (ρ / 10) ^ Γ.card ≤ (1 / (M : ℝ)) ^ Γ.card :=
            pow_le_pow_left₀ (div_nonneg hρpos.le (by norm_num)) hρM _
        _ = 1 / ((M : ℝ) ^ Γ.card) := by rw [div_pow, one_pow]
    calc ((ρ / 10) ^ Γ.card) * (Fintype.card G : ℝ)
        ≤ (1 / ((M : ℝ) ^ Γ.card)) * (Fintype.card G : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hGpos.le
      _ = (Fintype.card G : ℝ) / (M : ℝ) ^ Γ.card := by rw [div_mul_eq_mul_div, one_mul]
      _ ≤ (S.card : ℝ) := hfiber_ge
      _ = ((S.image (fun x => x - x0)).card : ℝ) := by rw [hcardT]
      _ ≤ ((bohrSet Γ ρ).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub

/-- Deviation estimate on a Bohr set: for `X ⊆ Bohr(Γ, ρ)` nonempty and
`γ ∈ Γ`, the character average over `X` is within `ρ` of `1`. -/
theorem norm_avg_char_sub_one_le {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {X : Finset G} (hXne : X.Nonempty) (hX : X ⊆ bohrSet Γ ρ) {γ : AddChar G ℂ}
    (hγ : γ ∈ Γ) :
    ‖((X.card : ℂ))⁻¹ * (∑ x ∈ X, (starRingEnd ℂ) (γ x)) - 1‖ ≤ ρ := by
  classical
  have hcard : ((X.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hXne).ne'
  have hcardR : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXne
  have heq : ((X.card : ℂ))⁻¹ * (∑ x ∈ X, (starRingEnd ℂ) (γ x)) - 1 =
      ((X.card : ℂ))⁻¹ * (∑ x ∈ X, ((starRingEnd ℂ) (γ x) - 1)) := by
    have hsum1 : (∑ x ∈ X, ((starRingEnd ℂ) (γ x) - 1)) =
        (∑ x ∈ X, (starRingEnd ℂ) (γ x)) - ((X.card : ℂ)) := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    calc ((X.card : ℂ))⁻¹ * (∑ x ∈ X, (starRingEnd ℂ) (γ x)) - 1
        = ((X.card : ℂ))⁻¹ *
            ((∑ x ∈ X, (starRingEnd ℂ) (γ x)) - ((X.card : ℂ))) := by
          rw [mul_sub, inv_mul_cancel₀ hcard]
      _ = ((X.card : ℂ))⁻¹ * (∑ x ∈ X, ((starRingEnd ℂ) (γ x) - 1)) := by
          rw [hsum1]
  rw [heq, norm_mul]
  have hnorm_inv : ‖((X.card : ℂ))⁻¹‖ = ((X.card : ℝ))⁻¹ := by simp
  rw [hnorm_inv]
  have hsumle : ‖∑ x ∈ X, ((starRingEnd ℂ) (γ x) - 1)‖ ≤ (X.card : ℝ) * ρ := by
    calc ‖∑ x ∈ X, ((starRingEnd ℂ) (γ x) - 1)‖
        ≤ ∑ x ∈ X, ‖(starRingEnd ℂ) (γ x) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ X, ρ := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h := mem_bohrSet.mp (hX hx) γ hγ
          have heq2 : (starRingEnd ℂ) (γ x) - 1 =
              (starRingEnd ℂ) (γ x - 1) := by
            rw [map_sub]
            simp
          rw [heq2, Complex.norm_conj]
          exact h
      _ = (X.card : ℝ) * ρ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ((X.card : ℝ))⁻¹ * ‖∑ x ∈ X, ((starRingEnd ℂ) (γ x) - 1)‖
      ≤ ((X.card : ℝ))⁻¹ * ((X.card : ℝ) * ρ) :=
        mul_le_mul_of_nonneg_left hsumle (inv_nonneg.mpr hcardR.le)
    _ = ρ := by field_simp

/-- Spectral-mass bound of Beker's A.5 proof, equation (19): for nonempty
`A₁ A₂ ⊆ G`,
`∑_γ |μ̂_{A₁}(γ)| |μ̂_{A₂}(γ)| ≤ |G| / √(|A₁| |A₂|)`, by Cauchy--Schwarz
and Parseval.  In Beker's notation this is
`(α₁α₂)^{-1/2} μ(B)^{-1}` for densities `αᵢ` in `B`. -/
theorem sum_norm_mul_norm_fourier_le {A1 A2 : Finset G}
    (h1 : A1.Nonempty) (h2 : A2.Nonempty) :
    (∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ *
      ‖fourierCoeff (densityOfSubset A2) χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) := by
  have hparseval1 : (∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ ^ 2) =
      (Fintype.card G : ℝ) / (A1.card : ℝ) := by
    rw [fourier_parseval]
    exact parsevalRHS_densityOfSubset h1
  have hparseval2 : (∑ χ, ‖fourierCoeff (densityOfSubset A2) χ‖ ^ 2) =
      (Fintype.card G : ℝ) / (A2.card : ℝ) := by
    rw [fourier_parseval]
    exact parsevalRHS_densityOfSubset h2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun χ => ‖fourierCoeff (densityOfSubset A1) χ‖)
    (fun χ => ‖fourierCoeff (densityOfSubset A2) χ‖)
  rw [hparseval1, hparseval2] at hCS
  have hnn : 0 ≤ ∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ *
      ‖fourierCoeff (densityOfSubset A2) χ‖ :=
    Finset.sum_nonneg fun χ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc (∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ *
        ‖fourierCoeff (densityOfSubset A2) χ‖)
      = Real.sqrt ((∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ *
          ‖fourierCoeff (densityOfSubset A2) χ‖) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (((Fintype.card G : ℝ) / (A1.card : ℝ)) *
          ((Fintype.card G : ℝ) / (A2.card : ℝ))) :=
        Real.sqrt_le_sqrt hCS
    _ = (Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) := by
        have heq : ((Fintype.card G : ℝ) / (A1.card : ℝ)) *
            ((Fintype.card G : ℝ) / (A2.card : ℝ)) =
            ((Fintype.card G : ℝ) * (Fintype.card G : ℝ)) /
              ((A1.card : ℝ) * (A2.card : ℝ)) := by
          rw [div_mul_div_comm]
        rw [heq, Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
          Real.sqrt_mul_self (Nat.cast_nonneg _)]

end Erdos787Analytic
