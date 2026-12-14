import Erdos787Analytic.Sub300RelTransfer

/-!
# Sub266 — `FibreConditionalMeanLemma265` is FALSE as stated

Scratch only.  This file proves that the lemma of Sub300RelTransfer §E
(`FibreConditionalMeanLemma265 c₀ c₁`, for every choice of `c₀ c₁`)
fails already at the group `G = Fin 18 → ZMod 4`, with

* `γ = coordChar`, the 18 coordinate characters `x ↦ I^(x i).val`,
* `ρ = 3/2`, `B = Bohr(image γ, 3/2)` (regular by a gap argument:
  character values lie in `{1, I, -1, -I}`, so the norms
  `‖γᵢ x - 1‖` lie in `{0, √2, 2}`, and `3/2` sits in the gap
  `(√2, 2)`),
* `S = X = {0,1}¹⁸ ⊆ B`.

The hypotheses of the lemma are all satisfied (in particular
`¬dom^B(X)` at `η = 1/4`, proved below via the exact 4th and 6th
Fourier moments `(3/2)¹⁸` and `(5/4)¹⁸` plus the bound
`specFourth ≤ 16 · (6th moment)`), but `coordKer γ = {0}` for this
`γ`, so **no active character exists at all**: the first conjunct of
the lemma is unsatisfiable.  Hence the assigned Sanders-modelling
route cannot prove the lemma as stated; the formal statement is
missing hypotheses (nontriviality of `ker Φ_γ`, and the intended
relation `X = (S ∩ (x₀+B)) - x₀`, cf. the Sub265 report §4.1).

Main results (namespace `Erdos787Analytic.Sub306FibreLemma`):
* `not_fibreConditionalMeanLemma265` :
  `¬ FibreConditionalMeanLemma265 (1/64) (1/32)` at `Fin 18 → ZMod 4`
  (in fact for all `c₀ c₁`);
* `not_relTransfer264_counterexample` : the same obstruction kills
  `RelTransfer264 c₀ c₁` at this `G`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer

namespace Erdos787Analytic.Sub306FibreLemma

variable {r : ℕ}

/-! ## §A. Fourth roots of unity in `ℂ` -/

noncomputable def root4Finset : Finset ℂ := {1, Complex.I, -1, -Complex.I}

/-- The subtype of fourth roots of unity, as elements of `root4Finset`. -/
abbrev Mu4 : Type := {z : ℂ // z ∈ root4Finset}

lemma I_pow_four : Complex.I ^ 4 = 1 := by
  have h : Complex.I ^ 2 = -1 := by rw [pow_two]; exact Complex.I_mul_I
  calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h]; norm_num

lemma root4_pow_four {z : ℂ} (hz : z ∈ root4Finset) : z ^ 4 = 1 := by
  simp only [root4Finset, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · exact I_pow_four
  · norm_num
  · have h : (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
    rw [h]; exact I_pow_four

lemma Mu4_pow_four (w : Mu4) : w.1 ^ 4 = 1 := root4_pow_four w.2

lemma mem_root4Finset_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) :
    z ∈ root4Finset := by
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two]; exact Complex.I_mul_I
  have hfac : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hfac with h | h
  · have hz2 : z ^ 2 = 1 := sub_eq_zero.mp h
    have hfac2 : (z - 1) * (z + 1) = 0 := by linear_combination hz2
    rcases mul_eq_zero.mp hfac2 with h1 | h1
    · have : z = 1 := sub_eq_zero.mp h1
      simp [root4Finset, this]
    · have : z = -1 := by linear_combination h1
      simp [root4Finset, this]
  · have hz2 : z ^ 2 = -1 := by linear_combination h
    have hfac2 : (z - Complex.I) * (z + Complex.I) = 0 := by
      linear_combination hz2 - hI
    rcases mul_eq_zero.mp hfac2 with h1 | h1
    · have : z = Complex.I := sub_eq_zero.mp h1
      simp [root4Finset, this]
    · have : z = -Complex.I := by linear_combination h1
      simp [root4Finset, this]

/-! ## §B. Local norm computations and the local moments over `Mu4` -/

lemma norm_I_sub_one_sq : ‖Complex.I - 1‖ ^ 2 = 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im]
  norm_num

lemma norm_I_add_one_sq : ‖Complex.I + 1‖ ^ 2 = 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im]
  norm_num

lemma norm_I_sub_one : ‖Complex.I - 1‖ = Real.sqrt 2 := by
  calc ‖Complex.I - 1‖ = Real.sqrt (‖Complex.I - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt 2 := by rw [norm_I_sub_one_sq]

lemma norm_I_add_one : ‖Complex.I + 1‖ = Real.sqrt 2 := by
  calc ‖Complex.I + 1‖ = Real.sqrt (‖Complex.I + 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt 2 := by rw [norm_I_add_one_sq]

lemma sqrt2_lt_297 : Real.sqrt 2 < 297 / 200 := by
  have h : Real.sqrt 2 < Real.sqrt ((297 / 200 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 297 / 200)] at h

lemma sqrt2_lt_three_halves : Real.sqrt 2 < 3 / 2 :=
  lt_of_lt_of_le sqrt2_lt_297 (by norm_num)

lemma norm_one_sub_I_div_two_sq : ‖((1 - Complex.I) / 2 : ℂ)‖ ^ 2 = 1 / 2 := by
  have h1 : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [norm_sub_rev]; exact norm_I_sub_one_sq
  rw [norm_div, div_pow, h1]
  norm_num

lemma norm_one_add_I_div_two_sq : ‖((1 + Complex.I) / 2 : ℂ)‖ ^ 2 = 1 / 2 := by
  have h1 : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [add_comm]; exact norm_I_add_one_sq
  rw [norm_div, div_pow, h1]
  norm_num

/-- The six pairwise inequalities needed to expand `root4Finset` sums. -/
lemma root4_ne : (1 : ℂ) ≠ Complex.I ∧ (1 : ℂ) ≠ -1 ∧ (1 : ℂ) ≠ -Complex.I ∧
    Complex.I ≠ -1 ∧ Complex.I ≠ -Complex.I ∧ (-1 : ℂ) ≠ -Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complex.ext_iff]

lemma sum_mu4_factor_pow_four :
    ∑ w : Mu4, ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ 4 = 3 / 2 := by
  have hpow : ∀ a : ℝ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by ring
  have t1 : ‖(1 + (starRingEnd ℂ) (1 : ℂ)) / 2‖ ^ 4 = 1 := by norm_num
  have tI : ‖(1 + (starRingEnd ℂ) Complex.I) / 2‖ ^ 4 = 1 / 4 := by
    rw [Complex.conj_I]
    have heq : ((1 + -Complex.I) / 2 : ℂ) = (1 - Complex.I) / 2 := by ring
    rw [heq, hpow, norm_one_sub_I_div_two_sq]
    norm_num
  have tm1 : ‖(1 + (starRingEnd ℂ) (-1 : ℂ)) / 2‖ ^ 4 = 0 := by norm_num
  have tmI : ‖(1 + (starRingEnd ℂ) (-Complex.I)) / 2‖ ^ 4 = 1 / 4 := by
    have hc : (starRingEnd ℂ) (-Complex.I) = Complex.I := by
      simp [Complex.conj_I]
    rw [hc, hpow, norm_one_add_I_div_two_sq]
    norm_num
  have hattach : (∑ w : Mu4, ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ 4) =
      ∑ z ∈ root4Finset, ‖(1 + (starRingEnd ℂ) z) / 2‖ ^ 4 :=
    Finset.sum_coe_sort root4Finset (fun z : ℂ => ‖(1 + (starRingEnd ℂ) z) / 2‖ ^ 4)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := root4_ne
  have hm1 : (1 : ℂ) ∉ ({Complex.I, -1, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d1, d2, d3⟩
  have hmI : Complex.I ∉ ({-1, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d4, d5⟩
  have hm2 : (-1 : ℂ) ∉ ({-Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    exact d6
  rw [hattach]
  simp only [root4Finset, Finset.sum_insert hm1, Finset.sum_insert hmI,
    Finset.sum_insert hm2, Finset.sum_singleton]
  rw [t1, tI, tm1, tmI]
  norm_num

lemma sum_mu4_factor_pow_six :
    ∑ w : Mu4, ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ 6 = 5 / 4 := by
  have hpow : ∀ a : ℝ, a ^ 6 = (a ^ 2) ^ 3 := fun a => by ring
  have t1 : ‖(1 + (starRingEnd ℂ) (1 : ℂ)) / 2‖ ^ 6 = 1 := by norm_num
  have tI : ‖(1 + (starRingEnd ℂ) Complex.I) / 2‖ ^ 6 = 1 / 8 := by
    rw [Complex.conj_I]
    have heq : ((1 + -Complex.I) / 2 : ℂ) = (1 - Complex.I) / 2 := by ring
    rw [heq, hpow, norm_one_sub_I_div_two_sq]
    norm_num
  have tm1 : ‖(1 + (starRingEnd ℂ) (-1 : ℂ)) / 2‖ ^ 6 = 0 := by norm_num
  have tmI : ‖(1 + (starRingEnd ℂ) (-Complex.I)) / 2‖ ^ 6 = 1 / 8 := by
    have hc : (starRingEnd ℂ) (-Complex.I) = Complex.I := by
      simp [Complex.conj_I]
    rw [hc, hpow, norm_one_add_I_div_two_sq]
    norm_num
  have hattach : (∑ w : Mu4, ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ 6) =
      ∑ z ∈ root4Finset, ‖(1 + (starRingEnd ℂ) z) / 2‖ ^ 6 :=
    Finset.sum_coe_sort root4Finset (fun z : ℂ => ‖(1 + (starRingEnd ℂ) z) / 2‖ ^ 6)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := root4_ne
  have hm1 : (1 : ℂ) ∉ ({Complex.I, -1, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d1, d2, d3⟩
  have hmI : Complex.I ∉ ({-1, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨d4, d5⟩
  have hm2 : (-1 : ℂ) ∉ ({-Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    exact d6
  rw [hattach]
  simp only [root4Finset, Finset.sum_insert hm1, Finset.sum_insert hmI,
    Finset.sum_insert hm2, Finset.sum_singleton]
  rw [t1, tI, tm1, tmI]
  norm_num

/-! ## §C. Characters of `(Fin r → ZMod 4)` from basis values -/

/-- The character of `Fin r → ZMod 4` with prescribed basis values `v i`. -/
noncomputable def charOfVals (v : Fin r → Mu4) : AddChar (Fin r → ZMod 4) ℂ where
  toFun x := ∏ i, (v i).1 ^ (x i).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro a b
    simp only [Pi.add_apply, ZMod.val_add]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_eq_pow_mod _ (Mu4_pow_four (v i)), pow_add]

lemma charOfVals_apply (v : Fin r → Mu4) (x : Fin r → ZMod 4) :
    charOfVals v x = ∏ i, (v i).1 ^ (x i).val := rfl

/-- An additive character maps a finite sum to the product of the values. -/
theorem addChar_sum_eq_prod {ι : Type*} [DecidableEq ι] {H : Type*} [AddCommGroup H]
    (ψ : AddChar H ℂ) (s : Finset ι) (f : ι → H) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

/-- Every character of `Fin r → ZMod 4` is determined by its basis values. -/
theorem char_apply_eq_prod (ψ : AddChar (Fin r → ZMod 4) ℂ) (x : Fin r → ZMod 4) :
    ψ x = ∏ i, (ψ (Pi.single i 1)) ^ (x i).val := by
  have hx : x = ∑ i, (x i).val • Pi.single i (1 : ZMod 4) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · have happly : ∀ (n : ℕ) (f : Fin r → ZMod 4) (j : Fin r),
          (n • f) j = n • f j := fun n f j => rfl
      rw [happly, Pi.single_eq_same]
      simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
    · intro i _ hij
      simp [Pi.single_apply, hij, Ne.symm hij]
    · intro hj
      simp at hj
  have hψx : ψ x = ψ (∑ i, (x i).val • Pi.single i (1 : ZMod 4)) := congrArg ψ hx
  rw [hψx, addChar_sum_eq_prod]
  exact Finset.prod_congr rfl fun i _ => AddChar.map_nsmul_eq_pow ψ _ _

lemma charOfVals_single (v : Fin r → Mu4) (j : Fin r) :
    charOfVals v (Pi.single j 1) = (v j).1 := by
  rw [charOfVals_apply, Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [Pi.single_eq_same, show ((1 : ZMod 4).val) = 1 from by decide]
  · intro i _ hij
    simp [Pi.single_apply, hij]

/-- Basis values `ψ (single i 1)` give an equivalence
`AddChar (Fin r → ZMod 4) ℂ ≃ (Fin r → Mu4)`. -/
noncomputable def addCharEquivMu4 :
    AddChar (Fin r → ZMod 4) ℂ ≃ (Fin r → Mu4) where
  toFun ψ i := ⟨ψ (Pi.single (M := fun _ => ZMod 4) i 1), mem_root4Finset_of_pow_four (by
    rw [← AddChar.map_nsmul_eq_pow ψ 4 (Pi.single (M := fun _ => ZMod 4) i 1)]
    have h0 : (4 : ℕ) • Pi.single (M := fun _ => ZMod 4) i (1 : ZMod 4) = 0 := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp [Pi.single_eq_same, nsmul_eq_mul]
        decide
      · simp [Pi.single_apply, hji]
    rw [h0, AddChar.map_zero_eq_one ψ])⟩
  invFun v := charOfVals v
  left_inv ψ := by
    ext x
    exact (char_apply_eq_prod ψ x).symm
  right_inv v := by
    funext i
    apply Subtype.ext
    show charOfVals v (Pi.single i 1) = (v i).1
    exact charOfVals_single v i

/-! ## §D. The cube `{0,1}^r` and its Fourier coefficients -/

def cube01 (r : ℕ) : Finset (Fin r → ZMod 4) :=
  Fintype.piFinset fun _ => ({0, 1} : Finset (ZMod 4))

lemma mem_cube01 {x : Fin r → ZMod 4} :
    x ∈ cube01 r ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  simp [cube01, Fintype.mem_piFinset]

lemma card_cube01 : (cube01 r).card = 2 ^ r := by
  simp only [cube01, Fintype.card_piFinset,
    Finset.card_pair (by decide : (0 : ZMod 4) ≠ 1), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma cube01_nonempty : (cube01 r).Nonempty :=
  ⟨0, by simp [cube01, Fintype.mem_piFinset]⟩

theorem fourierCoeff_cube01 (ψ : AddChar (Fin r → ZMod 4) ℂ) :
    fourierCoeff (densityOfSubset (cube01 r)) ψ =
      ∏ i, (1 + (starRingEnd ℂ) (ψ (Pi.single i 1))) / 2 := by
  have hne : (cube01 r).Nonempty := cube01_nonempty
  have hsum : ∑ x ∈ cube01 r, (starRingEnd ℂ) (ψ x) =
      ∏ i, (1 + (starRingEnd ℂ) (ψ (Pi.single i 1))) := by
    calc ∑ x ∈ cube01 r, (starRingEnd ℂ) (ψ x)
        = ∑ x ∈ cube01 r,
            ∏ i, (starRingEnd ℂ) ((ψ (Pi.single i 1)) ^ (x i).val) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [char_apply_eq_prod, map_prod]
      _ = ∏ i, ∑ t ∈ ({0, 1} : Finset (ZMod 4)),
            (starRingEnd ℂ) ((ψ (Pi.single i 1)) ^ t.val) := by
          unfold cube01
          exact Finset.sum_prod_piFinset ({0, 1} : Finset (ZMod 4))
            (fun (i : Fin r) (t : ZMod 4) =>
              (starRingEnd ℂ) ((ψ (Pi.single i 1)) ^ t.val))
      _ = ∏ i, (1 + (starRingEnd ℂ) (ψ (Pi.single i 1))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.sum_pair (by decide : (0 : ZMod 4) ≠ 1),
            show ((1 : ZMod 4).val) = 1 from by decide]
          simp
  rw [fourierCoeff_densityOfSubset_apply hne, card_cube01, hsum]
  push_cast
  have hprod : ∏ i, ((1 + (starRingEnd ℂ) (ψ (Pi.single i 1))) / 2) =
      (∏ i, (1 + (starRingEnd ℂ) (ψ (Pi.single i 1)))) / (2 : ℂ) ^ r := by
    rw [Finset.prod_div_distrib]
    congr 1
    simp [Finset.prod_const, Fintype.card_fin]
  rw [hprod, div_eq_mul_inv, mul_comm]

/-- General moment: if the local factor moment equals `c`, the total
`k`-th moment over characters of the cube is `c ^ r`. -/
theorem sum_norm_fourierCoeff_cube01_pow {k : ℕ} {c : ℝ}
    (hc : ∑ w : Mu4, ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ k = c) :
    ∑ ψ : AddChar (Fin r → ZMod 4) ℂ,
        ‖fourierCoeff (densityOfSubset (cube01 r)) ψ‖ ^ k = c ^ r := by
  have hterm : ∀ ψ : AddChar (Fin r → ZMod 4) ℂ,
      ‖fourierCoeff (densityOfSubset (cube01 r)) ψ‖ ^ k =
        ∏ i, ‖(1 + (starRingEnd ℂ) (ψ (Pi.single i 1))) / 2‖ ^ k := by
    intro ψ
    rw [fourierCoeff_cube01, norm_prod, Finset.prod_pow]
  calc ∑ ψ : AddChar (Fin r → ZMod 4) ℂ,
          ‖fourierCoeff (densityOfSubset (cube01 r)) ψ‖ ^ k
      = ∑ ψ : AddChar (Fin r → ZMod 4) ℂ,
          ∏ i, ‖(1 + (starRingEnd ℂ) (ψ (Pi.single i 1))) / 2‖ ^ k :=
        Finset.sum_congr rfl fun ψ _ => hterm ψ
    _ = ∑ v : Fin r → Mu4,
          ∏ i, ‖(1 + (starRingEnd ℂ) ((charOfVals v) (Pi.single i 1))) / 2‖ ^ k :=
        (Equiv.sum_comp addCharEquivMu4.symm _).symm
    _ = ∑ v : Fin r → Mu4,
          ∏ i, ‖(1 + (starRingEnd ℂ) (v i).1) / 2‖ ^ k := by
        refine Finset.sum_congr rfl fun v _ => ?_
        exact Finset.prod_congr rfl fun i _ => by rw [charOfVals_single]
    _ = ∏ _i : Fin r, ∑ w : Mu4, ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ k :=
        (Fintype.prod_sum fun (_ : Fin r) (w : Mu4) =>
          ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ k).symm
    _ = c ^ r := by
        have hconst : (∏ _i : Fin r, ∑ w : Mu4, ‖(1 + (starRingEnd ℂ) w.1) / 2‖ ^ k) =
            ∏ _i : Fin r, c :=
          Finset.prod_congr rfl fun _ _ => hc
        rw [hconst]
        simp [Finset.prod_const, Fintype.card_fin]

theorem sum_norm_pow_four_cube01 :
    ∑ ψ : AddChar (Fin r → ZMod 4) ℂ,
        ‖fourierCoeff (densityOfSubset (cube01 r)) ψ‖ ^ 4 = (3 / 2) ^ r :=
  sum_norm_fourierCoeff_cube01_pow sum_mu4_factor_pow_four

theorem sum_norm_pow_six_cube01 :
    ∑ ψ : AddChar (Fin r → ZMod 4) ℂ,
        ‖fourierCoeff (densityOfSubset (cube01 r)) ψ‖ ^ 6 = (5 / 4) ^ r :=
  sum_norm_fourierCoeff_cube01_pow sum_mu4_factor_pow_six

/-- `¬dom^B` for the cube at `r = 18`: `specFourth ≤ 16 · (6th moment)`
(termwise, on the spectrum `‖μ̂‖ ≥ 1/4`), the total 4th moment is
`(3/2)¹⁸`, and `(6/5)¹⁸ ≥ 24`, so `compFourth = total - spec ≥ spec/2`. -/
theorem cube01_not_dom :
    ¬ compFourth (cube01 18) (1 / 4 : ℝ) <
      (1 / 2 : ℝ) * specFourth (cube01 18) (1 / 4 : ℝ) := by
  classical
  set X : Finset (Fin 18 → ZMod 4) := cube01 18 with hXdef
  have hQ4 := sum_norm_pow_four_cube01 (r := 18)
  have hQ6 := sum_norm_pow_six_cube01 (r := 18)
  have hsplit : specFourth X (1 / 4 : ℝ) + compFourth X (1 / 4 : ℝ) =
      ∑ ψ : AddChar (Fin 18 → ZMod 4) ℂ,
        ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 4 := by
    unfold specFourth compFourth
    exact Finset.sum_filter_add_sum_filter_not Finset.univ _ _
  have hspec_le : specFourth X (1 / 4 : ℝ) ≤
      16 * ∑ ψ : AddChar (Fin 18 → ZMod 4) ℂ,
        ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 6 := by
    unfold specFourth
    calc ∑ ψ ∈ Finset.univ.filter
            (fun ψ : AddChar (Fin 18 → ZMod 4) ℂ =>
              (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
            ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 4
        ≤ ∑ ψ ∈ Finset.univ.filter
            (fun ψ : AddChar (Fin 18 → ZMod 4) ℂ =>
              (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
            16 * ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 6 := by
          refine Finset.sum_le_sum fun ψ hψ => ?_
          have hge : (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) ψ‖ :=
            (Finset.mem_filter.mp hψ).2
          have hsq : (1 / 16 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 := by
            have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hge 2
            norm_num at h ⊢
            exact h
          have hnn : (0 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 4 :=
            pow_nonneg (norm_nonneg _) _
          have heq : ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 6 =
              ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 4 *
                ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 := by ring
          rw [heq]
          nlinarith [mul_le_mul_of_nonneg_left hsq hnn]
      _ = 16 * ∑ ψ ∈ Finset.univ.filter
            (fun ψ : AddChar (Fin 18 → ZMod 4) ℂ =>
              (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
            ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 6 := by
          rw [Finset.mul_sum]
      _ ≤ 16 * ∑ ψ : AddChar (Fin 18 → ZMod 4) ℂ,
            ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 6 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ψ _ _ => pow_nonneg (norm_nonneg _) _
  have hnum : (24 : ℝ) * (5 / 4) ^ 18 ≤ (3 / 2) ^ 18 := by norm_num
  intro hlt
  rw [hQ6] at hspec_le
  rw [hQ4] at hsplit
  linarith [hsplit, hspec_le, hnum, hlt]

/-! ## §E. Coordinate characters, trivial kernel, and regularity -/

noncomputable def mu4One : Mu4 := ⟨1, by simp [root4Finset]⟩

noncomputable def mu4I : Mu4 := ⟨Complex.I, by simp [root4Finset]⟩

/-- The `i`-th coordinate character `x ↦ I^(x i).val`, as `charOfVals`. -/
noncomputable def coordChar (i : Fin r) : AddChar (Fin r → ZMod 4) ℂ :=
  charOfVals fun j => if j = i then mu4I else mu4One

lemma coordChar_apply (i : Fin r) (x : Fin r → ZMod 4) :
    coordChar i x = Complex.I ^ (x i).val := by
  rw [coordChar, charOfVals_apply,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [mu4I]
  · intro j _ hji
    simp [hji, mu4One]

lemma norm_coordChar_sub_one_cases (i : Fin r) (x : Fin r → ZMod 4) :
    ‖coordChar i x - 1‖ = 0 ∨ ‖coordChar i x - 1‖ = Real.sqrt 2 ∨
      ‖coordChar i x - 1‖ = 2 := by
  have hcases : (x i).val = 0 ∨ (x i).val = 1 ∨ (x i).val = 2 ∨ (x i).val = 3 := by
    have hlt := ZMod.val_lt (x i)
    omega
  rw [coordChar_apply]
  rcases hcases with h | h | h | h
  · left
    rw [h]
    simp
  · right; left
    rw [h, pow_one]
    exact norm_I_sub_one
  · right; right
    rw [h, pow_two, Complex.I_mul_I]
    norm_num
  · right; left
    have h3 : Complex.I ^ 3 = -Complex.I := by
      simp [pow_succ, pow_two, Complex.I_mul_I]
    rw [h, h3]
    have heq : (-Complex.I - 1 : ℂ) = -(Complex.I + 1) := by ring
    rw [heq, norm_neg]
    exact norm_I_add_one

/-- `coordChar` has trivial coordinate kernel: `γᵢ y = 1 ∀i` forces `y = 0`.
This is the obstruction: no active character exists for this `γ`. -/
lemma eq_zero_of_mem_coordKer_coordChar {y : Fin r → ZMod 4}
    (hy : y ∈ coordKer coordChar) : y = 0 := by
  funext i
  have hi : coordChar i y = 1 := mem_coordKer.mp hy i
  rw [coordChar_apply] at hi
  have hlt := ZMod.val_lt (y i)
  have hcases : (y i).val = 0 ∨ (y i).val = 1 ∨ (y i).val = 2 ∨ (y i).val = 3 := by
    omega
  rcases hcases with h | h | h | h
  · exact (ZMod.val_eq_zero (y i)).mp h
  · rw [h, pow_one] at hi
    norm_num [Complex.ext_iff] at hi
  · rw [h, pow_two, Complex.I_mul_I] at hi
    norm_num [Complex.ext_iff] at hi
  · have h3 : Complex.I ^ 3 = -Complex.I := by
      simp [pow_succ, pow_two, Complex.I_mul_I]
    rw [h, h3] at hi
    norm_num [Complex.ext_iff] at hi

lemma bohrSet_coordChar_eq {R R' : ℝ}
    (hR : Real.sqrt 2 < R) (hR2 : R < 2) (hR' : Real.sqrt 2 < R') (hR'2 : R' < 2) :
    bohrSet (Finset.univ.image (coordChar (r := r))) R =
      bohrSet (Finset.univ.image (coordChar (r := r))) R' := by
  ext x
  have hiff : ∀ ψ ∈ Finset.univ.image (coordChar (r := r)),
      ‖ψ x - 1‖ ≤ R ↔ ‖ψ x - 1‖ ≤ R' := by
    intro ψ hψ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hψ
    rcases norm_coordChar_sub_one_cases i x with h | h | h <;> rw [h]
    · exact ⟨fun _ => by linarith [Real.sqrt_nonneg 2], fun _ => by
        linarith [Real.sqrt_nonneg 2]⟩
    · exact ⟨fun _ => hR'.le, fun _ => hR.le⟩
    · exact ⟨fun hh => by linarith, fun hh => by linarith⟩
  simp only [mem_bohrSet]
  exact ⟨fun h ψ hψ => (hiff ψ hψ).mp (h ψ hψ),
    fun h ψ hψ => (hiff ψ hψ).mpr (h ψ hψ)⟩

/-- `Bohr(image coordChar, 3/2)` is regular: for `δ ≤ 1/(100|Γ|) ≤ 1/100`
both `(1±δ)·(3/2)` stay in the gap `(√2, 2)` where the Bohr set is
constant (`‖γᵢx - 1‖ ∈ {0, √2, 2}`). -/
lemma isRegularBohr_coordChar
    (hΓ : 0 < ((Finset.univ.image (coordChar (r := r))).card : ℝ)) :
    IsRegularBohr (Finset.univ.image (coordChar (r := r))) (3 / 2) := by
  intro δ hδ0 hδle
  have hΓ1 : (1 : ℝ) ≤ ((Finset.univ.image (coordChar (r := r))).card : ℝ) := by
    have hpos : 0 < (Finset.univ.image (coordChar (r := r))).card := by
      exact_mod_cast hΓ
    exact_mod_cast hpos
  have hδ100 : δ ≤ 1 / 100 :=
    le_trans hδle (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100)
      (by nlinarith [hΓ1] :
        (100 : ℝ) ≤ 100 * ((Finset.univ.image (coordChar (r := r))).card : ℝ)))
  have hsqrt32 : Real.sqrt 2 < 3 / 2 := sqrt2_lt_three_halves
  have hminus1 : Real.sqrt 2 < (1 - δ) * (3 / 2) :=
    lt_of_lt_of_le sqrt2_lt_297 (by linarith)
  have hminus2 : (1 - δ) * (3 / 2) < 2 := by linarith
  have hplus1 : Real.sqrt 2 < (1 + δ) * (3 / 2) := by linarith
  have hplus2 : (1 + δ) * (3 / 2) < 2 := by linarith
  have eqminus := bohrSet_coordChar_eq (r := r) (R := (1 - δ) * (3 / 2)) (R' := 3 / 2)
    hminus1 hminus2 hsqrt32 (by norm_num)
  have eqplus := bohrSet_coordChar_eq (r := r) (R := 3 / 2) (R' := (1 + δ) * (3 / 2))
    hsqrt32 (by norm_num) hplus1 hplus2
  constructor
  · rw [eqminus]
    have hfac : 1 - 100 * δ *
        ((Finset.univ.image (coordChar (r := r))).card : ℝ) ≤ 1 := by
      have hnn : (0 : ℝ) ≤ 100 * δ *
          ((Finset.univ.image (coordChar (r := r))).card : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hδ0.le) (Nat.cast_nonneg _)
      linarith
    calc (1 - 100 * δ * ((Finset.univ.image (coordChar (r := r))).card : ℝ)) *
          ((bohrSet (Finset.univ.image (coordChar (r := r))) (3 / 2)).card : ℝ)
        ≤ 1 * ((bohrSet (Finset.univ.image (coordChar (r := r))) (3 / 2)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
      _ = ((bohrSet (Finset.univ.image (coordChar (r := r))) (3 / 2)).card : ℝ) :=
          one_mul _
  · rw [← eqplus]
    have hfac : (1 : ℝ) ≤ 1 + 100 * δ *
        ((Finset.univ.image (coordChar (r := r))).card : ℝ) := by
      have hnn : (0 : ℝ) ≤ 100 * δ *
          ((Finset.univ.image (coordChar (r := r))).card : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hδ0.le) (Nat.cast_nonneg _)
      linarith
    calc ((bohrSet (Finset.univ.image (coordChar (r := r))) (3 / 2)).card : ℝ)
        = 1 * ((bohrSet (Finset.univ.image (coordChar (r := r))) (3 / 2)).card : ℝ) :=
          (one_mul _).symm
      _ ≤ (1 + 100 * δ * ((Finset.univ.image (coordChar (r := r))).card : ℝ)) *
          ((bohrSet (Finset.univ.image (coordChar (r := r))) (3 / 2)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)

/-- The cube `X = {0,1}^r` lies in `Bohr(image coordChar, 3/2)`:
coordinates in `{0,1}` give `γᵢ x ∈ {1, I}`, of norm `0` or `√2≤3/2`. -/
lemma cube01_subset_bohr :
    cube01 r ⊆ bohrSet (Finset.univ.image (coordChar (r := r))) (3 / 2) := by
  intro x hx
  rw [mem_bohrSet]
  intro ψ hψ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hψ
  have hxi : x i = 0 ∨ x i = 1 := mem_cube01.mp hx i
  rw [coordChar_apply]
  rcases hxi with h | h
  · rw [h]
    simp only [show ((0 : ZMod 4).val) = 0 from rfl, pow_zero, sub_self, norm_zero]
    norm_num
  · rw [h]
    simp only [show ((1 : ZMod 4).val) = 1 from by decide, pow_one]
    rw [norm_I_sub_one]
    exact sqrt2_lt_three_halves.le

/-! ## §F. The counterexample: active characters do not exist -/

/-- No active character exists for `γ = coordChar` on `Fin r → ZMod 4`,
since `coordKer γ = {0}`. -/
theorem no_active_coordChar :
    ¬ ∃ χ : AddChar (Fin r → ZMod 4) ℂ, ∃ y ∈ coordKer coordChar, χ y ≠ 1 := by
  rintro ⟨χ, y, hy, hyχ⟩
  have hy0 : y = 0 := eq_zero_of_mem_coordKer_coordChar hy
  rw [hy0] at hyχ
  exact hyχ (AddChar.map_zero_eq_one χ)

/-- **Main result.** `FibreConditionalMeanLemma265 c₀ c₁` is false for
every `c₀ c₁` (in particular at `c₀ = 1/64, c₁ = 1/32`) when
instantiated at `G = Fin 18 → ZMod 4`: the setup
`γ = coordChar`, `ρ = 3/2`, `S = X = {0,1}¹⁸` satisfies every
hypothesis (regularity §E, `¬dom` §D, `X ⊆ Bohr` §E), but the
conclusion demands an active `χ`, which does not exist (§E). -/
theorem not_fibreConditionalMeanLemma265 (c₀ c₁ : ℝ) :
    ¬ FibreConditionalMeanLemma265 (G := Fin 18 → ZMod 4) c₀ c₁ := by
  intro hF
  have hΓposNat :
      0 < (Finset.univ.image (coordChar (r := 18))).card :=
    Finset.card_pos.mpr ⟨coordChar 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hdpos : (0 : ℝ) < ((Finset.univ.image (coordChar (r := 18))).card : ℝ) := by
    exact_mod_cast hΓposNat
  have hreg : IsRegularBohr (Finset.univ.image (coordChar (r := 18))) (3 / 2) :=
    isRegularBohr_coordChar hdpos
  have hres := hF (coordChar (r := 18)) (ρ := (3 / 2 : ℝ))
    (S := cube01 18) (X := cube01 18)
    (by norm_num) (by norm_num) hreg hdpos
    cube01_nonempty cube01_nonempty cube01_subset_bohr cube01_not_dom
  obtain ⟨χ, _τ, hact, _⟩ := hres
  exact no_active_coordChar ⟨χ, hact⟩

/-- Corollary: the same setup refutes `RelTransfer264 c₀ c₁` at
`G = Fin 18 → ZMod 4` for all `c₀ c₁`.  (In particular the conditional
theorem `relTransfer264_of_fibre265` of Sub300 is vacuous at this `G`;
the intended application must add hypotheses excluding this case.) -/
theorem not_relTransfer264_counterexample (c₀ c₁ : ℝ) :
    ¬ RelTransfer264 (G := Fin 18 → ZMod 4) c₀ c₁ := by
  intro hT
  have hΓposNat :
      0 < (Finset.univ.image (coordChar (r := 18))).card :=
    Finset.card_pos.mpr ⟨coordChar 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hdpos : (0 : ℝ) < ((Finset.univ.image (coordChar (r := 18))).card : ℝ) := by
    exact_mod_cast hΓposNat
  have hreg : IsRegularBohr (Finset.univ.image (coordChar (r := 18))) (3 / 2) :=
    isRegularBohr_coordChar hdpos
  have hres := hT (coordChar (r := 18)) (ρ := (3 / 2 : ℝ))
    (S := cube01 18) (X := cube01 18)
    (by norm_num) (by norm_num) hreg hdpos
    cube01_nonempty cube01_nonempty cube01_subset_bohr cube01_not_dom
  obtain ⟨χ, _ρ', _x', _τ, hact, _⟩ := hres
  exact no_active_coordChar ⟨χ, hact⟩

end Erdos787Analytic.Sub306FibreLemma
