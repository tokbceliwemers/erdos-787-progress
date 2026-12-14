import Erdos787Analytic.Sub569Relative

/- Bound the actual spectral dimension charged by the relative sampler.
   Here a,b describe the SIFTED sets, L₁,L₂ the original density losses. -/
namespace RootRelative569
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def newRank (L₁ L₂ ε : ℝ) (p r : ℕ) : ℕ :=
  ⌈10^10 * (p:ℝ)^2 * L₁ * L₂ * (r:ℝ)^2 / ε⌉₊ + 1

theorem sift_log {x a L : ℝ} {p : ℕ} (hp : 1 ≤ p) (hx : 0 < x)
    (hL : 1 ≤ L) (hl : Real.log x⁻¹ ≤ L) (ha : x^p / 4 ≤ a) :
    Real.log (4/a) ≤ 5 * (p:ℝ) * L ∧
    (⌈Real.log (2/a)⌉₊ : ℝ) ≤ 5 * (p:ℝ) * L := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpL : 1 ≤ (p:ℝ)*L := one_le_mul_of_one_le_of_one_le hp' hL
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h4 : Real.log (4/a) ≤ 4 * ((p:ℝ)*L) := by
    apply (Real.log_le_log (by positivity : 0 < 4/a)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) ha)).trans
    rw [show 4/(x^p/4)=2^4*(x⁻¹)^p by rw [inv_pow]; ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,Real.log_pow]
    norm_num
    rw [Real.log_inv] at hl
    linarith only [Real.log_two_lt_d9,hpL,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p)]
  refine ⟨by linarith,?_⟩
  have h2 := (Real.log_le_log (by positivity : 0 < 2/a)
    (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) ha'.le)).trans h4
  rcases le_total 0 (Real.log (2/a)) with h|h
  · linarith [Nat.ceil_lt_add_one h]
  · rw [Nat.ceil_eq_zero.mpr h,Nat.cast_zero]; positivity

theorem rank_le {a b x y L₁ L₂ ε z : ℝ} {p r : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hx : 0 < x) (hy : 0 < y) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hl₁ : Real.log x⁻¹ ≤ L₁) (hl₂ : Real.log y⁻¹ ≤ L₂)
    (ha : x^p / 4 ≤ a) (hb : y^p / 4 ≤ b)
    (hz : z ≤ logCost a b ε r) :
    ⌈8*(1+z)⌉₊ + 1 ≤ newRank L₁ L₂ ε p r := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hr' : 1 ≤ (r:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
  have ha' := (sift_log hp hx hL₁ hl₁ ha).2
  have hb' := (sift_log hp hy hL₂ hl₂ hb).1
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp' hL₁) hr'
  have h2 := one_le_mul_of_one_le_of_one_le hp' hL₂
  have h3 := one_le_mul_of_one_le_of_one_le h1 h2
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h5 : 0 < L₁ := by linarith
  have h6 : 0 < L₂ := by linarith
  unfold logCost at hz
  have hm := mul_le_mul_of_nonneg_left hb'
    (by positivity : 0 ≤ 24000000 * (⌈Real.log (2/a)⌉₊:ℝ) * (r:ℝ)^2 / ε + 2)
  have hm' : 24000000 * (⌈Real.log (2/a)⌉₊:ℝ) * (r:ℝ)^2 / ε + 2 ≤
      24000000 * (5 * (p:ℝ) * L₁) * (r:ℝ)^2 / ε + 2 := by gcongr
  have hbnd := hz.trans (add_le_add
    (hm.trans (mul_le_mul_of_nonneg_right hm' (by positivity))) h4)
  unfold newRank
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  apply (mul_le_mul_of_nonneg_left (add_le_add_right hbnd 1) (by norm_num : (0:ℝ) ≤ 8)).trans
  have hn := mul_le_mul_of_nonneg_right (hε₁.trans h1) (by positivity : 0 ≤ (p:ℝ)*L₂)
  field_simp
  linarith only [h3,hn,hε₁]

#print axioms rank_le
end
end RootRelative569
