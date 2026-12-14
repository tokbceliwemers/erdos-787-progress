import Mathlib

public section

namespace Erdos787Analytic

/-- The three-factor tilt used for one conditioned summand. -/
noncomputable def conditionedTiltPrefactor
    (P P₀ B A₀ C Q : ℝ) : ℝ :=
  B ^ (1 / P) *
    (A₀ * B ^ (1 - 1 / P)) ^ (1 / P₀) *
    (C ^ (1 / P) * Q) ^ (1 - 1 / P₀)

/-- The first and second moment orders are related by P₀=kP.  The assumptions
are exactly the cap and lower-tilt hypotheses used in §1.3. -/
theorem conditionedTiltPrefactor_le_exp_mul_Q
    (k : ℕ) {P B A₀ C Q : ℝ}
    (hk : 3 ≤ k) (hP : 1 ≤ P)
    (hB : 1 ≤ B) (hBcap : B ≤ Real.exp (P / 4))
    (hA₀ : 0 ≤ A₀) (hABcap : A₀ * B ≤ Real.exp ((k : ℝ) * P / 4))
    (hC : 1 ≤ C) (hCcap : C ≤ Real.exp (P / 4))
    (hQ : Real.exp (-((k : ℝ) * P) / 4) ≤ Q) :
    conditionedTiltPrefactor P ((k : ℝ) * P) B A₀ C Q ≤
      Real.exp 1 * Q := by
  let P₀ : ℝ := (k : ℝ) * P
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hkR3 : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hPR : 0 < P := by linarith
  have hP₀ : 0 < P₀ := by
    dsimp [P₀]
    positivity
  have hP₀one : 1 ≤ P₀ := by
    dsimp [P₀]
    nlinarith [hkR3, hP]
  have hQpos : 0 < Q := lt_of_lt_of_le (Real.exp_pos _) hQ
  have hβpos : 0 < 1 / P₀ := by positivity
  have hβle : 1 / P₀ ≤ 1 := (div_le_one hP₀).2 hP₀one
  have hγnonneg : 0 ≤ 1 - 1 / P₀ := sub_nonneg.mpr hβle
  have hγle : 1 - 1 / P₀ ≤ 1 := by linarith [hβpos]
  have hαpos : 0 < 1 / P := by positivity
  have hBroot : B ^ (1 / P) ≤ Real.exp (1 / 4) := by
    calc
      B ^ (1 / P) ≤ Real.exp (P / 4) ^ (1 / P) :=
        Real.rpow_le_rpow (by linarith) hBcap (by positivity)
      _ = Real.exp (1 / 4) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        field_simp [ne_of_gt hPR]
  have hBpow : B ^ (1 - 1 / P) ≤ B := by
    calc
      B ^ (1 - 1 / P) ≤ B ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB (by linarith [hαpos])
      _ = B := by rw [Real.rpow_one]
  have hAtilt : A₀ * B ^ (1 - 1 / P) ≤ Real.exp (P₀ / 4) := by
    have hmul := mul_le_mul_of_nonneg_left hBpow hA₀
    calc
      A₀ * B ^ (1 - 1 / P) ≤ A₀ * B := hmul
      _ ≤ Real.exp (P₀ / 4) := by simpa [P₀] using hABcap
  have hAroot : (A₀ * B ^ (1 - 1 / P)) ^ (1 / P₀) ≤
      Real.exp (1 / 4) := by
    calc
      (A₀ * B ^ (1 - 1 / P)) ^ (1 / P₀) ≤
          Real.exp (P₀ / 4) ^ (1 / P₀) :=
        Real.rpow_le_rpow
          (mul_nonneg hA₀ (Real.rpow_nonneg (by linarith) _)) hAtilt (by positivity)
      _ = Real.exp (1 / 4) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        field_simp [ne_of_gt hP₀]
  have hCroot : C ^ (1 / P) ≤ Real.exp (1 / 4) := by
    calc
      C ^ (1 / P) ≤ Real.exp (P / 4) ^ (1 / P) :=
        Real.rpow_le_rpow (by linarith) hCcap (by positivity)
      _ = Real.exp (1 / 4) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        field_simp [ne_of_gt hPR]
  have hCrootγ : (C ^ (1 / P)) ^ (1 - 1 / P₀) ≤
      Real.exp (1 / 4) := by
    have hExpQuarter : 1 ≤ Real.exp (1 / 4) := by
      have := Real.add_one_le_exp (1 / 4)
      linarith
    calc
      (C ^ (1 / P)) ^ (1 - 1 / P₀) ≤
          Real.exp (1 / 4) ^ (1 - 1 / P₀) :=
        Real.rpow_le_rpow
          (Real.rpow_nonneg (by linarith) _) hCroot hγnonneg
      _ ≤ Real.exp (1 / 4) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hExpQuarter hγle
      _ = Real.exp (1 / 4) := by rw [Real.rpow_one]
  have hQinv : Q ^ (-1 / P₀) ≤ Real.exp (1 / 4) := by
    calc
      Q ^ (-1 / P₀) ≤ Real.exp (-P₀ / 4) ^ (-1 / P₀) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hQ (by
          have hneg : (-1 : ℝ) / P₀ = -(1 / P₀) := by ring
          rw [hneg]
          exact neg_nonpos.mpr hβpos.le)
      _ = Real.exp (1 / 4) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        field_simp [ne_of_gt hP₀]
  have hQsplit : Q ^ (1 - 1 / P₀) = Q * Q ^ (-1 / P₀) := by
    rw [show (1 - 1 / P₀ : ℝ) = 1 + (-1 / P₀) by ring,
      Real.rpow_add hQpos, Real.rpow_one]
  have hCQ : (C ^ (1 / P) * Q) ^ (1 - 1 / P₀) ≤
      Real.exp (1 / 2) * Q := by
    calc
      (C ^ (1 / P) * Q) ^ (1 - 1 / P₀) =
          (C ^ (1 / P)) ^ (1 - 1 / P₀) * Q ^ (1 - 1 / P₀) :=
        Real.mul_rpow (Real.rpow_nonneg (by linarith) _) hQpos.le
      _ = (C ^ (1 / P)) ^ (1 - 1 / P₀) * (Q * Q ^ (-1 / P₀)) := by
        rw [hQsplit]
      _ ≤ Real.exp (1 / 4) * (Q * Real.exp (1 / 4)) := by
        gcongr
      _ = Real.exp (1 / 2) * Q := by
        calc
          Real.exp (1 / 4) * (Q * Real.exp (1 / 4)) =
              (Real.exp (1 / 4) * Real.exp (1 / 4)) * Q := by ring
          _ = Real.exp (1 / 2) * Q := by
              rw [← Real.exp_add]
              congr 2 <;> ring
  unfold conditionedTiltPrefactor
  calc
    B ^ (1 / P) * (A₀ * B ^ (1 - 1 / P)) ^ (1 / P₀) *
        (C ^ (1 / P) * Q) ^ (1 - 1 / P₀) ≤
      Real.exp (1 / 4) * Real.exp (1 / 4) * (Real.exp (1 / 2) * Q) := by
        gcongr
    _ = Real.exp 1 * Q := by
      have hExp : Real.exp (1 / 4) * Real.exp (1 / 4) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1 <;> ring
      calc
        Real.exp (1 / 4) * Real.exp (1 / 4) * (Real.exp (1 / 2) * Q) =
            (Real.exp (1 / 4) * Real.exp (1 / 4) * Real.exp (1 / 2)) * Q := by ring
        _ = Real.exp 1 * Q := by rw [hExp]

/-- Exact logarithmic parameter identities for s and w. -/
noncomputable def conditionedS (k : ℕ) : ℝ :=
  2 + 1 / Real.log (2 * (k : ℝ))

noncomputable def conditionedW (k : ℕ) : ℝ :=
  4 / conditionedS k - 1

noncomputable def conditionedG (k : ℕ) : ℝ :=
  1 + 1 / (100 * (k : ℝ))

/-- The actual k-dependent interpolation exponent satisfies the bounds used
to price the two centred factors. -/
theorem conditioned_exponent_budget (k : ℕ) (hk : 3 ≤ k) :
    1 / 3 ≤ conditionedW k ∧
    conditionedW k ≤ 1 ∧
    (k : ℝ) ^ (2 - 2 * conditionedW k) ≤ Real.exp 2 := by
  let K : ℝ := (k : ℝ)
  let L : ℝ := Real.log (2 * K)
  have hK : 3 ≤ K := by
    dsimp [K]
    exact_mod_cast hk
  have hKpos : 0 < K := by linarith
  have hargpos : 0 < 2 * K := by positivity
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlogone : 1 ≤ L := by
    dsimp [L]
    apply (Real.le_log_iff_exp_le hargpos).2
    nlinarith
  have hLpos : 0 < L := by linarith
  have hden : 0 < 2 * L + 1 := by linarith
  have hLdef : L = Real.log (2 * K) := rfl
  have hwformula : conditionedW k = (2 * L - 1) / (2 * L + 1) := by
    dsimp [conditionedW, conditionedS]
    rw [← hLdef]
    field_simp [ne_of_gt hLpos]
    <;> ring
  have hwlow : 1 / 3 ≤ conditionedW k := by
    rw [hwformula]
    apply (le_div_iff₀ hden).2
    nlinarith [hlogone]
  have hwhigh : conditionedW k ≤ 1 := by
    rw [hwformula]
    apply (div_le_one hden).2
    linarith
  have hlogK : Real.log K ≤ L := by
    dsimp [L]
    apply Real.log_le_log hKpos
    nlinarith
  have hexpform : 2 - 2 * conditionedW k = 4 / (2 * L + 1) := by
    rw [hwformula]
    field_simp [ne_of_gt hden]
    <;> ring
  have hexpArgument : (2 - 2 * conditionedW k) * Real.log K ≤ 2 := by
    rw [hexpform]
    have hfrac : 4 * L / (2 * L + 1) ≤ 2 := by
      apply (div_le_iff₀ hden).2
      nlinarith [hLpos]
    have hmul : (4 / (2 * L + 1)) * Real.log K ≤
        (4 / (2 * L + 1)) * L :=
      mul_le_mul_of_nonneg_left hlogK (by positivity)
    have heq : (4 / (2 * L + 1)) * L = 4 * L / (2 * L + 1) := by ring
    linarith
  have hpow : K ^ (2 - 2 * conditionedW k) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hKpos]
    apply Real.exp_le_exp.mpr
    nlinarith [hexpArgument]
  exact ⟨hwlow, hwhigh, hpow⟩

/-- The elementary G-factor is at most e^1 for all m≤k. -/
theorem conditioned_G_pow_le_exp
    (k m : ℕ) (hk : 3 ≤ k) (hm : m ≤ k) :
    conditionedG k ^ m ≤ Real.exp 1 := by
  have hkpos : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hGone : 1 ≤ conditionedG k := by
    dsimp [conditionedG]
    have hkpos' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hterm : 0 ≤ 1 / (100 * (k : ℝ)) := by positivity
    linarith
  have hGexp : conditionedG k ≤ Real.exp (1 / (100 * (k : ℝ))) := by
    dsimp [conditionedG]
    simpa [add_comm] using Real.add_one_le_exp (1 / (100 * (k : ℝ)))
  have hpowR := Real.rpow_le_rpow (le_trans zero_le_one hGone) hGexp
    (by positivity : 0 ≤ (k : ℝ))
  have hpowN : conditionedG k ^ k ≤
      (Real.exp (1 / (100 * (k : ℝ)))) ^ k := by
    simpa only [Real.rpow_natCast] using hpowR
  have hexpPow :
      (Real.exp (1 / (100 * (k : ℝ)))) ^ k =
        Real.exp (1 / 100) := by
    calc
      (Real.exp (1 / (100 * (k : ℝ)))) ^ k =
          (Real.exp (1 / (100 * (k : ℝ)))) ^ (k : ℝ) := by
            rw [Real.rpow_natCast]
      _ = Real.exp ((1 / (100 * (k : ℝ))) * (k : ℝ)) := by
            rw [← Real.exp_mul]
      _ = Real.exp (1 / 100) := by
            congr 1
            field_simp [ne_of_gt hkpos]
  have hpowmk : conditionedG k ^ m ≤ conditionedG k ^ k :=
    pow_le_pow_right₀ hGone hm
  calc
    conditionedG k ^ m ≤ conditionedG k ^ k := hpowmk
    _ ≤ Real.exp (1 / 100) := by rw [← hexpPow]; exact hpowN
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)

/-- A bound for the other factor, using only 2G≤3 and 0≤2(1-w)≤2. -/
theorem conditioned_twoG_rpow_le_nine
    (k : ℕ) (hk : 3 ≤ k) :
    (2 * conditionedG k) ^ (2 * (1 - conditionedW k)) ≤ 9 := by
  have hkR : 1 ≤ (k : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k)
  have hrecip : 1 / (100 * (k : ℝ)) ≤ 1 / 100 := by
    apply (div_le_div_iff₀ (by positivity : 0 < 100 * (k : ℝ))
      (by norm_num : (0 : ℝ) < 100)).2
    nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
  have hGcap : conditionedG k ≤ 101 / 100 := by
    dsimp [conditionedG]
    linarith [hrecip]
  have h2Gcap : 2 * conditionedG k ≤ 3 := by
    linarith [hGcap]
  have h2Gone : 1 ≤ 2 * conditionedG k := by
    have hkpos' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hterm : 0 ≤ 1 / (100 * (k : ℝ)) := by positivity
    have : 1 ≤ conditionedG k := by
      dsimp [conditionedG]
      linarith
    linarith
  have hwlow := (conditioned_exponent_budget k hk).1
  have hwhigh := (conditioned_exponent_budget k hk).2.1
  have hrle : 2 * (1 - conditionedW k) ≤ 2 := by linarith
  calc
    (2 * conditionedG k) ^ (2 * (1 - conditionedW k)) ≤
        (2 * conditionedG k) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2Gone hrle
    _ ≤ 3 ^ (2 : ℝ) :=
      Real.rpow_le_rpow (le_trans zero_le_one h2Gone) h2Gcap (by norm_num)
    _ = 9 := by norm_num

/-- The coefficient c chosen in §1.3 is small enough that
c^w ≤ 1/(36 e^4), once w≥1/3. -/
theorem conditioned_c_rpow_le
    {c w : ℝ}
    (hc : 0 ≤ c)
    (hw : 1 / 3 ≤ w)
    (hcsmall : c ≤ (1 / (36 * Real.exp 4)) ^ 3) :
    c ^ w ≤ 1 / (36 * Real.exp 4) := by
  let a : ℝ := 1 / (36 * Real.exp 4)
  have haPos : 0 < a := by
    dsimp [a]
    positivity
  have hexp4 : 1 ≤ Real.exp 4 := by
    have h := Real.add_one_le_exp 4
    linarith
  have haLe : a ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity : 0 < 36 * Real.exp 4)).2
    nlinarith
  have hwpos : 0 < w := by linarith
  have hmul : 1 ≤ 3 * w := by nlinarith
  have ha3 : (a ^ 3 : ℝ) ≤ 1 := by
    have hprod := mul_nonneg (sub_nonneg.mpr haLe) (by positivity : 0 ≤ 1 + a + a ^ 2)
    nlinarith [hprod]
  calc
    c ^ w ≤ (a ^ 3) ^ w :=
      Real.rpow_le_rpow hc hcsmall (by linarith)
    _ = a ^ (3 * w) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul haPos.le 3 w).symm
    _ ≤ a ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' haPos.le haLe (by norm_num) hmul
    _ = a := by rw [Real.rpow_one]

/-- Exact numeric version of the conditioned centred-summand budget. The
geometric graph caps are hypotheses; this lemma only prices them. -/
theorem conditioned_numeric_summand_budget
    (k m : ℕ) {P B A₀ C Q c : ℝ}
    (hk : 3 ≤ k) (hm : m ≤ k) (hP : 1 ≤ P)
    (hB : 1 ≤ B) (hBcap : B ≤ Real.exp (P / 4))
    (hA₀ : 0 ≤ A₀) (hABcap : A₀ * B ≤ Real.exp ((k : ℝ) * P / 4))
    (hC : 1 ≤ C) (hCcap : C ≤ Real.exp (P / 4))
    (hQ : Real.exp (-((k : ℝ) * P) / 4) ≤ Q)
    (hc : 0 ≤ c)
    (hcsmall : c ≤ (1 / (36 * Real.exp 4)) ^ 3) :
    conditionedTiltPrefactor P ((k : ℝ) * P) B A₀ C Q *
      conditionedG k ^ m *
      (2 * conditionedG k) ^ (2 * (1 - conditionedW k)) *
      (c * (k : ℝ) ^ (-2 : ℝ)) ^ conditionedW k ≤
        Q / (4 * (k : ℝ) ^ 2) := by
  let K : ℝ := (k : ℝ)
  let w : ℝ := conditionedW k
  let δ : ℝ := c * K ^ (-2 : ℝ)
  have hKpos : 0 < K := by
    dsimp [K]
    exact_mod_cast (show 0 < k by omega)
  have hK2pos : 0 < K ^ 2 := by positivity
  have hpref := conditionedTiltPrefactor_le_exp_mul_Q
    k hk hP hB hBcap hA₀ hABcap hC hCcap hQ
  have hparam := conditioned_exponent_budget k hk
  have hG := conditioned_G_pow_le_exp k m hk hm
  have htwoG := conditioned_twoG_rpow_le_nine k hk
  have hcW := conditioned_c_rpow_le hc hparam.1 hcsmall
  have hKpow := hparam.2.2
  have hGge1 : 1 ≤ conditionedG k := by
    have hkR' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hterm : 0 ≤ 1 / (100 * (k : ℝ)) := by positivity
    dsimp [conditionedG]
    linarith
  have hGmNonneg : 0 ≤ conditionedG k ^ m :=
    pow_nonneg (le_trans zero_le_one hGge1) _
  have h2GNonneg : 0 ≤ (2 * conditionedG k) ^ (2 * (1 - w)) :=
    Real.rpow_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one hGge1)) _
  have hDeltaKNonneg : 0 ≤ δ ^ w * K ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by
      dsimp [δ, K]
      positivity) _) (sq_nonneg K)
  have hδnonneg : 0 ≤ δ := by
    dsimp [δ, K]
    positivity
  have hδidentity : δ ^ w * K ^ 2 = c ^ w * K ^ (2 - 2 * w) := by
    change (c * K ^ (-2 : ℝ)) ^ w * K ^ 2 = c ^ w * K ^ (2 - 2 * w)
    rw [Real.mul_rpow hc (Real.rpow_nonneg hKpos.le _)]
    rw [← Real.rpow_mul hKpos.le (-2) _]
    rw [mul_assoc]
    rw [← Real.rpow_natCast]
    calc
      c ^ w * (K ^ (-2 * w) * K ^ (2 : ℝ)) =
          c ^ w * K ^ ((-2 * w) + (2 : ℝ)) :=
        congrArg (fun z : ℝ => c ^ w * z)
          ((Real.rpow_add hKpos (-2 * w) (2 : ℝ)).symm)
      _ = c ^ w * K ^ (2 - 2 * w) := by congr 1 <;> ring
  have hδK :
      δ ^ w * K ^ 2 ≤
        (1 / (36 * Real.exp 4)) * Real.exp 2 := by
    rw [hδidentity]
    exact mul_le_mul hcW hKpow (Real.rpow_nonneg hKpos.le _) (by positivity)
  have hScale :
      conditionedG k ^ m *
        (2 * conditionedG k) ^ (2 * (1 - w)) *
        (δ ^ w * K ^ 2) ≤
          Real.exp 1 * 9 *
            ((1 / (36 * Real.exp 4)) * Real.exp 2) := by
    calc
      conditionedG k ^ m *
          (2 * conditionedG k) ^ (2 * (1 - w)) *
          (δ ^ w * K ^ 2) =
          (conditionedG k ^ m *
            (2 * conditionedG k) ^ (2 * (1 - w))) *
            (δ ^ w * K ^ 2) := by ring
      _ ≤ (conditionedG k ^ m * 9) * (δ ^ w * K ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htwoG hGmNonneg) hDeltaKNonneg
      _ ≤ (Real.exp 1 * 9) * (δ ^ w * K ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hG (by norm_num)) hDeltaKNonneg
      _ ≤ (Real.exp 1 * 9) *
          ((1 / (36 * Real.exp 4)) * Real.exp 2) :=
        mul_le_mul_of_nonneg_left hδK (by positivity)
      _ = Real.exp 1 * 9 *
          ((1 / (36 * Real.exp 4)) * Real.exp 2) := by ring
  have htotal :
      conditionedTiltPrefactor P (K * P) B A₀ C Q *
      conditionedG k ^ m *
      (2 * conditionedG k) ^ (2 * (1 - w)) *
      δ ^ w * K ^ 2 ≤ Q / 4 := by
    have hQpos : 0 < Q := lt_of_lt_of_le (Real.exp_pos _) hQ
    have hScaleNonneg : 0 ≤ conditionedG k ^ m *
        (2 * conditionedG k) ^ (2 * (1 - w)) * (δ ^ w * K ^ 2) :=
      mul_nonneg (mul_nonneg hGmNonneg h2GNonneg) hDeltaKNonneg
    calc
      conditionedTiltPrefactor P (K * P) B A₀ C Q *
          conditionedG k ^ m *
          (2 * conditionedG k) ^ (2 * (1 - w)) *
          δ ^ w * K ^ 2 =
        conditionedTiltPrefactor P (K * P) B A₀ C Q *
          (conditionedG k ^ m *
            (2 * conditionedG k) ^ (2 * (1 - w)) *
            (δ ^ w * K ^ 2)) := by ring
      _ ≤ (Real.exp 1 * Q) *
          (Real.exp 1 * 9 *
            ((1 / (36 * Real.exp 4)) * Real.exp 2)) :=
        mul_le_mul hpref hScale hScaleNonneg (by positivity)
      _ = Q / 4 := by
        have hExp : Real.exp 1 * Real.exp 1 * Real.exp 2 = Real.exp 4 := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1 <;> norm_num
        calc
          (Real.exp 1 * Q) *
              (Real.exp 1 * 9 *
                ((1 / (36 * Real.exp 4)) * Real.exp 2)) =
              Q * (9 * (Real.exp 1 * Real.exp 1 * Real.exp 2) /
                (36 * Real.exp 4)) := by ring
          _ = Q * (9 * Real.exp 4 / (36 * Real.exp 4)) := by rw [hExp]
          _ = Q / 4 := by
            field_simp [ne_of_gt (Real.exp_pos (4 : ℝ))]
            <;> ring
  have htotal' :
      conditionedTiltPrefactor P (K * P) B A₀ C Q *
      conditionedG k ^ m *
      (2 * conditionedG k) ^ (2 * (1 - w)) *
      δ ^ w ≤ Q / (4 * K ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * K ^ 2)).2
    have htotalScaled :=
      mul_le_mul_of_nonneg_right htotal (by norm_num : (0 : ℝ) ≤ 4)
    calc
      (conditionedTiltPrefactor P (K * P) B A₀ C Q *
        conditionedG k ^ m *
        (2 * conditionedG k) ^ (2 * (1 - w)) * δ ^ w) * (4 * K ^ 2) =
        (conditionedTiltPrefactor P (K * P) B A₀ C Q *
        conditionedG k ^ m *
        (2 * conditionedG k) ^ (2 * (1 - w)) * δ ^ w * K ^ 2) * 4 := by ring
      _ ≤ (Q / 4) * 4 := htotalScaled
      _ = Q := by ring
  simpa [K, w, δ] using htotal'

end Erdos787Analytic
