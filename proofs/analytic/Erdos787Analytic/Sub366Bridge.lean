import Erdos787Analytic.Sub233Assembly
import Erdos787Analytic.Sub262AssemblyB
import Erdos787Analytic.Sub302KmAssembly

/- Local companion to the audit through Sub364.
   Adapted from Sub233 and Sub262. No capstone record is assumed.
   The two inputs here are genuinely separate: a restricted integer Roth bound
   and the weighted inequality at sufficiently large produced scales. -/
open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal Erdos787Analytic.Sub233Assembly
open Erdos787Analytic.Sub302KmAssembly
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub366Bridge
set_option maxRecDepth 8192

theorem hp1_restricted {C230 : ℝ} {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hC : 0 < C230) (hKM : KMInput230le265 C230) (hk2 : 2 ≤ kf)
    (hbudget : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  classical
  set S : Finset (ZMod N) := X''.image f with hSdef
  have hk1 : 1 ≤ kf := by omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  -- Sub215 density at `N`: `(1/(17·Dd⁴))·N ≤ |S|`.
  have hdens : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ) := Sub215FourierPair.density_of_produced215 hprod
  have h17pos : (0 : ℝ) < 17 * (Sub69MdblBound.Dd kf) ^ 4 := by positivity
  have hSposR : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (one_div_pos.mpr h17pos) hNposR) hdens
  have hScard_le_N : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  -- `2N/|S| ≤ 34·Dd⁴`.
  have hNle : (N : ℝ) ≤ (S.card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
    have hdens' : (N : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (S.card : ℝ) := by
      rwa [one_div, inv_mul_eq_div] at hdens
    exact (div_le_iff₀ h17pos).mp hdens'
  have hαbound : 2 * (N : ℝ) / (S.card : ℝ)
      ≤ 34 * (Sub69MdblBound.Dd kf) ^ 4 := by
    rw [div_le_iff₀ hSposR]
    have h2 := mul_le_mul_of_nonneg_left hNle (show (0 : ℝ) ≤ 2 by norm_num)
    linarith [h2]
  -- `log(2/α_N) ≤ 1000·log kf + 3000`.
  have hDd_le_Mdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
    have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [heq]
    linarith [hDdpos.le]
  have hlogDd : Real.log (Sub69MdblBound.Dd kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    le_trans (Real.log_le_log hDdpos hDd_le_Mdbl)
      (Sub166AssemblyScale.log_Mdbl_le_166 kf hk2)
  have hlogα_le : Real.log (2 * (N : ℝ) / (S.card : ℝ))
      ≤ 1000 * Real.log (kf : ℝ) + 3000 := by
    have hstep1 : Real.log (2 * (N : ℝ) / (S.card : ℝ))
        ≤ Real.log (34 * (Sub69MdblBound.Dd kf) ^ 4) :=
      Real.log_le_log (by positivity) hαbound
    have hstep2 : Real.log (34 * (Sub69MdblBound.Dd kf) ^ 4)
        = Real.log 34 + 4 * Real.log (Sub69MdblBound.Dd kf) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'), Real.log_pow]
      push_cast
      ring
    have hlog34 : Real.log 34 ≤ 33 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 34 by norm_num)
      linarith
    linarith [hstep1, hstep2.le, hlogDd, hlog34]
  have hlogα_nn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hSposR]
    linarith [hScard_le_N, hNposR.le]
  -- KM at the representatives, `M = N`.
  set T : Finset ℤ := S.image (fun z => ((z.val : ℤ))) with hTdef
  have hTcard : T.card = S.card := card_reps233 S
  have hTpos : 0 < T.card := by
    rw [hTcard]
    exact_mod_cast hSposR
  have hKMapp := hKM N T (reps_subset_Icc233 S) hTpos (by
    rw [hTcard]; exact_mod_cast hScard_le_N)
  rw [hTcard] at hKMapp
  have htrans : midRepInt233 T ≤ Sub44Propagation.midRepSum44 S :=
    midRepInt233_reps_le_midRepSum44 S
  -- Exponent budget.
  have hpowle : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12
      ≤ (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
    pow_le_pow_left₀ hlogα_nn hlogα_le 12
  have hCpow : C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12
      ≤ 363 * (kf : ℝ) - 3 :=
    le_trans (mul_le_mul_of_nonneg_left hpowle hC.le) (by linarith [hbudget])
  have hexp_ge : Real.exp (-(363 * (kf : ℝ) - 3))
      ≤ Real.exp (-(C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) :=
    Real.exp_le_exp.mpr (neg_le_neg hCpow)
  have hfactor : (1 : ℝ) / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Real.exp (-(C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    refine le_trans ?_ hexp_ge
    have heq : Real.exp (-(363 * (kf : ℝ) - 3))
        = Real.exp 3 / Real.exp (363 * (kf : ℝ)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [heq, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    have hE3 : (4 : ℝ) ≤ Real.exp 3 := by
      have h := Real.add_one_le_exp (3 : ℝ)
      linarith
    nlinarith [Real.exp_pos (363 * (kf : ℝ)), hE3]
  calc ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      = (S.card : ℝ) ^ 2 * ((1 : ℝ) / (8 * Real.exp (363 * (kf : ℝ)))) := by
        rw [div_eq_mul_one_div]
    _ ≤ (S.card : ℝ) ^ 2
          * Real.exp (-(C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) :=
        mul_le_mul_of_nonneg_left hfactor (pow_nonneg (Nat.cast_nonneg _) 2)
    _ ≤ midRepInt233 T := hKMapp
    _ ≤ Sub44Propagation.midRepSum44 S := htrans

def WeightedAt (kf : ℕ) : Prop :=
  ∀ (X Y : Finset ℤ) (d : ℕ),
    Sub39FinalAssembly.ThresholdData kf X Y d →
    oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) →
    ∀ (Y0 Xp : Finset ℤ),
      Y0 ⊆ Y →
      (∀ y ∈ Y0, y + y ∉ Y) →
      Xp ⊆ Y0 ∩ X →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      (∀ a ∈ Xp, a + a ∉ Y) →
      Xp.Nonempty →
      oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
          * (Xp.card : ℝ) →
      ∀ (N : ℕ) [NeZero N] (X'' : Finset ℤ) (f : ℤ → ZMod N),
        X'' ⊆ Xp →
        ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        4 * (2 • Xp - 2 • Xp).card < N →
        N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 →
        ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) →
        Odd N →
        ∀ r : ℕ, 1 ≤ r → r < kf →
          (2 * Sub44Propagation.tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) (r + 1))
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
          ≤ ∑ y ∈ goodPrefixes (X''.image f)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r,
              ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)

theorem counting_restricted {C230 : ℝ} (hC : 0 < C230)
    (hKM : KMInput230le265 C230) {kf : ℕ} (hFibre : WeightedAt kf)
    (hbudget : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ)) :
    CountingInputProd233 kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
  have _hinst := instN
  have hk2 : 2 ≤ kf := (Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  refine ⟨hp1_restricted hC hKM hk2 hbudget hprod, ?_⟩
  exact hFibre X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble
    hXpdiag hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd

theorem eventual_count {C : ℝ} (hc : 0 < C) (hKM : KMInput230le265 C)
    (hw : ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf) :
    ∃ K0 : ℕ, ∀ kf ≥ K0, CountingInputProd233 kf := by
  obtain ⟨W, hw⟩ := hw
  obtain ⟨U, hu⟩ := exists_kf0_km233 hc
  refine ⟨max W U, fun k hk => ?_⟩
  exact counting_restricted hc hKM (hw k ((le_max_left _ _).trans hk))
    (hu k ((le_max_right _ _).trans hk))

theorem host_bound_posAtScale {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → CountingInputProd233 kf)
    {X0 : ℝ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      K0 ≤ Nat.floor (oneThirteenthScale x))
    {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    (hlogA : X0 ≤ Real.log (A.card : ℝ)) :
    (1 / 3200 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  obtain ⟨hx640, hx61, hkf0le⟩ :=
    hX0 (Real.log (A.card : ℝ)) hlogA
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hMbound : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A →
      (S.card : ℝ) ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) :=
    fun S hsub hfree => by
      exact_mod_cast Sub200Close.card_le_hostMaxOfHost200 hsub hfree
  have hfloor_le : (1 / 800 : ℝ)
        * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x))
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact nearAmbient233 (A := A)
      (c := 1 / 800) (Mr := ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ))
      hApos hx640 hx61 (by norm_num) (by norm_num) hMbound hlt
      (hU _ hkf0le)
  have hxpos : (0 : ℝ) < x := by linarith
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx640
  have hmain := sub3_scaled_lower_bound_of_at_floor
    (c := (1 / 800 : ℝ)) (x := x)
    (M := ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) (C := (1 / 1024 : ℝ))
    (by norm_num) hxpos hy hx61.2.1 (by norm_num) (by norm_num) hfloor_le
  have heq : ((1 / 800 : ℝ) / 4) = 1 / 3200 := by norm_num
  rw [heq] at hmain
  exact hmain


theorem host_bound_realAtScale {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → CountingInputProd233 kf)
    {X0 : ℝ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      K0 ≤ Nat.floor (oneThirteenthScale x))
    {A : Finset ℝ} (hlogA : X0 + 2 ≤ Real.log (A.card : ℝ)) :
    (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub206RationalProj.hostMaxReal A : ℕ) : ℝ) := by
  have hX0640k : 640000 ≤ X0 := (hX0 X0 le_rfl).1
  obtain ⟨P, B, _hPpos, hBcard, hBpos, hBeq, hPle, hPcard, hPsize, hAle⟩ :=
    Sub206RationalProj.exists_int_host_transfer_uncond206 A
  -- `n ≥ 3`, hence `|B| ≥ 1`.
  have hnR : (0 : ℝ) < (A.card : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : (A.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hn0] at hlogA
    simp at hlogA
    linarith
  have hn3 : 3 ≤ A.card := by
    have h2 : (2 : ℝ) ≤ Real.log (A.card : ℝ) := by linarith
    have hexp2 : Real.exp 2 ≤ (A.card : ℝ) :=
      (Real.le_log_iff_exp_le hnR).mp h2
    have h3le : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h3R : (3 : ℝ) ≤ (A.card : ℝ) := le_trans h3le hexp2
    exact_mod_cast h3R
  have hmpos : 0 < B.card := by
    rw [hBcard]
    omega
  have hmn : B.card ≤ A.card := by
    rw [hBcard, hPcard]
    exact max_le (Finset.card_le_card (Sub206RationalProj.posPart206_subset A))
      (Finset.card_le_card (Sub206RationalProj.negPart206_subset A))
  have hm3 : (A.card : ℝ) / 3 ≤ (B.card : ℝ) := by
    have hAleR : (A.card : ℝ) ≤ 2 * (B.card : ℝ) + 1 := by
      have h := hAle
      rw [← hBcard] at h
      exact_mod_cast h
    have hm1R : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hmpos
    linarith
  have hlog3le : Real.log 3 ≤ 2 := by
    have h32 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h32
    rwa [Real.log_exp] at h
  have hlogm_ge : X0 ≤ Real.log (B.card : ℝ) := by
    have hmposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hmpos
    have h1 : Real.log ((A.card : ℝ) / 3) ≤ Real.log (B.card : ℝ) :=
      Real.log_le_log (by positivity) hm3
    rw [Real.log_div hnR.ne' (by norm_num)] at h1
    linarith
  have hposbound := host_bound_posAtScale hU hX0 hBpos hlogm_ge
  have hlogn4 : 4 ≤ Real.log (A.card : ℝ) := by linarith
  have hfratio := f_ratio233 hmpos hmn hm3 hlogn4
  have hFn_nonneg : (0 : ℝ) ≤ (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
      * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card by omega)
    have hlogpos : (0 : ℝ) < Real.log (A.card : ℝ) := by linarith
    have hloglogpos : (0 : ℝ) < Real.log (Real.log (A.card : ℝ)) :=
      Real.log_pos (by linarith)
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hA1) _)
      (Real.rpow_nonneg hloglogpos.le _)
  have hbridgeB : Sub200Close.hostMaxOfHost200 B
      = Sub206RationalProj.hostMaxInt B := rfl
  calc (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ (1 / 12800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) hFn_nonneg
    _ = (1 / 3200 : ℝ) * ((1 / 4 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)) := by ring
    _ ≤ (1 / 3200 : ℝ) * (Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hfratio
          (show (0 : ℝ) ≤ 1 / 3200 by norm_num)
        have e : (1 / 3200 : ℝ) * (Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ)
          = (1 / 3200 : ℝ) * ((Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ)) := by ring
        rw [e]
        exact h
    _ ≤ ((Sub200Close.hostMaxOfHost200 B : ℕ) : ℝ) := hposbound
    _ = ((Sub206RationalProj.hostMaxInt B : ℕ) : ℝ) := by rw [hbridgeB]
    _ = ((Sub206RationalProj.hostMaxReal P : ℕ) : ℝ) := by rw [hBeq]
    _ ≤ ((Sub206RationalProj.hostMaxReal A : ℕ) : ℝ) := by exact_mod_cast hPle


theorem host_bound_intAtScale {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → CountingInputProd233 kf)
    {X0 : ℝ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      K0 ≤ Nat.floor (oneThirteenthScale x))
    {A : Finset ℤ} (hlogA : X0 + 2 ≤ Real.log (A.card : ℝ)) :
    (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  classical
  set AR : Finset ℝ := A.image (fun z : ℤ => (z : ℝ)) with hARdef
  have hcardAR : AR.card = A.card :=
    Finset.card_image_of_injective _
      (fun a b h => by exact_mod_cast h)
  have hlogAR : X0 + 2 ≤ Real.log (AR.card : ℝ) := by
    rw [hcardAR]
    exact hlogA
  have hboundR := host_bound_realAtScale hU hX0 (A := AR) hlogAR
  rw [hcardAR] at hboundR
  have hinj : Set.InjOn (fun z : ℤ => (z : ℝ)) (A : Set ℤ) :=
    Set.injOn_of_injective (fun a b h => by exact_mod_cast h)
  have hsum : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      a + b = c ↔ (a : ℝ) + (b : ℝ) = (c : ℝ) := by
    intro a _ b _ c _
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  have hbridge : Sub206RationalProj.hostMaxReal AR
      = Sub200Close.hostMaxOfHost200 A :=
    Sub206RationalProj.hostMaxGen_image_eq hinj hsum
  rw [hbridge] at hboundR
  exact hboundR

theorem g787_lower_boundAtScale_of_ge {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → CountingInputProd233 kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨X0, hX0⟩ := Sub262AssemblyB.exists_thresholdB257 K0
  refine ⟨⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_intAtScale hU hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  rw [hAhost] at hbound
  exact hbound

theorem g787Real_lower_boundAtScale_of_ge {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → CountingInputProd233 kf) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨X0, hX0⟩ := Sub262AssemblyB.exists_thresholdB257 K0
  refine ⟨1 / 204800, by norm_num, ⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787Real_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_realAtScale hU hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  have hbridge : Sub206RationalProj.hostMaxReal A
      = Sub205Gdef.hostMaxReal A := rfl
  rw [hbridge, hAhost] at hbound
  exact hbound

theorem integer_bound {C : ℝ} (hc : 0 < C) (hKM : KMInput230le265 C)
    (hw : ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := eventual_count hc hKM hw
  exact g787_lower_boundAtScale_of_ge hK

theorem real_bound {C : ℝ} (hc : 0 < C) (hKM : KMInput230le265 C)
    (hw : ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := eventual_count hc hKM hw
  exact g787Real_lower_boundAtScale_of_ge hK

#print axioms Erdos787Analytic.Sub366Bridge.integer_bound
#print axioms Erdos787Analytic.Sub366Bridge.real_bound
end Erdos787Analytic.Sub366Bridge
