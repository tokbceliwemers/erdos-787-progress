import Erdos787Analytic.Sub430Logic429

/- Two-scale endpoint, using the existing Sub203 ordered host prefixes.
   The only missing theorem in this route is the quantitative configuration
   theorem at an arbitrary fixed exponential constant C. This file is a
   CONDITIONAL reduction; it does not assert such a theorem.
   SSV and signs/projective transfer adapted from TuranConflict.lean
   (ssv87_of_thresholdData) and Sub366Bridge.lean. -/
open Erdos787Analytic Erdos787Analytic.Sub87IntervalFinal
open Erdos787Analytic.Sub203HostPrefix Erdos787Analytic.Sub233Assembly
open scoped Pointwise
open Classical
namespace Erdos787Analytic.Sub437Scaled435
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {k K b : ℕ} {C : ℝ}

/-- Unlike the old endpoint, C is arbitrary. No small-C restriction here. -/
def Config (C : ℝ) (k : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (_ : Odd N) (S : Finset (ZMod N)),
    (1 / (17 * (Sub69MdblBound.Dd k)^4)) * (N:ℝ) ≤ (S.card:ℝ) →
    oneThirteenthThreshold C k ≤ (N:ℝ) →
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j, i < j → ∃ z ∈ S, a i + a j = z + z

def NoLarge (C : ℝ) (k : ℕ) : Prop :=
  ∀ (X Y : Finset ℤ) (d : ℕ), Sub39FinalAssembly.ThresholdData k X Y d →
    oneThirteenthThreshold C k ≤ (X.card:ℝ) → False

/-- SSV retains the *actual* cardinality, not just the fixed 1/1024 threshold. -/
theorem ssv_retained {k d : ℕ} {X Y : Finset ℤ}
    (hdata : Sub39FinalAssembly.ThresholdData k X Y d)
    :
    ∃ Y0 Xp : Finset ℤ, Y0 ⊆ Y ∧ (∀ y ∈ Y0, y + y ∉ Y) ∧ Xp ⊆ Y0 ∩ X
      ∧ ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd k * (Xp.card : ℝ)
      ∧ (∀ a ∈ Xp, a + a ∉ Y)
      ∧ Xp.Nonempty
      ∧ (X.card:ℝ)
          ≤ 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (k : ℝ) ^ 29
            * (Xp.card : ℝ) := by
  obtain ⟨hk, hXY, h0Y, hV, hYpos, hno, hnear, hdiff, hdle, hraw, hkbig⟩ :=
    hdata
  have hk1 : 1 ≤ k := hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hXpos : 0 < X.card := by omega
  have hXposR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
  have hYposR : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYpos
  have hYXcard : (X.card : ℝ) ≤ (Y.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXY
  have hC1epos : (0 : ℝ) < (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by positivity
  have hY2nat : Y.card ≤ 2 * X.card := by
    have hinvle : 1 / (k : ℝ) ^ 29 ≤ 1 := by
      have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 29 := one_le_pow₀ hkR1
      exact div_le_one_of_le₀ hpow (pow_pos hkR 29).le
    have hY2R : (Y.card : ℝ) ≤ 2 * (X.card : ℝ) := by
      calc (Y.card : ℝ) ≤ (1 + 1 / (k : ℝ) ^ 29) * (X.card : ℝ) := hnear
        _ ≤ 2 * (X.card : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hXposR.le
    exact_mod_cast hY2R
  -- Explicit-`c` input `hXbig` from the raw field `hraw`.
  have hXbig : (3 * (k : ℝ)) + (d : ℝ)
      ≤ (1 / 12 : ℝ) ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (X.card : ℝ) / (k : ℝ) ^ 28 := by
    have hkne : (k : ℝ) ≠ 0 := hkR.ne'
    have hC1sqne : (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) ≠ 0 :=
      pow_ne_zero 2 hC1epos.ne'
    have heq : (1 / 12 : ℝ) ^ 2
          / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (X.card : ℝ)
          / (k : ℝ) ^ 28
        = (X.card : ℝ)
          / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (k : ℝ) ^ 28
            * 144) := by
      field_simp
      ring
    have hdenpos : (0 : ℝ)
        < 400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (k : ℝ) ^ 28
          * 144 :=
      mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hC1epos 2))
        (pow_pos hkR 28)) (by norm_num)
    rw [heq, le_div_iff₀ hdenpos]
    calc ((3 * (k : ℝ)) + (d : ℝ))
          * (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (k : ℝ) ^ 28
            * 144)
        = ((3 * (k : ℝ)) + (d : ℝ))
            * (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (k : ℝ) ^ 28
            * 144 := by ring
      _ ≤ (X.card : ℝ) := hraw
  obtain ⟨C2, _hcpos12, hc_le_k, hC2eq, hcsize, h3k, hC2size⟩ :=
    assembly_hypotheses_of_threshold_explicit hk hYposR hXposR hnear
      hYXcard hdle hXbig hkbig
  -- SSV assembly (replication of `ssv_assembly_general_C_with_retained_card`
  -- at `c = 1/12`, `C2` as above).
  have hden : (4 : ℝ) * (3 * (k : ℝ) / 2) = 6 * (k : ℝ) := by ring
  obtain ⟨X1, hX1X, hX1size, hX1double⟩ :=
    SSV46FirstConclusion_of_no_k_sumfree hk hV hno hY2nat
  rw [hden] at hX1size
  have hX1Y : X1 ⊆ Y := hX1X.trans hXY
  have hAcard : ((1 / 12 : ℝ) / (k : ℝ)) * (Y.card : ℝ) ≤ (X1.card : ℝ) :=
    le_trans hcsize hX1size
  have hX1double' :
      ((X1 + X1).card : ℝ)
        ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) * (k : ℝ) ^ 13)
          * (X1.card : ℝ) := by
    have heq : ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) * (k : ℝ) ^ 13
        = (2 : ℝ) ^ 36 * (3 * (k : ℝ) / 2) ^ 13 := by ring
    rw [heq]
    exact hX1double
  have hDge : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
          mul_le_mul h1 h2 (by norm_num) (le_trans zero_le_one h1)
  have hk13 : (1 : ℝ) ≤ (k : ℝ) ^ 13 := one_le_pow₀ hkR1
  have hβge : (1 : ℝ) ≤ ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) * (k : ℝ) ^ 13 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) * (k : ℝ) ^ 13 :=
          mul_le_mul hDge hk13 zero_le_one
            (le_trans zero_le_one hDge)
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by positivity
  obtain ⟨Y0, hY0Y, hY0size, hY0diag⟩ :=
    sub24_ssv52_diagonal_k (U := Y) (A := X1) (k := (k : ℝ))
      (c := (1 / 12 : ℝ))
      (C₁ := (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)
      hkR (by norm_num) hDpos hc_le_k hβge hYpos h0Y hX1Y hAcard hX1double'
  have hret := retention_Y2_diagonal hY0Y hdiff hY0diag
  have hretR : (Y0.card : ℝ) ≤ (d : ℝ) + ((Y0 ∩ X).card : ℝ) := by
    exact_mod_cast hret.1
  have hRle : (1 / 12 : ℝ) ^ 2
        / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (Y.card : ℝ)
        / (k : ℝ) ^ 28 - (d : ℝ)
      ≤ ((Y0 ∩ X).card : ℝ) := by
    linarith [hY0size, hretR]
  have h3kNat : 3 * k ≤ (Y0 ∩ X).card := by
    have hreal : (3 * (k : ℝ)) ≤ ((Y0 ∩ X).card : ℝ) := le_trans h3k hRle
    exact_mod_cast hreal
  have hCnat : Y.card ≤ C2 * (Y0 ∩ X).card := by
    have hreal : (Y.card : ℝ) ≤ (C2 : ℝ) * ((Y0 ∩ X).card : ℝ) := by
      calc (Y.card : ℝ)
          ≤ (C2 : ℝ) * ((1 / 12 : ℝ) ^ 2
              / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ)) := hC2size
        _ ≤ (C2 : ℝ) * ((Y0 ∩ X).card : ℝ) :=
            mul_le_mul_of_nonneg_left hRle (Nat.cast_nonneg C2)
    exact_mod_cast hreal
  obtain ⟨Xp, hXpsub, hXpsize, hXpdouble0, hXpdiag⟩ :=
    second_application_diagonal hk hY0Y hdiff hY0diag h3kNat hno hCnat
  rw [hden] at hXpsize
  -- Doubling coefficient is `Sub69MdblBound.Dd k`.
  have hC2eqDd : C2 = Sub69MdblBound.C2 k := by
    rw [hC2eq]
    rfl
  have hXpdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd k * (Xp.card : ℝ) := by
    have heq : Sub69MdblBound.Dd k
        = (2 : ℝ) ^ 30 * (C2 : ℝ) ^ 6 * (3 * (k : ℝ) / 2) ^ 13 := by
      unfold Sub69MdblBound.Dd
      rw [← hC2eqDd]
    rw [heq]
    exact hXpdouble0
  -- Halving bound `d ≤ B / 2` and threshold export.
  have hdle29 : (d : ℝ) ≤ (X.card : ℝ) / (k : ℝ) ^ 29 :=
    Sub43ThresholdInstantiation.sub43_d_le_Xcard_div_pow29 hnear hdle
  have hBhalf : (d : ℝ)
      ≤ ((1 / 12 : ℝ) ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (Y.card : ℝ) / (k : ℝ) ^ 28) / 2 := by
    have hkne : (k : ℝ) ≠ 0 := hkR.ne'
    have hC1sqne : (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) ≠ 0 :=
      pow_ne_zero 2 hC1epos.ne'
    have hrhs : ((1 / 12 : ℝ) ^ 2
          / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (Y.card : ℝ)
          / (k : ℝ) ^ 28) / 2
        = (Y.card : ℝ)
          / ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            * (k : ℝ) ^ 28) := by
      field_simp
      ring
    have hd29le : (X.card : ℝ) / (k : ℝ) ^ 29
        ≤ (Y.card : ℝ)
          / ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            * (k : ℝ) ^ 28) := by
      have hk29eq : (k : ℝ) ^ 29 = (k : ℝ) * (k : ℝ) ^ 28 := by ring
      have hdenle : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            * (k : ℝ) ^ 28
          ≤ (k : ℝ) * (k : ℝ) ^ 28 :=
        mul_le_mul_of_nonneg_right hkbig (pow_nonneg hkR.le 28)
      calc (X.card : ℝ) / (k : ℝ) ^ 29
          = (X.card : ℝ) / ((k : ℝ) * (k : ℝ) ^ 28) := by rw [hk29eq]
        _ ≤ (Y.card : ℝ) / ((k : ℝ) * (k : ℝ) ^ 28) :=
            div_le_div_of_nonneg_right hYXcard
              (mul_nonneg hkR.le (pow_nonneg hkR.le 28))
        _ ≤ (Y.card : ℝ)
            / ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              * (k : ℝ) ^ 28) :=
            div_le_div_of_nonneg_left hYposR.le
              (mul_pos (mul_pos (by norm_num) (pow_pos hC1epos 2))
                (pow_pos hkR 28)) hdenle
    rw [hrhs]
    exact le_trans hdle29 hd29le
  have hY0Xge : ((1 / 12 : ℝ) ^ 2
        / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (Y.card : ℝ)
        / (k : ℝ) ^ 28) / 2
      ≤ ((Y0 ∩ X).card : ℝ) := by
    linarith [hRle, hBhalf]
  have hthrXp : (X.card:ℝ)
      ≤ 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (k : ℝ) ^ 29
        * (Xp.card : ℝ) := by
    have hkne : (k : ℝ) ≠ 0 := hkR.ne'
    have hC1sqne : (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) ≠ 0 :=
      pow_ne_zero 2 hC1epos.ne'
    have hcoefnn : (0 : ℝ)
        ≤ (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          * (k : ℝ) ^ 28 :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC1epos.le 2))
        (pow_nonneg hkR.le 28)
    have hBeq : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          * (k : ℝ) ^ 28
        * (((1 / 12 : ℝ) ^ 2
            / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (Y.card : ℝ)
            / (k : ℝ) ^ 28) / 2)
        = (Y.card : ℝ) := by
      field_simp
      ring
    have hle2 : ((Y0 ∩ X).card : ℝ) ≤ 6 * (k : ℝ) * (Xp.card : ℝ) := by
      have h := (div_le_iff₀ (mul_pos (by norm_num) hkR)).mp hXpsize
      linarith [h]
    calc (X.card:ℝ)
        ≤ (Y.card : ℝ) := hYXcard
      _ = (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            * (k : ℝ) ^ 28
          * (((1 / 12 : ℝ) ^ 2
              / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28) / 2) := hBeq.symm
      _ ≤ (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            * (k : ℝ) ^ 28 * ((Y0 ∩ X).card : ℝ) :=
          mul_le_mul_of_nonneg_left hY0Xge hcoefnn
      _ ≤ (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            * (k : ℝ) ^ 28 * (6 * (k : ℝ) * (Xp.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hle2 hcoefnn
      _ = 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (k : ℝ) ^ 29
            * (Xp.card : ℝ) := by ring
  have hXpne : Xp.Nonempty := by
    have h3kR : (3 * (k : ℝ)) ≤ ((Y0 ∩ X).card : ℝ) := by
      exact_mod_cast h3kNat
    have hpos1 : (0 : ℝ) < ((Y0 ∩ X).card : ℝ) / (6 * (k : ℝ)) :=
      div_pos (lt_of_lt_of_le (mul_pos (by norm_num) hkR) h3kR)
        (mul_pos (by norm_num) hkR)
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) :=
      lt_of_lt_of_le hpos1 hXpsize
    exact Finset.card_pos.mp (by exact_mod_cast hXpposR)
  exact ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne, hthrXp⟩

noncomputable def loss : ℝ := 1382400 * ((2:ℝ)^36 * ((3:ℝ)/2)^13)^2

theorem absorb (C : ℝ) (hk : 1 ≤ k) :
    loss * (k:ℝ)^29 * oneThirteenthThreshold C k ≤
      oneThirteenthThreshold (C + (loss+29)) k := by
  have ha : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  let E := (k:ℝ)^13 * (Real.log (2*(k:ℝ))+1)^9
  have h1 : 0 ≤ Real.log (2*(k:ℝ)) := Real.log_nonneg (by linarith)
  have he : (k:ℝ) ≤ E := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (show 1 ≤ Real.log (2*(k:ℝ))+1 by linarith)))
    simpa using pow_le_pow_right₀ ha (show 1 ≤ 13 by decide)
  have hl : 0 < loss := by unfold loss; positivity
  have hpow : (k:ℝ)^29 ≤ Real.exp (29*k) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k)
      (show (k:ℝ) ≤ Real.exp k by linarith [Real.add_one_le_exp k]) 29
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have hcoef : loss * (k:ℝ)^29 ≤ Real.exp ((loss+29)*E) := by
    refine (mul_le_mul (show loss ≤ Real.exp loss by linarith [Real.add_one_le_exp loss])
      hpow (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [he,ha, mul_le_mul_of_nonneg_left (ha.trans he) hl.le]
  unfold oneThirteenthThreshold
  refine (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  unfold E
  congr 1
  ring

theorem no_large {kf : ℕ} (h : Config C kf) : NoLarge (C+(loss+29)) kf := by
  intro X Y d hdata hthrX
  obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
    hthrXp⟩ := ssv_retained hdata
  obtain ⟨N, X'', f, hNodd, hNgt, hNle, hX''sub, hX''card, hf⟩ :=
    exists_odd_N_and_embedding hXpne
  have hNposNat : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  have : NeZero N := ⟨hNposNat.ne'⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
  have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hXpdouble
  have hNbound : (N : ℝ)
      ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
    have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNle
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hplun
      (show (0 : ℝ) ≤ 8 by norm_num)
    have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
        = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
    rw [heq] at h2
    linarith
  have hk1 := hdata.1
  have hno := hdata.2.2.2.2.2.1
  obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
    hdensityDd, _⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
      hX''sub hX''card hf
  have hcard : (X''.card : ℝ) ≤ (N:ℝ) := by
    have h1 : (X''.image f).card ≤ N := by simpa using Finset.card_le_univ (X''.image f)
    rw [Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)] at h1
    exact_mod_cast h1
  have hN : oneThirteenthThreshold C kf ≤ (N:ℝ) := by
    have hl : 0 < loss := by unfold loss; positivity
    apply le_of_mul_le_mul_left _ (show 0 < loss * (kf:ℝ)^29 by positivity)
    apply le_trans ((absorb C hk1).trans (hthrX.trans hthrXp))
    have h2 : (Xp.card:ℝ) ≤ 2*(N:ℝ) := by linarith only [hcard,hX''card]
    have h3 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 691200 * ((2:ℝ)^36 * ((3:ℝ)/2)^13)^2 * (kf:ℝ)^29 by positivity)
    unfold loss
    exact h3.trans_eq (by ring)
  obtain ⟨a,ha,hi,hp⟩ := h N hNodd (X''.image f) hdensityDd hN
  exact Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_left) hY0diag hf hno ha hi hp
#print axioms no_large

theorem compare (hk : 1 ≤ k) (hb : 1 ≤ b) (hbK : k*b ≤ K)
    (_hC : 0 ≤ C) (hCb : 1024*C ≤ b) :
    oneThirteenthThreshold C k ≤ (Sub63QDChoice.D63 K:ℝ) := by
  have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hbR : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hkb : (k:ℝ)*(b:ℝ) ≤ K := by exact_mod_cast hbK
  have hr : (k:ℝ) ≤ K := (le_mul_of_one_le_right (by positivity) hbR).trans hkb
  have hl := Real.log_le_log (show (0:ℝ) < 2*(k:ℝ) by positivity)
    (show 2*(k:ℝ) ≤ 2*(K:ℝ) by linarith)
  have hl0 := Real.log_nonneg (show (1:ℝ) ≤ 2*(k:ℝ) by linarith)
  have hg : C * (k:ℝ)^13 ≤ 1/1024 * (K:ℝ)^13 := by
    have hc : C ≤ (1/1024:ℝ) * (b:ℝ)^13 := by
      have hh : (b:ℝ) ≤ (b:ℝ)^13 := by
        simpa using pow_le_pow_right₀ hbR (show 1 ≤ 13 by decide)
      linarith
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (k:ℝ)^13)).trans ?_
    rw [mul_assoc, ← mul_pow,mul_comm (b:ℝ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkb 13) (by norm_num)
  apply le_trans _ (Sub63QDChoice.threshold_le_D63 K)
  unfold oneThirteenthThreshold
  apply Real.exp_le_exp.mpr
  exact mul_le_mul hg (pow_le_pow_left₀ (by linarith) (by linarith) 9)
    (pow_nonneg (by linarith) _) (by positivity)

def Big (k : ℕ) := (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (k : ℝ)

/-- The original prefixes still use K, but the greedy algorithm asks
    for blocks of size k = K/b. This is not a monotonicity assumption
    on a failed K-block. Rerun greedy_or_stageFailure with k itself. -/
theorem smaller_greedy {A : Finset ℤ} {Z : ℕ → Finset ℤ} {t : ℕ}
    (hk : 1 ≤ k) (hbig : Big k) (hkK : k ≤ K)
    (hC : 1 ≤ C) (hD : oneThirteenthThreshold C k ≤ (Sub63QDChoice.D63 K:ℝ))
    (hno : NoLarge C k)
    (ha : ∀ a ∈ A, 0 < a) (hz : Sub42PrefixBridge.PrefixFamily A Z)
    (hn : ∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i-1) →
      Sub42PrefixBridge.SumFreeWrt S A →
      ((Z i).card:ℝ) ≤ (1 + 1 / (K:ℝ)^29) *
        ((Sub42PrefixBridge.stageCandidate Z i S).card:ℝ))
    (hs : ∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i-1) →
      Sub42PrefixBridge.SumFreeWrt S A →
      Sub63QDChoice.D63 K ≤ (Sub42PrefixBridge.stageCandidate Z i S).card) :
    k * t ≤ Sub200Close.hostMaxOfHost200 A := by
  rcases Sub42PrefixBridge.greedy_or_stageFailure (k:=k) ha hz t with
      ⟨S,hc,hfree,hsub⟩ | ⟨i,S,hi,hit,hsub,hfree,hfail⟩
  · rw [← hc]
    exact Sub200Close.card_le_hostMaxOfHost200 (hsub.trans (hz.1 _)) hfree
  let X := Sub42PrefixBridge.stageCandidate Z i S
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2*(k:ℝ) by linarith)
  have hD' : oneThirteenthThreshold (1/1024) k ≤ (Sub63QDChoice.D63 K:ℝ) := by
    refine le_trans ?_ hD
    unfold oneThirteenthThreshold
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : (1:ℝ)/1024 ≤ C) (by positivity)) (by positivity)
  have hnear : ((Z i).card:ℝ) ≤ (1 + 1 / (k:ℝ)^29) * (X.card:ℝ) := by
    refine (hn i hi hit S hsub hfree).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)) (by positivity))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hkK) _
  have hsize := hs i hi hit S hsub hfree
  obtain ⟨d,hd⟩ := Sub47StageToThreshold.sub47_exists_thresholdData_of_stageData
    ha (hz.1 i) hbig hD' rfl rfl hsize hnear
      (Sub42PrefixBridge.exists_conflict_pair_of_not_stageBlockExists hfail)
  exact (hno X (Z i) d hd (hD.trans (by exact_mod_cast hsize))).elim

theorem scale_pos (hC : 1 ≤ C) (hU : ∃ k₀, ∀ k ≥ k₀, NoLarge C k) :
    ∃ c X0 : ℝ, 0 < c ∧ 640000 ≤ X0 ∧ ∀ A : Finset ℤ,
      (∀ a ∈ A, 0 < a) → X0 ≤ Real.log (A.card : ℝ) →
      c * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
       ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  obtain ⟨k₀,hu⟩ := hU
  obtain ⟨b,hb⟩ := exists_nat_gt (1024*C)
  have hb' : (1:ℝ) ≤ b := by linarith
  have hb1 : 1 ≤ b := by exact_mod_cast hb'
  obtain ⟨j,hj⟩ := exists_nat_gt ((115200:ℝ) * ((2:ℝ)^36 * ((3:ℝ)/2)^13)^2)
  obtain ⟨X0,hX0⟩ := Sub262AssemblyB.exists_thresholdB257 ((1+j+k₀)*b)
  let c : ℝ := 1 / (1600*(b:ℝ))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c/4,X0,by positivity,(hX0 _ le_rfl).1,?_⟩
  intro A hApos hlog
  let x := Real.log (A.card:ℝ)
  let K := Nat.floor (oneThirteenthScale x)
  let k := K / b
  let M := (Sub200Close.hostMaxOfHost200 A:ℝ)
  obtain ⟨hx640,hx61,hK⟩ := hX0 x hlog
  have hk : 1+j+k₀ ≤ k := (Nat.le_div_iff_mul_le hb1).mpr hK
  have hk1 : 1 ≤ k := by omega
  have hkK : k ≤ K := Nat.div_le_self _ _
  have hkb : k*b ≤ K := Nat.div_mul_le_self _ _
  have hrev : (K:ℝ) ≤ 2*(b:ℝ)*(k:ℝ) := by
    have hu : K < (k+1)*b := (Nat.div_lt_iff_lt_mul hb1).mp (Nat.lt_succ_self k)
    have h : K ≤ 2*b*k := by
      nlinarith only [hu, Nat.mul_le_mul_right b hk1]
    exact_mod_cast h
  have hbig : Big k := hj.le.trans (by exact_mod_cast (show j ≤ k by omega))
  have hm : ∀ S : Finset ℤ, S ⊆ A → Sub42PrefixBridge.SumFreeWrt S A →
        (S.card:ℝ) ≤ M :=
    fun S hsub hfree => by unfold M; exact_mod_cast Sub200Close.card_le_hostMaxOfHost200 hsub hfree
  have hfloor : c * ((K:ℝ)*(x/Real.log x)) ≤ M := by
    by_contra! hlt
    have hlt' : 2*(b:ℝ)*M < (1/800:ℝ)*((K:ℝ)*(x/Real.log x)) := by
      unfold c at hlt
      rw [one_div, lt_inv_mul_iff₀ (by positivity)] at hlt
      linarith only [hlt]
    have hn : 0 ≤ M := Nat.cast_nonneg _
    have hl : M < (1/800:ℝ)*((K:ℝ)*(x/Real.log x)) :=
      lt_of_le_of_lt (le_mul_of_one_le_left hn (by linarith : 1 ≤ 2*(b:ℝ))) hlt'
    obtain ⟨t,hz,_,_,ha1,⟨hnear,hsize⟩,_⟩ :=
      sub203_hhost_discharge_host hApos hx640 hx61 (by norm_num) (le_refl (1/800:ℝ)) hm hl
    have hgr : k * t ≤ Sub200Close.hostMaxOfHost200 A :=
      smaller_greedy hk1 hbig hkK hC (compare hk1 hb1 hkb (by linarith) hb.le)
        (hu _ (by omega)) hApos hz hnear hsize
    have hgrR : (k:ℝ)*t ≤ M := by unfold M; exact_mod_cast hgr
    have hbad : 2*(b:ℝ)*M < ((K*t:ℕ):ℝ) := hlt'.trans ha1
    rw [Nat.cast_mul] at hbad
    nlinarith only [hbad,mul_le_mul_of_nonneg_right hrev (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left hgrR (by positivity : 0 ≤ 2*(b:ℝ))]
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx640
  exact sub3_scaled_lower_bound_of_at_floor (c:=c) (x:=x) (M:=M) (C:=1/1024)
    hc (by linarith) hy hx61.2.1 (by norm_num) le_rfl hfloor

#print axioms scale_pos

/-- Reuse the sign and rational-projection argument at the new constant. -/
theorem scale_real {c X0 : ℝ} (hc : 0 < c) (hX0640k : 640000 ≤ X0)
    (hu : ∀ B : Finset ℤ, (∀ a ∈ B, 0 < a) → X0 ≤ Real.log (B.card : ℝ) →
      c * (Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ)
       ≤ ((Sub200Close.hostMaxOfHost200 B : ℕ) : ℝ))
    {A : Finset ℝ} (hlogA : X0 + 2 ≤ Real.log (A.card : ℝ)) :
    c/4 * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
         * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
       ≤ ((Sub206RationalProj.hostMaxReal A : ℕ) : ℝ) := by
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
  have hposbound := hu B hBpos hlogm_ge
  have hlogn4 : 4 ≤ Real.log (A.card : ℝ) := by linarith
  have hfratio := f_ratio233 hmpos hmn hm3 hlogn4
  have hbridgeB : Sub200Close.hostMaxOfHost200 B
      = Sub206RationalProj.hostMaxInt B := rfl
  calc
    _ = c * ((1/4:ℝ) * (Real.log (A.card:ℝ)) ^ (14/13:ℝ) *
      (Real.log (Real.log (A.card:ℝ))) ^ (-(22/13):ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hfratio hc.le).trans (by
      rw [← mul_assoc]
      exact hposbound.trans (by
        rw [hbridgeB,hBeq]
        exact_mod_cast hPle))

/-- Conditional endpoint. The only required input is the cyclic k-configuration
    theorem for sufficiently large k at SOME fixed positive constant C. -/
theorem endpoint (hconfig : ∃ C : ℝ, 0 < C ∧ ∃ k₀, ∀ k ≥ k₀, Config C k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) ∧
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨C,hC,k₀,hk⟩ := hconfig
  have hl : 0 < loss := by unfold loss; positivity
  obtain ⟨c,X0,hc,hX0,hu⟩ := scale_pos (C:=C+(loss+29))
    (by linarith) ⟨k₀,fun k h => no_large (hk k h)⟩
  refine ⟨c/4,by positivity,⌈Real.exp (X0+2)⌉₊,?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n:ℝ) := le_log_of_ge_ceil_exp233 hn
  constructor
  · obtain ⟨A,hcard,hhost⟩ := Nat.sInf_mem (Sub205Gdef.g787_set_nonempty n)
    have hlogA : X0 + 2 ≤ Real.log (A.card : ℝ) := hcard.symm ▸ hlogn
    classical
    set AR : Finset ℝ := A.image (fun z : ℤ => (z : ℝ)) with hARdef
    have hcardAR : AR.card = A.card :=
      Finset.card_image_of_injective _
        (fun a b h => by exact_mod_cast h)
    have hlogAR : X0 + 2 ≤ Real.log (AR.card : ℝ) := by
      rw [hcardAR]
      exact hlogA
    have hboundR := scale_real hc hX0 hu (A := AR) hlogAR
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
    rw [hcard,hhost] at hboundR
    exact hboundR
  · obtain ⟨A,hcard,hhost⟩ := Nat.sInf_mem (Sub205Gdef.g787Real_set_nonempty n)
    have hbound := scale_real hc hX0 hu (A:=A) (by rw [hcard]; exact hlogn)
    have hbridge : Sub206RationalProj.hostMaxReal A = Sub205Gdef.hostMaxReal A := rfl
    rw [hcard,hbridge,hhost] at hbound
    exact hbound
#print axioms endpoint

end Erdos787Analytic.Sub437Scaled435
