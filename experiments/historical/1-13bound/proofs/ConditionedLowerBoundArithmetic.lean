/-!
  Exact integer-exponent arithmetic behind the conditional 1/13 candidate.

  If x is the log-size parameter and y is its iterated-log parameter, the
  scale conversion is stated using exact natural-number inequalities. The
  first theorems combine the four stated branch-rank budgets and the
  rank-width product, under the explicit large-parameter condition h^3 ≤ k;
  `log2_scale_cube_le` proves that condition for h = floor(log₂ k)+1 once
  k ≥ 2^16.
  `log2_scaled_cube_le` handles a multiplicative logarithm constant c ≤
  floor(log₂ k) once k ≥ 2^32.
  The iteration ledger sums explicit per-step costs, and the final
  scale-rounding theorems preserve arbitrary threshold constants in the
  14/13 and 22/13 power conversion. This file does not prove the analytic
  branch estimates, the logarithmic asymptotics, or the configuration
  theorem needed for Erdős' problem.
-/

namespace Erdos787LowerBound

/-- The orbit-volume product has degree `13` in `k` and degree `9` in the
    logarithmic parameter, once the stated rank and width budgets are inserted. -/
theorem rank_width_budget
    (k h u w t cU cW cT : Nat)
    (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hu : u ≤ cU * (k^10 * h^7))
    (hw : w ≤ cW * (k^3 * h^2))
    (ht : t ≤ cT * (k^2 * h)) :
    u * (w + t + k * h) ≤ cU * (cW + cT + 1) * (k^13 * h^9) := by
  have hkpow : k^2 ≤ k^3 := by
    calc
      k^2 = k^2 * 1 := by simp
      _ ≤ k^2 * k := Nat.mul_le_mul_left _ hk
      _ = k^3 := (Nat.pow_succ k 2).symm
  have hhpow : h ≤ h^2 := by
    calc
      h = h * 1 := by simp
      _ ≤ h * h := Nat.mul_le_mul_left _ hh
      _ = h^2 := by simp [Nat.pow_succ]
  have hkpow' : k ≤ k^3 := by
    exact Nat.le_trans
      (by
        calc
          k = k * 1 := by simp
          _ ≤ k * k := Nat.mul_le_mul_left _ hk
          _ = k^2 := by simp [Nat.pow_succ])
      (by
        calc
          k^2 = k^2 * 1 := by simp
          _ ≤ k^2 * k := Nat.mul_le_mul_left _ hk
          _ = k^3 := (Nat.pow_succ k 2).symm)
  have hB : k^2 * h ≤ k^3 * h^2 := Nat.mul_le_mul hkpow hhpow
  have hC : k * h ≤ k^3 * h^2 := Nat.mul_le_mul hkpow' hhpow
  have hTB : cT * (k^2 * h) ≤ cT * (k^3 * h^2) := Nat.mul_le_mul_left cT hB
  have hCB : k * h ≤ k^3 * h^2 := hC
  have hsum : w + t + k * h ≤ (cW + cT + 1) * (k^3 * h^2) := by
    calc
      w + t + k * h ≤ cW * (k^3 * h^2) + cT * (k^2 * h) + k * h := by omega
      _ ≤ cW * (k^3 * h^2) + cT * (k^3 * h^2) + k^3 * h^2 := by
        omega
      _ = (cW + cT + 1) * (k^3 * h^2) := by
        rw [Nat.add_mul, Nat.add_mul]
        ac_rfl
  have hprod : u * (w + t + k * h) ≤
      (cU * (k^10 * h^7)) * ((cW + cT + 1) * (k^3 * h^2)) :=
    Nat.mul_le_mul hu hsum
  have hnormalize :
      (cU * (k^10 * h^7)) * ((cW + cT + 1) * (k^3 * h^2)) =
        cU * (cW + cT + 1) * (k^13 * h^9) := by
    rw [show (13 : Nat) = 10 + 3 by omega,
      show (9 : Nat) = 7 + 2 by omega]
    simp only [Nat.pow_add]
    ac_rfl
  calc
    u * (w + t + k * h) ≤
        (cU * (k^10 * h^7)) * ((cW + cT + 1) * (k^3 * h^2)) := hprod
    _ = cU * (cW + cT + 1) * (k^13 * h^9) := hnormalize

/-- For `h^3 ≤ k`, the four branch rank ledgers from the conditioned
    iteration are all absorbed by the dominant `k^10 h^7` term. The four
    terms correspond to D, edge-mean, C, and G branches, respectively. -/
theorem branch_rank_ledger
    (k h cD cMean cC cG rD rMean rC rG : Nat)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h^3 ≤ k)
    (hD : rD ≤ cD * (k^6 * h^9))
    (hMean : rMean ≤ cMean * (k^8 * h^7))
    (hC : rC ≤ cC * (k^10 * h^7))
    (hG : rG ≤ cG * (k^9 * h^10)) :
    rD + rMean + rC + rG ≤
      (cD + cMean + cC + cG) * (k^10 * h^7) := by
  have hh2le3 : h^2 ≤ h^3 := by
    calc
      h^2 = h^2 * 1 := by simp
      _ ≤ h^2 * h := Nat.mul_le_mul_left _ hh
      _ = h^3 := (Nat.pow_succ h 2).symm
  have hh2k : h^2 ≤ k := Nat.le_trans hh2le3 hlog
  have hk8le10 : k^8 ≤ k^10 := by
    calc
      k^8 = k^8 * 1 := by simp
      _ ≤ k^8 * k^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 k hk)
      _ = k^10 := by
        rw [show (10 : Nat) = 8 + 2 by omega, Nat.pow_add]
  have hklek2 : k ≤ k^2 := by
    calc
      k = k * 1 := by simp
      _ ≤ k * k := Nat.mul_le_mul_left _ hk
      _ = k^2 := by simp [Nat.pow_succ]
  have hh2lek2 : h^2 ≤ k^2 := Nat.le_trans hh2k hklek2
  have hDmono : k^6 * h^9 ≤ k^10 * h^7 := by
    calc
      k^6 * h^9 = k^6 * (h^2 * h^7) := by
        rw [show (9 : Nat) = 2 + 7 by omega, Nat.pow_add]
      _ ≤ k^6 * (k^2 * h^7) :=
        Nat.mul_le_mul (Nat.le_refl (k^6))
          (Nat.mul_le_mul hh2lek2 (Nat.le_refl (h^7)))
      _ = k^8 * h^7 := by
        rw [show (8 : Nat) = 6 + 2 by omega, Nat.pow_add]
        ac_rfl
      _ ≤ k^10 * h^7 := Nat.mul_le_mul hk8le10 (Nat.le_refl (h^7))
  have hMeanMono : k^8 * h^7 ≤ k^10 * h^7 :=
    Nat.mul_le_mul hk8le10 (Nat.le_refl (h^7))
  have hGmono : k^9 * h^10 ≤ k^10 * h^7 := by
    calc
      k^9 * h^10 = k^9 * (h^3 * h^7) := by
        rw [show (10 : Nat) = 3 + 7 by omega, Nat.pow_add]
      _ ≤ k^9 * (k * h^7) :=
        Nat.mul_le_mul (Nat.le_refl (k^9))
          (Nat.mul_le_mul hlog (Nat.le_refl (h^7)))
      _ = k^10 * h^7 := by
        rw [show (10 : Nat) = 9 + 1 by omega, Nat.pow_add]
        simp [Nat.pow_succ]
        ac_rfl
  calc
    rD + rMean + rC + rG ≤
        cD * (k^10 * h^7) + cMean * (k^10 * h^7) +
          cC * (k^10 * h^7) + cG * (k^10 * h^7) := by
      apply Nat.add_le_add
      · apply Nat.add_le_add
        · exact Nat.add_le_add
            (Nat.le_trans hD (Nat.mul_le_mul_left cD hDmono))
            (Nat.le_trans hMean (Nat.mul_le_mul_left cMean hMeanMono))
        · exact Nat.le_trans hC (Nat.mul_le_mul_left cC (Nat.le_refl _))
      · exact Nat.le_trans hG (Nat.mul_le_mul_left cG hGmono)
    _ = (cD + cMean + cC + cG) * (k^10 * h^7) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]

/-- Replaces the logarithmic parameters in the four branch estimates by one
    common bound h before applying the dominant-term absorption. -/
theorem branch_rank_from_logs
    (k h L H cD cMean cC cG rD rMean rC rG : Nat)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h^3 ≤ k)
    (hL : L ≤ h) (hH : H ≤ h)
    (hD : rD ≤ cD * (k^6 * (L * H^8)))
    (hMean : rMean ≤ cMean * (k^8 * (L * H^6)))
    (hC : rC ≤ cC * (k^10 * (L^4 * H^3)))
    (hG : rG ≤ cG * (k^9 * (L * H^9))) :
    rD + rMean + rC + rG ≤
      (cD + cMean + cC + cG) * (k^10 * h^7) := by
  have hLH8 : L * H^8 ≤ h^9 := by
    calc
      L * H^8 ≤ h * h^8 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hH 8)
      _ = h^9 := by
        rw [show (9 : Nat) = 1 + 8 by omega, Nat.pow_add]
        simp
  have hLH6 : L * H^6 ≤ h^7 := by
    calc
      L * H^6 ≤ h * h^6 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hH 6)
      _ = h^7 := by
        rw [show (7 : Nat) = 1 + 6 by omega, Nat.pow_add]
        simp
  have hL4H3 : L^4 * H^3 ≤ h^7 := by
    calc
      L^4 * H^3 ≤ h^4 * h^3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hL 4) (Nat.pow_le_pow_left hH 3)
      _ = h^7 := by
        rw [show (7 : Nat) = 4 + 3 by omega, Nat.pow_add]
  have hLH9 : L * H^9 ≤ h^10 := by
    calc
      L * H^9 ≤ h * h^9 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hH 9)
      _ = h^10 := by
        rw [show (10 : Nat) = 1 + 9 by omega, Nat.pow_add]
        simp
  have hD' : rD ≤ cD * (k^6 * h^9) :=
    Nat.le_trans hD (Nat.mul_le_mul_left cD
      (Nat.mul_le_mul (Nat.le_refl (k^6)) hLH8))
  have hMean' : rMean ≤ cMean * (k^8 * h^7) :=
    Nat.le_trans hMean (Nat.mul_le_mul_left cMean
      (Nat.mul_le_mul (Nat.le_refl (k^8)) hLH6))
  have hC' : rC ≤ cC * (k^10 * h^7) :=
    Nat.le_trans hC (Nat.mul_le_mul_left cC
      (Nat.mul_le_mul (Nat.le_refl (k^10)) hL4H3))
  have hG' : rG ≤ cG * (k^9 * h^10) :=
    Nat.le_trans hG (Nat.mul_le_mul_left cG
      (Nat.mul_le_mul (Nat.le_refl (k^9)) hLH9))
  exact branch_rank_ledger k h cD cMean cC cG rD rMean rC rG
    hk hh hlog hD' hMean' hC' hG'

/-- Composes the four branch estimates with width and step-count budgets to
    verify the `k^13 (log k)^9` exponent ledger. -/
theorem full_volume_budget
    (k h cD cMean cC cG cW cT rD rMean rC rG width steps : Nat)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h^3 ≤ k)
    (hD : rD ≤ cD * (k^6 * h^9))
    (hMean : rMean ≤ cMean * (k^8 * h^7))
    (hC : rC ≤ cC * (k^10 * h^7))
    (hG : rG ≤ cG * (k^9 * h^10))
    (hwidth : width ≤ cW * (k^3 * h^2))
    (hsteps : steps ≤ cT * (k^2 * h)) :
    (rD + rMean + rC + rG) * (width + steps + k * h) ≤
      (cD + cMean + cC + cG) * (cW + cT + 1) * (k^13 * h^9) := by
  have hrank := branch_rank_ledger k h cD cMean cC cG rD rMean rC rG
    hk hh hlog hD hMean hC hG
  exact rank_width_budget k h (rD + rMean + rC + rG) width steps
    (cD + cMean + cC + cG) cW cT hk hh hrank hwidth hsteps

/-- Direct composition of the local branch formulas with the volume bound,
    replacing L and H by a common logarithmic majorant h. -/
theorem full_volume_from_logs
    (k h L H cD cMean cC cG cW cT rD rMean rC rG width steps : Nat)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h^3 ≤ k)
    (hL : L ≤ h) (hH : H ≤ h)
    (hD : rD ≤ cD * (k^6 * (L * H^8)))
    (hMean : rMean ≤ cMean * (k^8 * (L * H^6)))
    (hC : rC ≤ cC * (k^10 * (L^4 * H^3)))
    (hG : rG ≤ cG * (k^9 * (L * H^9)))
    (hwidth : width ≤ cW * (k^3 * h^2))
    (hsteps : steps ≤ cT * (k^2 * h)) :
    (rD + rMean + rC + rG) * (width + steps + k * h) ≤
      (cD + cMean + cC + cG) * (cW + cT + 1) * (k^13 * h^9) := by
  have hrank := branch_rank_from_logs k h L H cD cMean cC cG rD rMean rC rG
    hk hh hlog hL hH hD hMean hC hG
  exact rank_width_budget k h (rD + rMean + rC + rG) width steps
    (cD + cMean + cC + cG) cW cT hk hh hrank hwidth hsteps

/-- Converts the common, G-branch, and C-rectangle width costs and the
    iteration count from the local logarithmic budgets to coarse h-bounds. -/
theorem width_steps_from_logs
    (k h L H cCommon cGwidth cCwidth cSteps wCommon wGwidth wCwidth steps : Nat)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h^3 ≤ k)
    (hL : L ≤ h) (hH : H ≤ h)
    (hCommon : wCommon ≤ cCommon * (k^3 * (L * H)))
    (hGwidth : wGwidth ≤ cGwidth * (k^2 * (L * H^2)))
    (hCwidth : wCwidth ≤ cCwidth * (k^2 * (L * H)))
    (hsteps : steps ≤ cSteps * (k^2 * L)) :
    wCommon + wGwidth + wCwidth ≤
        (cCommon + cGwidth + cCwidth) * (k^3 * h^2) ∧
      steps ≤ cSteps * (k^2 * h) := by
  have hh2le3 : h^2 ≤ h^3 := by
    calc
      h^2 = h^2 * 1 := by simp
      _ ≤ h^2 * h := Nat.mul_le_mul_left _ hh
      _ = h^3 := (Nat.pow_succ h 2).symm
  have hle2 : h ≤ h^2 := by
    calc
      h = h * 1 := by simp
      _ ≤ h * h := Nat.mul_le_mul_left _ hh
      _ = h^2 := by simp [Nat.pow_succ]
  have hleK : h ≤ k := Nat.le_trans (Nat.le_trans hle2 hh2le3) hlog
  have hK2K3 : k^2 ≤ k^3 := by
    calc
      k^2 = k^2 * 1 := by simp
      _ ≤ k^2 * k := Nat.mul_le_mul_left _ hk
      _ = k^3 := (Nat.pow_succ k 2).symm
  have hCommonMono : k^3 * (L * H) ≤ k^3 * h^2 := by
    calc
      k^3 * (L * H) ≤ k^3 * (h * h) :=
        Nat.mul_le_mul (Nat.le_refl (k^3)) (Nat.mul_le_mul hL hH)
      _ = k^3 * h^2 := by simp [Nat.pow_succ]
  have hGwidthMono : k^2 * (L * H^2) ≤ k^3 * h^2 := by
    calc
      k^2 * (L * H^2) ≤ k^2 * (h * h^2) :=
        Nat.mul_le_mul (Nat.le_refl (k^2))
          (Nat.mul_le_mul hL (Nat.pow_le_pow_left hH 2))
      _ ≤ k^2 * (k * h^2) :=
        Nat.mul_le_mul (Nat.le_refl (k^2))
          (Nat.mul_le_mul hleK (Nat.le_refl (h^2)))
      _ = k^3 * h^2 := by
        rw [show (3 : Nat) = 2 + 1 by omega, Nat.pow_add]
        simp [Nat.pow_succ]
        ac_rfl
  have hCwidthMono : k^2 * (L * H) ≤ k^3 * h^2 := by
    calc
      k^2 * (L * H) ≤ k^2 * (h * h) :=
        Nat.mul_le_mul (Nat.le_refl (k^2)) (Nat.mul_le_mul hL hH)
      _ = k^2 * h^2 := by simp [Nat.pow_succ]
      _ ≤ k^3 * h^2 := Nat.mul_le_mul hK2K3 (Nat.le_refl (h^2))
  have hWidth : wCommon + wGwidth + wCwidth ≤
      (cCommon + cGwidth + cCwidth) * (k^3 * h^2) := by
    calc
      wCommon + wGwidth + wCwidth ≤
          cCommon * (k^3 * h^2) + cGwidth * (k^3 * h^2) +
            cCwidth * (k^3 * h^2) := by
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.le_trans hCommon (Nat.mul_le_mul_left cCommon hCommonMono))
            (Nat.le_trans hGwidth (Nat.mul_le_mul_left cGwidth hGwidthMono)))
          (Nat.le_trans hCwidth (Nat.mul_le_mul_left cCwidth hCwidthMono))
      _ = (cCommon + cGwidth + cCwidth) * (k^3 * h^2) := by
        rw [Nat.add_mul, Nat.add_mul]
  have hStepsCoarse : steps ≤ cSteps * (k^2 * h) :=
    Nat.le_trans hsteps (Nat.mul_le_mul_left cSteps
      (Nat.mul_le_mul (Nat.le_refl (k^2)) (by simpa using hL)))
  exact ⟨hWidth, hStepsCoarse⟩

/-- The complete arithmetic composition of the stated local rank, width, and
    step-count estimates into the `k^13 h^9` group-size exponent. -/
theorem full_volume_from_local_logs
    (k h L H cD cMean cC cG cCommon cGwidth cCwidth cSteps
      rD rMean rC rG wCommon wGwidth wCwidth steps : Nat)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h^3 ≤ k)
    (hL : L ≤ h) (hH : H ≤ h)
    (hD : rD ≤ cD * (k^6 * (L * H^8)))
    (hMean : rMean ≤ cMean * (k^8 * (L * H^6)))
    (hC : rC ≤ cC * (k^10 * (L^4 * H^3)))
    (hG : rG ≤ cG * (k^9 * (L * H^9)))
    (hCommon : wCommon ≤ cCommon * (k^3 * (L * H)))
    (hGwidth : wGwidth ≤ cGwidth * (k^2 * (L * H^2)))
    (hCwidth : wCwidth ≤ cCwidth * (k^2 * (L * H)))
    (hsteps : steps ≤ cSteps * (k^2 * L)) :
    (rD + rMean + rC + rG) *
        (wCommon + wGwidth + wCwidth + steps + k * h) ≤
      (cD + cMean + cC + cG) *
        (cCommon + cGwidth + cCwidth + cSteps + 1) *
        (k^13 * h^9) := by
  have hrank := branch_rank_from_logs k h L H cD cMean cC cG rD rMean rC rG
    hk hh hlog hL hH hD hMean hC hG
  have hw := width_steps_from_logs k h L H cCommon cGwidth cCwidth cSteps
    wCommon wGwidth wCwidth steps hk hh hlog hL hH
    hCommon hGwidth hCwidth hsteps
  exact rank_width_budget k h (rD + rMean + rC + rG)
    (wCommon + wGwidth + wCwidth) steps
    (cD + cMean + cC + cG)
    (cCommon + cGwidth + cCwidth) cSteps
    hk hh hrank hw.1 hw.2

/-- Sums the per-step density-increment costs into the four rank and three
    width budgets used by the final volume estimate. The count hypotheses
    encode the gains `k⁻¹`, `k⁻²`, and `Σ gain = O(L)` from the iteration. -/
theorem iteration_rank_width_ledger
    (k L H dSteps meanSteps cGain gSteps rectSteps steps
      aDsteps aDcost aMeansteps aMeancost aCgain aCcost aGsteps aGcost
      aSteps aCommon aGwidth aRectsteps aCwidth
      rD rMean rC rG wCommon wGwidth wCwidth : Nat)
    (hDsteps : dSteps ≤ aDsteps * (k * L))
    (hDcost : rD ≤ dSteps * (aDcost * (k^5 * H^8)))
    (hMeansteps : meanSteps ≤ aMeansteps * (k^2 * L))
    (hMeancost : rMean ≤ meanSteps * (aMeancost * (k^6 * H^6)))
    (hCgain : cGain ≤ aCgain * L)
    (hCcost : rC ≤ aCcost * (cGain * (k^10 * (L^3 * H^3))))
    (hGsteps : gSteps ≤ aGsteps * (k * L))
    (hGcost : rG ≤ gSteps * (aGcost * (k^8 * H^9)))
    (hSteps : steps ≤ aSteps * (k^2 * L))
    (hCommon : wCommon ≤ steps * (aCommon * (k * H)))
    (hGwidth : wGwidth ≤ gSteps * (aGwidth * (k * H^2)))
    (hRectsteps : rectSteps ≤ aRectsteps * (k^2 * L))
    (hCwidth : wCwidth ≤ rectSteps * (aCwidth * H)) :
    rD ≤ (aDsteps * aDcost) * (k^6 * (L * H^8)) ∧
    rMean ≤ (aMeansteps * aMeancost) * (k^8 * (L * H^6)) ∧
    rC ≤ (aCgain * aCcost) * (k^10 * (L^4 * H^3)) ∧
    rG ≤ (aGsteps * aGcost) * (k^9 * (L * H^9)) ∧
    wCommon ≤ (aSteps * aCommon) * (k^3 * (L * H)) ∧
    wGwidth ≤ (aGsteps * aGwidth) * (k^2 * (L * H^2)) ∧
    wCwidth ≤ (aRectsteps * aCwidth) * (k^2 * (L * H)) ∧
    steps ≤ aSteps * (k^2 * L) := by
  have hk6 : k^6 = k^1 * k^5 := by
    rw [show (6 : Nat) = 1 + 5 by omega, Nat.pow_add]
  have hk8 : k^8 = k^2 * k^6 := by
    rw [show (8 : Nat) = 2 + 6 by omega, Nat.pow_add]
  have hL4 : L^4 = L^1 * L^3 := by
    rw [show (4 : Nat) = 1 + 3 by omega, Nat.pow_add]
  have hk9 : k^9 = k^1 * k^8 := by
    rw [show (9 : Nat) = 1 + 8 by omega, Nat.pow_add]
  have hk3 : k^3 = k^2 * k^1 := by
    rw [show (3 : Nat) = 2 + 1 by omega, Nat.pow_add]
  have hk2 : k^2 = k^1 * k^1 := by
    rw [show (2 : Nat) = 1 + 1 by omega, Nat.pow_add]
  have hDagg : rD ≤ (aDsteps * aDcost) * (k^6 * (L * H^8)) := by
    calc
      rD ≤ dSteps * (aDcost * (k^5 * H^8)) := hDcost
      _ ≤ (aDsteps * (k * L)) * (aDcost * (k^5 * H^8)) :=
        Nat.mul_le_mul_right _ hDsteps
      _ = (aDsteps * aDcost) * (k^6 * (L * H^8)) := by
        rw [hk6]
        simp only [Nat.pow_one]
        ac_rfl
  have hMeanagg : rMean ≤ (aMeansteps * aMeancost) * (k^8 * (L * H^6)) := by
    calc
      rMean ≤ meanSteps * (aMeancost * (k^6 * H^6)) := hMeancost
      _ ≤ (aMeansteps * (k^2 * L)) * (aMeancost * (k^6 * H^6)) :=
        Nat.mul_le_mul_right _ hMeansteps
      _ = (aMeansteps * aMeancost) * (k^8 * (L * H^6)) := by
        rw [hk8]
        ac_rfl
  have hCagg : rC ≤ (aCgain * aCcost) * (k^10 * (L^4 * H^3)) := by
    calc
      rC ≤ aCcost * (cGain * (k^10 * (L^3 * H^3))) := hCcost
      _ ≤ aCcost * ((aCgain * L) * (k^10 * (L^3 * H^3))) :=
        Nat.mul_le_mul_left aCcost (Nat.mul_le_mul_right _ hCgain)
      _ = (aCgain * aCcost) * (k^10 * (L^4 * H^3)) := by
        rw [hL4]
        simp only [Nat.pow_one]
        ac_rfl
  have hGagg : rG ≤ (aGsteps * aGcost) * (k^9 * (L * H^9)) := by
    calc
      rG ≤ gSteps * (aGcost * (k^8 * H^9)) := hGcost
      _ ≤ (aGsteps * (k * L)) * (aGcost * (k^8 * H^9)) :=
        Nat.mul_le_mul_right _ hGsteps
      _ = (aGsteps * aGcost) * (k^9 * (L * H^9)) := by
        rw [hk9]
        simp only [Nat.pow_one]
        ac_rfl
  have hCommonagg : wCommon ≤ (aSteps * aCommon) * (k^3 * (L * H)) := by
    calc
      wCommon ≤ steps * (aCommon * (k * H)) := hCommon
      _ ≤ (aSteps * (k^2 * L)) * (aCommon * (k * H)) :=
        Nat.mul_le_mul_right _ hSteps
      _ = (aSteps * aCommon) * (k^3 * (L * H)) := by
        rw [hk3]
        simp only [Nat.pow_one]
        ac_rfl
  have hGwidthagg : wGwidth ≤ (aGsteps * aGwidth) * (k^2 * (L * H^2)) := by
    calc
      wGwidth ≤ gSteps * (aGwidth * (k * H^2)) := hGwidth
      _ ≤ (aGsteps * (k * L)) * (aGwidth * (k * H^2)) :=
        Nat.mul_le_mul_right _ hGsteps
      _ = (aGsteps * aGwidth) * (k^2 * (L * H^2)) := by
        rw [hk2]
        simp only [Nat.pow_one]
        ac_rfl
  have hCwidthagg : wCwidth ≤ (aRectsteps * aCwidth) * (k^2 * (L * H)) := by
    calc
      wCwidth ≤ rectSteps * (aCwidth * H) := hCwidth
      _ ≤ (aRectsteps * (k^2 * L)) * (aCwidth * H) :=
        Nat.mul_le_mul_right _ hRectsteps
      _ = (aRectsteps * aCwidth) * (k^2 * (L * H)) := by ac_rfl
  exact ⟨hDagg, hMeanagg, hCagg, hGagg, hCommonagg,
    hGwidthagg, hCwidthagg, hSteps⟩

private theorem cube_step (s : Nat) (hs : 4 ≤ s) :
    (s + 1)^3 ≤ 2 * s^3 := by
  have hlinear : 4 * (s + 1) ≤ 5 * s := by omega
  have hpowered := Nat.pow_le_pow_left hlinear 3
  have hscaled : 64 * (s + 1)^3 ≤ 125 * s^3 := by
    simpa [Nat.mul_pow] using hpowered
  have hconstant : 125 * s^3 ≤ 128 * s^3 :=
    Nat.mul_le_mul_right _ (by omega : 125 ≤ 128)
  have hfinal : 64 * (s + 1)^3 ≤ 128 * s^3 := Nat.le_trans hscaled hconstant
  omega

private theorem shifted_cube_le_two_pow (n : Nat) :
    (n + 17)^3 ≤ 2^(n + 16) := by
  induction n with
  | zero => decide
  | succ n ih =>
      have hstep := cube_step (n + 17) (by omega)
      have hnext : n + 18 = n + 17 + 1 := by omega
      have hexp : Nat.succ n + 16 = n + 17 := by omega
      calc
        (Nat.succ n + 17)^3 = (n + 18)^3 := by congr 1 <;> omega
        _ = (n + 17 + 1)^3 := by rw [hnext]
        _ ≤ 2 * (n + 17)^3 := hstep
        _ ≤ 2 * 2^(n + 16) := Nat.mul_le_mul_left 2 ih
        _ = 2^(Nat.succ n + 16) := by
          rw [hexp]
          have hpow : 2^(n + 17) = 2^(n + 16) * 2 := by
            rw [show n + 17 = (n + 16) + 1 by omega, Nat.pow_succ]
          calc
            2 * 2^(n + 16) = 2^(n + 16) * 2 := by omega
            _ = 2^(n + 17) := hpow.symm

private theorem log2_cube_bound (t : Nat) (ht : 16 ≤ t) :
    (t + 1)^3 ≤ 2^t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hbase : 16 + n + 1 = n + 17 := by omega
  have hexp : 16 + n = n + 16 := by omega
  rw [hbase, hexp]
  exact shifted_cube_le_two_pow n

/-- A base-two logarithm representative satisfies the absorption condition
    used by `branch_rank_ledger` once k is large enough. -/
theorem log2_scale_cube_le (k : Nat) (hk : 2^16 ≤ k) :
    (Nat.log2 k + 1)^3 ≤ k := by
  have hk0 : k ≠ 0 := by omega
  have hloglo : 16 ≤ Nat.log2 k := (Nat.le_log2 hk0).2 hk
  have hloghi : 2^(Nat.log2 k) ≤ k :=
    (Nat.le_log2 hk0).1 (Nat.le_refl (Nat.log2 k))
  exact Nat.le_trans (log2_cube_bound (Nat.log2 k) hloglo) hloghi

private theorem log_absorption_ratio (t : Nat) (ht : 16 ≤ t) :
    (t + 2)^3 ≤ 2 * t^3 := by
  have hlinear : 8 * (t + 2) ≤ 9 * t := by omega
  have hpowered := Nat.pow_le_pow_left hlinear 3
  have hscaled : 512 * (t + 2)^3 ≤ 729 * t^3 := by
    simpa [Nat.mul_pow] using hpowered
  have hconstant : 729 * t^3 ≤ 1024 * t^3 :=
    Nat.mul_le_mul_right _ (by omega : 729 ≤ 1024)
  have hfinal : 512 * (t + 2)^3 ≤ 1024 * t^3 := Nat.le_trans hscaled hconstant
  omega

private theorem log_absorption_step (t : Nat) (ht : 16 ≤ t) :
    (t + 1)^3 * (t + 2)^3 ≤ 2 * (t^3 * (t + 1)^3) := by
  have hratio := log_absorption_ratio t ht
  have hmul := Nat.mul_le_mul_left ((t + 1)^3) hratio
  calc
    (t + 1)^3 * (t + 2)^3 ≤ (t + 1)^3 * (2 * t^3) := hmul
    _ = 2 * (t^3 * (t + 1)^3) := by ac_rfl

private theorem shifted_product_cube_le (n : Nat) :
    (n + 32)^3 * (n + 33)^3 ≤ 2^(n + 32) := by
  induction n with
  | zero => decide
  | succ n ih =>
      have hstep := log_absorption_step (n + 32) (by omega)
      have hstep' : (n + 33)^3 * (n + 34)^3 ≤
          2 * ((n + 32)^3 * (n + 33)^3) := by
        have hbase1 : n + 32 + 1 = n + 33 := by omega
        have hbase2 : n + 32 + 2 = n + 34 := by omega
        rw [← hbase1, ← hbase2]
        exact hstep
      have hpow : 2^(n + 33) = 2^(n + 32) * 2 := by
        rw [show n + 33 = (n + 32) + 1 by omega, Nat.pow_succ]
      calc
        (Nat.succ n + 32)^3 * (Nat.succ n + 33)^3 =
            (n + 33)^3 * (n + 34)^3 := by
              rw [show Nat.succ n + 32 = n + 33 by omega,
                show Nat.succ n + 33 = n + 34 by omega]
        _ ≤ 2 * ((n + 32)^3 * (n + 33)^3) := hstep'
        _ ≤ 2 * 2^(n + 32) := Nat.mul_le_mul_left 2 ih
        _ = 2^(n + 33) := by calc
          2 * 2^(n + 32) = 2^(n + 32) * 2 := by omega
          _ = 2^(n + 33) := hpow.symm
        _ = 2^(Nat.succ n + 32) := by
          rw [show Nat.succ n + 32 = n + 33 by omega]

private theorem log_product_cube_bound (t : Nat) (ht : 32 ≤ t) :
    t^3 * (t + 1)^3 ≤ 2^t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h32 : 32 + n = n + 32 := by omega
  have h33 : n + 32 + 1 = n + 33 := by omega
  rw [h32, h33]
  exact shifted_product_cube_le n

/-- Any multiplicative constant up to `log₂ k` is absorbed by the exponential:
    `(c (⌊log₂ k⌋ + 1))^3 ≤ k` for `k ≥ 2^32` and `c ≤ ⌊log₂ k⌋`.
    In particular this handles every fixed big-O constant once k is large
    enough, rather than assuming a unit coefficient on the logarithm. -/
theorem log2_scaled_cube_le (k c : Nat) (hk : 2^32 ≤ k)
    (hc : c ≤ Nat.log2 k) :
    (c * (Nat.log2 k + 1))^3 ≤ k := by
  have hk0 : k ≠ 0 := by omega
  have ht : 32 ≤ Nat.log2 k := (Nat.le_log2 hk0).2 hk
  have hpow : 2^(Nat.log2 k) ≤ k :=
    (Nat.le_log2 hk0).1 (Nat.le_refl (Nat.log2 k))
  calc
    (c * (Nat.log2 k + 1))^3 ≤
        (Nat.log2 k * (Nat.log2 k + 1))^3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) 3
    _ = Nat.log2 k^3 * (Nat.log2 k + 1)^3 := by rw [Nat.mul_pow]
    _ ≤ 2^(Nat.log2 k) := log_product_cube_bound (Nat.log2 k) ht
    _ ≤ k := hpow

/-- End-to-end exponent ledger with explicit coefficients on both logarithmic
    parameters. The sufficient size condition `cL + cH + 1 ≤ log₂ k` absorbs
    those fixed coefficients into a single h satisfying `h^3 ≤ k`. -/
theorem full_volume_from_log2_local_logs
    (k L H cL cH cD cMean cC cG cCommon cGwidth cCwidth cSteps
      rD rMean rC rG wCommon wGwidth wCwidth steps : Nat)
    (hkBig : 2^32 ≤ k)
    (hcoeff : cL + cH + 1 ≤ Nat.log2 k)
    (hLbound : L ≤ cL * (Nat.log2 k + 1))
    (hHbound : H ≤ cH * (Nat.log2 k + 1))
    (hD : rD ≤ cD * (k^6 * (L * H^8)))
    (hMean : rMean ≤ cMean * (k^8 * (L * H^6)))
    (hC : rC ≤ cC * (k^10 * (L^4 * H^3)))
    (hG : rG ≤ cG * (k^9 * (L * H^9)))
    (hCommon : wCommon ≤ cCommon * (k^3 * (L * H)))
    (hGwidth : wGwidth ≤ cGwidth * (k^2 * (L * H^2)))
    (hCwidth : wCwidth ≤ cCwidth * (k^2 * (L * H)))
    (hsteps : steps ≤ cSteps * (k^2 * L)) :
    (rD + rMean + rC + rG) *
        (wCommon + wGwidth + wCwidth + steps +
          k * ((cL + cH + 1) * (Nat.log2 k + 1))) ≤
      (cD + cMean + cC + cG) *
        (cCommon + cGwidth + cCwidth + cSteps + 1) *
        (k^13 * ((cL + cH + 1) * (Nat.log2 k + 1))^9) := by
  let c := cL + cH + 1
  let h := c * (Nat.log2 k + 1)
  have hk : 1 ≤ k := by omega
  have hc : c ≤ Nat.log2 k := by simpa [c] using hcoeff
  have hlog : h^3 ≤ k := by
    simpa [h] using log2_scaled_cube_le k c hkBig hc
  have hh : 1 ≤ h := by
    dsimp [h, c]
    have hcpos : 1 ≤ cL + cH + 1 := by omega
    have htpos : 1 ≤ Nat.log2 k + 1 := by omega
    simpa using Nat.mul_le_mul hcpos htpos
  have hcL : cL ≤ c := by dsimp [c]; omega
  have hcH : cH ≤ c := by dsimp [c]; omega
  have hL : L ≤ h := by
    dsimp [h]
    exact Nat.le_trans hLbound
      (Nat.mul_le_mul_right (Nat.log2 k + 1) hcL)
  have hH : H ≤ h := by
    dsimp [h]
    exact Nat.le_trans hHbound
      (Nat.mul_le_mul_right (Nat.log2 k + 1) hcH)
  have hresult := full_volume_from_local_logs k h L H
    cD cMean cC cG cCommon cGwidth cCwidth cSteps
    rD rMean rC rG wCommon wGwidth wCwidth steps
    hk hh hlog hL hH hD hMean hC hG hCommon hGwidth hCwidth hsteps
  simpa [h, c] using hresult

/-- Composes the one-step iteration costs, the constant-aware logarithm
    absorption, and the orbit-volume product into one conditional size bound.
    The only analytic inputs are the explicit step/gain and per-unit costs. -/
theorem full_volume_from_log2_iteration
    (k L H cL cH dSteps meanSteps cGain gSteps rectSteps steps
      aDsteps aDcost aMeansteps aMeancost aCgain aCcost aGsteps aGcost
      aSteps aCommon aGwidth aRectsteps aCwidth
      rD rMean rC rG wCommon wGwidth wCwidth : Nat)
    (hkBig : 2^32 ≤ k)
    (hcoeff : cL + cH + 1 ≤ Nat.log2 k)
    (hLbound : L ≤ cL * (Nat.log2 k + 1))
    (hHbound : H ≤ cH * (Nat.log2 k + 1))
    (hDsteps : dSteps ≤ aDsteps * (k * L))
    (hDcost : rD ≤ dSteps * (aDcost * (k^5 * H^8)))
    (hMeansteps : meanSteps ≤ aMeansteps * (k^2 * L))
    (hMeancost : rMean ≤ meanSteps * (aMeancost * (k^6 * H^6)))
    (hCgain : cGain ≤ aCgain * L)
    (hCcost : rC ≤ aCcost * (cGain * (k^10 * (L^3 * H^3))))
    (hGsteps : gSteps ≤ aGsteps * (k * L))
    (hGcost : rG ≤ gSteps * (aGcost * (k^8 * H^9)))
    (hSteps : steps ≤ aSteps * (k^2 * L))
    (hCommon : wCommon ≤ steps * (aCommon * (k * H)))
    (hGwidth : wGwidth ≤ gSteps * (aGwidth * (k * H^2)))
    (hRectsteps : rectSteps ≤ aRectsteps * (k^2 * L))
    (hCwidth : wCwidth ≤ rectSteps * (aCwidth * H)) :
    (rD + rMean + rC + rG) *
        (wCommon + wGwidth + wCwidth + steps +
          k * ((cL + cH + 1) * (Nat.log2 k + 1))) ≤
      (aDsteps * aDcost + aMeansteps * aMeancost +
        aCgain * aCcost + aGsteps * aGcost) *
      (aSteps * aCommon + aGsteps * aGwidth +
        aRectsteps * aCwidth + aSteps + 1) *
      (k^13 * ((cL + cH + 1) * (Nat.log2 k + 1))^9) := by
  have hledger := iteration_rank_width_ledger
    k L H dSteps meanSteps cGain gSteps rectSteps steps
    aDsteps aDcost aMeansteps aMeancost aCgain aCcost aGsteps aGcost
    aSteps aCommon aGwidth aRectsteps aCwidth
    rD rMean rC rG wCommon wGwidth wCwidth
    hDsteps hDcost hMeansteps hMeancost hCgain hCcost hGsteps hGcost
    hSteps hCommon hGwidth hRectsteps hCwidth
  rcases hledger with
    ⟨hD, hMean, hC, hG, hCommon', hGwidth', hCwidth', hSteps'⟩
  exact full_volume_from_log2_local_logs k L H cL cH
    (aDsteps * aDcost) (aMeansteps * aMeancost)
    (aCgain * aCcost) (aGsteps * aGcost)
    (aSteps * aCommon) (aGsteps * aGwidth)
    (aRectsteps * aCwidth) aSteps
    rD rMean rC rG wCommon wGwidth wCwidth steps
    hkBig hcoeff hLbound hHbound
    hD hMean hC hG hCommon' hGwidth' hCwidth' hSteps'

def rootFloorAux (x y : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
      if (b + 1)^13 * y^9 ≤ x then b + 1 else rootFloorAux x y b

def rootScale (x y : Nat) : Nat := rootFloorAux x y x

theorem rootFloorAux_le (x y b : Nat) : rootFloorAux x y b ≤ b := by
  induction b with
  | zero => simp [rootFloorAux]
  | succ b ih =>
      simp only [rootFloorAux]
      split <;> omega

theorem rootFloorAux_spec (x y b : Nat) :
    rootFloorAux x y b ^ 13 * y^9 ≤ x ∧
      ∀ n ≤ b, n^13 * y^9 ≤ x → n ≤ rootFloorAux x y b := by
  induction b with
  | zero =>
      simp [rootFloorAux]
  | succ b ih =>
      simp only [rootFloorAux]
      by_cases h : (b + 1)^13 * y^9 ≤ x
      · simp only [ite_eq_left h]
        refine ⟨h, ?_⟩
        intro n hn hnval
        omega
      · simp only [ite_eq_right h]
        refine ⟨ih.1, ?_⟩
        intro n hn hnval
        by_cases heq : n = b + 1
        · subst n
          exact False.elim (h hnval)
        · exact ih.2 n (by omega) hnval

theorem rootScale_bounds (x y : Nat) (hy : 0 < y) (hroot : y^9 ≤ x) :
    rootScale x y ^ 13 * y^9 ≤ x ∧ x < (rootScale x y + 1)^13 * y^9 := by
  have hspec := rootFloorAux_spec x y x
  let k := rootScale x y
  have hbase : k^13 * y^9 ≤ x := by simpa [k, rootScale] using hspec.1
  have hle : k ≤ x := by
    simpa [k, rootScale] using rootFloorAux_le x y x
  have hy9pos : 1 ≤ y^9 := Nat.one_le_pow 9 y hy
  have hxpos : 1 ≤ x := Nat.le_trans hy9pos hroot
  have hkpos : 0 < k := by
    have h1 : 1^13 * y^9 ≤ x := by simpa using hroot
    have hmax := hspec.2 1 (by omega) h1
    have hmax' : 1 ≤ k := by simpa [k, rootScale] using hmax
    omega
  have hupper : x < (k + 1)^13 * y^9 := by
    by_cases heq : k = x
    · rw [heq]
      have hxpow : x + 1 ≤ (x + 1)^13 :=
        Nat.le_self_pow (n := 13) (by omega) (x + 1)
      have hmul : x + 1 ≤ (x + 1)^13 * y^9 := by
        calc
          x + 1 ≤ (x + 1)^13 := hxpow
          _ = (x + 1)^13 * 1 := by simp
          _ ≤ (x + 1)^13 * y^9 := Nat.mul_le_mul_left _ hy9pos
      omega
    · have hklt : k < x := by omega
      have hnext : k + 1 ≤ x := by omega
      have hnot : ¬ ((k + 1)^13 * y^9 ≤ x) := by
        intro hleNext
        have hmax := hspec.2 (k + 1) hnext hleNext
        have hcontr : k + 1 ≤ k := by simpa [k, rootScale] using hmax
        omega
      omega
  exact ⟨hbase, hupper⟩

theorem exponent_conversion
    (x y k m : Nat)
    (hkpos : 0 < k) (hmpos : 0 < m)
    (hk : x < (k + 1)^13 * y^9)
    (hm : x < (m + 1) * y) :
    x^14 ≤ 2^26 * (k * m)^13 * y^22 := by
  have hkstep : k + 1 ≤ 2 * k := by omega
  have hmstep : m + 1 ≤ 2 * m := by omega
  have hrootPow : (k + 1)^13 ≤ (2 * k)^13 := Nat.pow_le_pow_left hkstep 13
  have hroot : (k + 1)^13 * y^9 ≤ 2^13 * k^13 * y^9 := by
    calc
      (k + 1)^13 * y^9 ≤ (2 * k)^13 * y^9 := Nat.mul_le_mul_right (y^9) hrootPow
      _ = 2^13 * k^13 * y^9 := by simp [Nat.mul_pow, Nat.mul_assoc]
  have hxA : x ≤ 2^13 * k^13 * y^9 := by omega
  have hmMul : (m + 1) * y ≤ (2 * m) * y := Nat.mul_le_mul_right y hmstep
  have hxB : x ≤ 2 * m * y := by omega
  have hxPow : x^13 ≤ (2 * m * y)^13 := Nat.pow_le_pow_left hxB 13
  have hprod : x^13 * x ≤ (2 * m * y)^13 * (2^13 * k^13 * y^9) :=
    Nat.mul_le_mul hxPow hxA
  have hmain : x^14 ≤ (2^13 * k^13 * y^9) * (2 * m * y)^13 := by
    rw [Nat.pow_succ]
    calc
      x^13 * x ≤ (2 * m * y)^13 * (2^13 * k^13 * y^9) := hprod
      _ = (2^13 * k^13 * y^9) * (2 * m * y)^13 := Nat.mul_comm _ _
  calc
    x^14 ≤ (2^13 * k^13 * y^9) * (2 * m * y)^13 := hmain
    _ = 2^26 * (k * m)^13 * y^22 := by
      rw [show (26 : Nat) = 13 + 13 by omega, Nat.pow_add]
      rw [show (22 : Nat) = 9 + 13 by omega, Nat.pow_add]
      rw [Nat.mul_pow]
      simp only [Nat.mul_pow]
      ac_rfl

/-- The same power-form lower bound with an arbitrary multiplicative
    threshold constant, as required when the volume ledger has absolute
    implicit constants. -/
theorem exponent_conversion_with_constant
    (x y k m C : Nat)
    (hkpos : 0 < k) (hmpos : 0 < m)
    (hk : x < C * ((k + 1)^13 * y^9))
    (hm : x < (m + 1) * y) :
    x^14 ≤ (2^26 * C) * (k * m)^13 * y^22 := by
  have hkstep : k + 1 ≤ 2 * k := by omega
  have hmstep : m + 1 ≤ 2 * m := by omega
  have hrootPow : (k + 1)^13 ≤ (2 * k)^13 := Nat.pow_le_pow_left hkstep 13
  have hroot : (k + 1)^13 * y^9 ≤ 2^13 * k^13 * y^9 := by
    calc
      (k + 1)^13 * y^9 ≤ (2 * k)^13 * y^9 := Nat.mul_le_mul_right (y^9) hrootPow
      _ = 2^13 * k^13 * y^9 := by simp [Nat.mul_pow, Nat.mul_assoc]
  have hxBound : x ≤ C * ((k + 1)^13 * y^9) := by omega
  have hxA : x ≤ C * (2^13 * k^13 * y^9) :=
    Nat.le_trans hxBound (Nat.mul_le_mul_left C hroot)
  have hmMul : (m + 1) * y ≤ (2 * m) * y := Nat.mul_le_mul_right y hmstep
  have hxB : x ≤ 2 * m * y := by omega
  have hxPow : x^13 ≤ (2 * m * y)^13 := Nat.pow_le_pow_left hxB 13
  have hprod : x^13 * x ≤ (2 * m * y)^13 * (C * (2^13 * k^13 * y^9)) :=
    Nat.mul_le_mul hxPow hxA
  have hmain : x^14 ≤ (C * (2^13 * k^13 * y^9)) * (2 * m * y)^13 := by
    rw [Nat.pow_succ]
    calc
      x^13 * x ≤ (2 * m * y)^13 * (C * (2^13 * k^13 * y^9)) := hprod
      _ = (C * (2^13 * k^13 * y^9)) * (2 * m * y)^13 := Nat.mul_comm _ _
  calc
    x^14 ≤ (C * (2^13 * k^13 * y^9)) * (2 * m * y)^13 := hmain
    _ = (2^26 * C) * (k * m)^13 * y^22 := by
      rw [show (26 : Nat) = 13 + 13 by omega, Nat.pow_add]
      rw [show (22 : Nat) = 9 + 13 by omega, Nat.pow_add]
      rw [Nat.mul_pow]
      simp only [Nat.mul_pow]
      ac_rfl

theorem rounded_scale_conversion (x y : Nat)
    (hy : 0 < y) (hroot : y^9 ≤ x) (hxy : y ≤ x) :
    x^14 ≤ 2^26 * (rootScale x y * (x / y))^13 * y^22 := by
  have hk := rootScale_bounds x y hy hroot
  have hy9pos : 1 ≤ y^9 := Nat.one_le_pow 9 y hy
  have hxpos : 1 ≤ x := Nat.le_trans hy9pos hroot
  have hkpos : 0 < rootScale x y := by
    have hspec := rootFloorAux_spec x y x
    have h1 : 1^13 * y^9 ≤ x := by simpa using hroot
    have hmax := hspec.2 1 (by omega) h1
    have hmax' : 1 ≤ rootScale x y := by simpa [rootScale] using hmax
    omega
  have hmpos : 0 < x / y := Nat.div_pos hxy hy
  have hm : x < (x / y + 1) * y := by
    calc
      x = y * (x / y) + x % y := (Nat.div_add_mod x y).symm
      _ < y * (x / y) + y := Nat.add_lt_add_left (Nat.mod_lt x hy) _
      _ = (x / y + 1) * y := by
        rw [Nat.add_mul]
        simp [Nat.mul_comm]
  exact exponent_conversion x y (rootScale x y) (x / y) hkpos hmpos hk.2 hm

/-- Rounded scale conversion for an arbitrary multiplicative threshold
    constant. The root scale is taken at `x / C`, so the final power-form
    lower bound retains the explicit loss factor `C`. -/
theorem rounded_scale_conversion_with_constant (x y C : Nat)
    (hy : 0 < y) (hC : 0 < C) (hroot : C * y^9 ≤ x) :
    x^14 ≤ (2^26 * C) *
      (rootScale (x / C) y * (x / y))^13 * y^22 := by
  have hy9pos : 1 ≤ y^9 := Nat.one_le_pow 9 y hy
  have hy9div : y^9 ≤ x / C :=
    (Nat.le_div_iff_mul_le hC).2 (by simpa [Nat.mul_comm] using hroot)
  have hk := rootScale_bounds (x / C) y hy hy9div
  let k := rootScale (x / C) y
  have hkpos : 0 < k := by
    have hspec := rootFloorAux_spec (x / C) y (x / C)
    have h1 : 1^13 * y^9 ≤ x / C := by simpa using hy9div
    have hdivpos : 1 ≤ x / C := Nat.le_trans hy9pos hy9div
    have hmax := hspec.2 1 (by omega) h1
    have hmax' : 1 ≤ k := by simpa [k, rootScale] using hmax
    omega
  have hkupper : x < C * ((k + 1)^13 * y^9) := by
    have hdivstrict : x / C < (k + 1)^13 * y^9 := by simpa [k] using hk.2
    have hdivsucc : x / C + 1 ≤ (k + 1)^13 * y^9 := Nat.succ_le_of_lt hdivstrict
    exact Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ x hC)
      (Nat.mul_le_mul_left C hdivsucc)
  have hy_le_x : y ≤ x := by
    have hy_le_pow : y ≤ y^9 := Nat.le_self_pow (n := 9) (by omega) y
    have hy_le_Cy : y ≤ C * y^9 := by
      calc
        y ≤ C * y := by
          have h := Nat.mul_le_mul_right y (show 1 ≤ C by omega)
          simpa [Nat.mul_comm] using h
        _ ≤ C * y^9 := Nat.mul_le_mul_left C hy_le_pow
    exact Nat.le_trans hy_le_Cy hroot
  have hmpos : 0 < x / y := Nat.div_pos hy_le_x hy
  have hm : x < (x / y + 1) * y := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ x hy
  simpa [k] using exponent_conversion_with_constant
    x y k (x / y) C hkpos hmpos hkupper hm

end Erdos787LowerBound
