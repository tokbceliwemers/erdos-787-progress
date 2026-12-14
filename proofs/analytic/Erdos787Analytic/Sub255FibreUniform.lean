import Erdos787Analytic.Sub252MainTerm

open Erdos787Analytic
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub252MainTerm
open scoped BigOperators
namespace Erdos787Analytic.Sub255FibreUniform

/-- Copy of shortcut `pairSet_ext` (root file, lines 11-19). -/
theorem pairSet_ext {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {r : ℕ} (y : Fin r → ZMod N) :
    pairSet241c S (extSet38 S r y) = (pairEnergy38 S r y : ℝ) := by
  classical
  have hfilter (p : ZMod N × ZMod N) :
      p.1 + p.2 ∈ twoS38 S ↔ ∃ z ∈ S, p.1 + p.2 = z + z := by
    simp only [twoS38, Finset.mem_image, eq_comm]
  unfold pairSet241c pairEnergy38
  rw [Finset.filter_congr (fun p _ => hfilter p)]

/-- **Minimal (fibre-only) uniform hypothesis, integer form.**
Only `A = Xpp` itself and `A = Xpp.filter (f · ∈ E_y)` for
`y ∈ goodPrefixes S (tau44 τ₁ K) r`, `S = Xpp.image f`. -/
def FibreUniformInt255 {N : ℕ} [NeZero N] (Xpp : Finset ℤ) (f : ℤ → ZMod N)
    (K : ℝ) : Prop :=
  (Xpp.card : ℝ) ^ 2 ≤ K * intPairCount Xpp Xpp ∧
    ∀ r : ℕ, ∀ y ∈ goodPrefixes (Xpp.image f)
        (tau44 (Sub57FinalAssembly.tau1Canon (Xpp.image f)) K) r,
      (((Xpp.filter (fun a => f a ∈ extSet38 (Xpp.image f) r y)).card : ℝ)) ^ 2
        ≤ K * intPairCount Xpp (Xpp.filter (fun a => f a ∈ extSet38 (Xpp.image f) r y))

/-- Fibre-only integer ⇒ fibre-only modular:
`|S|² ≤ K·pairSet S S` and `|E_y|² ≤ K·pairSet S E_y` for good `y`. -/
theorem fibreUniformZMod255 {N : ℕ} [NeZero N] {Xpp : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑Xpp : Set ℤ) (↑(Xpp.image f) : Set (ZMod N)) f)
    {K : ℝ} (hU : FibreUniformInt255 Xpp f K) :
    ((Xpp.image f).card : ℝ) ^ 2 ≤ K * pairSet241c (Xpp.image f) (Xpp.image f) ∧
      ∀ r : ℕ, ∀ y ∈ goodPrefixes (Xpp.image f)
          (tau44 (Sub57FinalAssembly.tau1Canon (Xpp.image f)) K) r,
        ((extSet38 (Xpp.image f) r y).card : ℝ) ^ 2
          ≤ K * pairSet241c (Xpp.image f) (extSet38 (Xpp.image f) r y) := by
  obtain ⟨hself, hfibre⟩ := hU
  constructor
  · obtain ⟨hpair, hcard⟩ := pairSet_eq_intPairCount_preimage252 hf
      (V := Xpp.image f) (Finset.Subset.refl _)
    have hfilter : Xpp.filter (fun a => f a ∈ Xpp.image f) = Xpp := by
      apply Finset.filter_true_of_mem
      intro a ha
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rw [hfilter] at hpair hcard
    rw [hpair, hcard]
    exact hself
  · intro r y hy
    obtain ⟨hpair, hcard⟩ := pairSet_eq_intPairCount_preimage252 hf
      (V := extSet38 (Xpp.image f) r y) (extSet38_subset _ _ _)
    rw [hpair, hcard]
    exact hfibre r y hy

/-- **Fibre-only analog of shortcut `uniform_supplies_hp1_and_avg`**:
same conclusion, hypothesis weakened from `UniformInt252 Xpp K`
(all `A ⊆ Xpp`) to `FibreUniformInt255 Xpp f K`. -/
theorem fibreUniform_supplies_hp1_and_avg {N : ℕ} [NeZero N] (hNodd : Odd N)
    {Xpp : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑Xpp : Set ℤ) (↑(Xpp.image f) : Set (ZMod N)) f)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hτeq : τ = Sub57FinalAssembly.tau1Canon (Xpp.image f))
    (hU : FibreUniformInt255 Xpp f K) :
    let S := Xpp.image f
    (S.card : ℝ) ^ 2 / K ≤ midRepSum44 S ∧
    ∀ r : ℕ, 1 ≤ r →
      (2 * tau44 τ K (r + 1)) * ((goodPrefixes S (tau44 τ K) r).card : ℝ) ≤
      ∑ y ∈ goodPrefixes S (tau44 τ K) r,
        (pairEnergy38 S r y : ℝ) / (extSet38 S r y).card := by
  classical
  dsimp only
  let S := Xpp.image f
  -- NOTE: τ here is taken to be `tau1Canon S` for the fibre hypothesis;
  -- in the application τ = tau1Canon S. We obtain the two modular inputs:
  have hbase : pairSet241c S S = midRepSum44 S := by
    rw [Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
      (y := (0 : Fin 0 → ZMod N)), ← pairSet_ext, extSet38_zero]
  constructor
  · have h := (fibreUniformZMod255 hf hU).1
    rw [hbase] at h
    exact (div_le_iff₀ hK).2 (h.trans_eq (mul_comm _ _))
  intro r hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hstep : 2 * tau44 τ K (s + 1 + 1) = tau44 τ K (s + 1) / K :=
    (eq_div_iff (ne_of_gt hK)).2 (by
      calc
        (2 * tau44 τ K (s + 1 + 1)) * K = (2 * K) * tau44 τ K (s + 1 + 1) := by ring
        _ = _ := two_mul_K_mul_tau44_succ_succ hK s)
  let good := goodPrefixes S (tau44 τ K) (s + 1)
  change (2 * tau44 τ K (s + 1 + 1)) * (good.card : ℝ) ≤ ∑ y ∈ good, _
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
    (Finset.sum_le_sum (s := good) (fun y hy => show
      2 * tau44 τ K (s + 1 + 1) ≤
        (pairEnergy38 S (s + 1) y : ℝ) / (extSet38 S (s + 1) y).card from by
      have ht := tau44_succ_le_card_extSet38_of_mem_goodPrefixes hy
      have he : (0 : ℝ) < (extSet38 S (s + 1) y).card :=
        (tau44_pos hτ hK _).trans_le ht
      have hy' : y ∈ goodPrefixes (Xpp.image f)
          (tau44 (Sub57FinalAssembly.tau1Canon (Xpp.image f)) K) (s + 1) := by
        rw [← hτeq]; exact hy
      have hp := (fibreUniformZMod255 hf hU).2 (s + 1) y hy'
      rw [pairSet_ext] at hp
      rw [hstep]
      refine (div_le_div_of_nonneg_right ht hK.le).trans ((le_div_iff₀ he).2 ?_)
      calc
        ((extSet38 S (s + 1) y).card : ℝ) / K * (extSet38 S (s + 1) y).card
            = ((extSet38 S (s + 1) y).card : ℝ) ^ 2 / K := by ring
        _ ≤ _ := (div_le_iff₀ hK).2 (hp.trans_eq (mul_comm _ _))))

#print axioms Sub255FibreUniform.fibreUniform_supplies_hp1_and_avg

/-- **Fibre-only analog of shortcut `countingInput_of_produced_uniform`**:
fibre-uniformity at every produced tuple ⇒ `CountingInputProd233 kf`. -/
theorem countingInput_of_produced_fibreUniform (kf : ℕ)
    (hu : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        FibreUniformInt255 Xpp f (8 * Real.exp (363 * (kf : ℝ)))) :
    Sub233Assembly.CountingInputProd233 kf := by
  intro X Y d hdata hthr Y0 Xp hY0 hY0d hsub hdouble hdiag hne hthr'
    N inst Xpp f hpp hhalf hf hNgt hNle hNbound hodd
  let K : ℝ := 8 * Real.exp (363 * (kf : ℝ))
  have hXp : (0 : ℝ) < Xp.card := by exact_mod_cast Finset.Nonempty.card_pos hne
  have hXpp : (0 : ℝ) < Xpp.card := by linarith
  have hs : 0 < (Xpp.image f).card := Finset.Nonempty.card_pos (Finset.Nonempty.image
    (Finset.card_pos.mp (by exact_mod_cast hXpp)) f)
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f :=
    ⟨hdata, hthr, hY0, hY0d, hsub, hdouble, hdiag, hne, hthr', hpp, hhalf, hf, hNgt,
      hNle, hNbound, hodd⟩
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨hp1, havg⟩ := fibreUniform_supplies_hp1_and_avg hodd hf hK
    (Sub57FinalAssembly.tau1Canon_pos hs) rfl (hu hprod)
  exact ⟨hp1, fun r hr _ => havg r hr⟩

#print axioms Erdos787Analytic.Sub255FibreUniform.countingInput_of_produced_fibreUniform

end Erdos787Analytic.Sub255FibreUniform
