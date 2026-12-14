import Erdos787Analytic.Sub428Delete425

/- Logic check on the integrated modules. No existence of a counterexample
   is being asserted. The counting-to-contradiction lines are extracted
   from Sub233Assembly.nearAmbient233, with the tuple given directly. -/
open Erdos787Analytic Erdos787Analytic.Sub87IntervalFinal
open Erdos787Analytic.Sub233Assembly Erdos787Analytic.Sub366Bridge
open Erdos787Analytic.Sub302KmAssembly Erdos787Analytic.Sub427Drop425
open Erdos787Analytic.Sub428Delete425 Erdos787Analytic.Sub426Window425
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub430Logic429
set_option maxRecDepth 8192
variable {k kf : ℕ} {C : ℝ}

def NoProduced (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f → False

def NoThreshold (k : ℕ) : Prop :=
  ∀ (X Y : Finset ℤ) (d : ℕ), Sub39FinalAssembly.ThresholdData k X Y d →
    oneThirteenthThreshold (1 / 1024) k ≤ (X.card:ℝ) → False

theorem noProduced_iff_noThreshold : NoProduced kf ↔ NoThreshold kf := by
  constructor
  · intro hn X Y d hdata hthrX
    obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
      hthrXp⟩ := ssv87_of_thresholdData hdata hthrX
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
    exact hn (N:=N) (X:=X) (Y:=Y) (d:=d) (Y0:=Y0) (Xp:=Xp) (X'':=X'') (f:=f)
      ⟨hdata,hthrX,hY0Y,hY0diag,hXpsub,hXpdouble,hXpdiag,hXpne,hthrXp,
       hX''sub,hX''card,hf,hNgt,hNle,hNbound,hNodd⟩
  · intro hn N _ X Y Y0 Xp X'' d f ht
    exact hn X Y d ht.1 ht.2.1

theorem rescue_iff (hC : 0 ≤ C) (hKM : KMInput230le265 C) :
    Rescue C k ↔ NoProduced k := by
  constructor
  · intro h N _ X Y Y0 Xp X'' d f ht
    obtain ⟨r,hc,h1,h2,h3⟩ := critical_exists hC hKM ht
    rcases h ht r hc with a|a|a
    · exact (not_le.mpr h1) a
    · exact (not_le.mpr h2) a
    · exact (not_le.mpr h3) a
  · intro h N _ X Y Y0 Xp X'' d f ht
    exact (h ht).elim

theorem escape_iff (hC : 0 ≤ C) (hKM : KMInput230le265 C) :
    Escape C k ↔ NoProduced k := by
  constructor
  · exact fun h => (rescue_iff hC hKM).mp (rescue_of_escape h)
  · intro h N _ X Y Y0 Xp X'' d f ht
    exact (h ht).elim

theorem weighted_of_none (h : NoProduced k) : WeightedAt k := by
  intro X Y d hdata hthrX
  exact ((noProduced_iff_noThreshold.mp h) X Y d hdata hthrX).elim

theorem noProduced_of_count (hCountingProd233 : CountingInputProd233 kf) :
    NoProduced kf := by
  intro N _ X Y Y0 Xp X'' d f ht
  obtain ⟨hdata,hthrX,hY0Y,hY0diag,hXpsub,hXpdouble,hXpdiag,hXpne,hthrXp,
       hX''sub,hX''card,hf,hNgt,hNle,hNbound,hNodd⟩ := ht
  have hk2 := (Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hk1 : 1 ≤ kf := by omega
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) := hdata.2.2.2.2.2.2.2.2.2.2
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  have hdata2 := hdata
  obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnearX, _hdiff, _hdle,
    _hrawX, _hkbigX⟩ := hdata2
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨hP1S, hPairS⟩ := hCountingProd233 X Y d hdata hthrX Y0 Xp hY0Y hY0diag
    hXpsub hXpdouble hXpdiag hXpne hthrXp N X'' f hX''sub hX''card hf
    hNgt hNle hNbound hNodd
  obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
    hdensityDd, _Apkg, _τpkg, _hAeq, _hτeq, _hτposPkg, _hAgePkg,
    _hAlePkg, _hAeqsumPkg⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
      hX''sub hX''card hf
  have hDdLeMdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
    have h1 := Sub69MdblBound.one_le_Dd hk1
    have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [heq]
    linarith
  have hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) :=
    sub81_density_M_of_density_D (Sub69MdblBound.one_le_Dd hk1)
      hDdLeMdbl hdensityDd
  have hKpos166 : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hKge1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith
  have hτge : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
        / (2 * (8 * Real.exp (363 * (kf : ℝ))))
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
    le_trans ((div_le_div_iff_of_pos_right
        (mul_pos (by norm_num) hKpos166)).mpr hdensity)
      (Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hKpos166 hP1S)
  have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
    sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
      hX''card hf hthrXp
  have hthresh_raw := Sub166AssemblyScale.sigma44_collision166 (k := kf) (Nnat := N)
    (M := Sub69MdblBound.Mdbl kf) (K := 8 * Real.exp (363 * (kf : ℝ)))
    (δ := 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4))
    (τ₁ := Sub57FinalAssembly.tau1Canon (X''.image f))
    hk2 hMdbl1 hKge1 hlogMdbl le_rfl hτge hlogN hNposR
    (Sub166AssemblyScale.log_two_mul_eight_exp_le (t := (kf : ℝ)))
  have hthresh : (kf : ℝ) * (kf : ℝ) * (N : ℝ) ^ (kf - 1)
      < (∏ r ∈ Finset.range kf,
          Sub44Propagation.sigma44
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) N r)
        * (N : ℝ) ^ kf := by
    simpa [pow_two] using hthresh_raw
  classical
  have hτ1pos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hσnn : ∀ r : ℕ, r < kf →
      0 ≤ Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) N r :=
    fun r _ => Sub44Propagation.sigma44_nonneg hτ1pos.le hKpos166 r
  have hStepAvg : ∀ r : ℕ, r < kf →
      (Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) N r * (N : ℝ))
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ)))) r,
          (((Finset.univ.filter
            (fun (a : ZMod N) =>
              Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
              ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f)
                  (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ)))) (r + 1))).card : ℝ)) :=
    fun r hr => Sub214OffDiag.sum_goodExtensions_ge_of_avgPair_level214
      hSpos hKpos166 hτ1pos r (by
        rcases Nat.eq_zero_or_pos r with hr0 | hr1
        · subst hr0
          exact Sub214OffDiag.avgPair_level_zero214 hNodd hSpos
            (8 * Real.exp (363 * (kf : ℝ)))
        · exact hPairS r hr1 hr)
  obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
    Sub212HRepDown.exists_injective_midpoint_config_avg212
      (S := X''.image f)
      (τ := Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))))
      (σ := Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) N)
      (k := kf) hσnn hStepAvg hthresh
  refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_left) hY0diag hf hno haS haInj (fun i j hij => ?_)
  obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
  exact ⟨c0, hc0mem, hcEq⟩

theorem eventual_weighted_iff :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, WeightedAt k ↔ NoProduced k := by
  obtain ⟨C,hC,hKM⟩ := Sub412KMFinal.exists_KMInput412
  obtain ⟨k₀,h₀⟩ := exists_kf0_km233 hC
  exact ⟨k₀,fun k hk =>
    ⟨fun hw => noProduced_of_count (counting_restricted hC hKM hw (h₀ k hk)),weighted_of_none⟩⟩

theorem equivalent_targets (hC : 0 ≤ C) (hKM : KMInput230le265 C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (WeightedAt k ↔ NoProduced k) ∧
      (Rescue C k ↔ NoProduced k) ∧ (Escape C k ↔ NoProduced k) ∧
      (NoProduced k ↔ NoThreshold k) := by
  obtain ⟨k₀,h₀⟩ := eventual_weighted_iff
  exact ⟨k₀,fun k hk => ⟨h₀ k hk,rescue_iff hC hKM,escape_iff hC hKM,noProduced_iff_noThreshold⟩⟩

/-- The synchronized contradiction approach, phrased as a single open goal.
No standalone pattern prohibition is assumed. -/
def ExcludeDrop (C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f →
    ∀ r : ℕ, let S := X''.image f
    Critical C k S r →
    mu S (r+1) < Real.exp (-budget k S) * mu S r →
    q S (r+2) < Real.exp (-budget k S) * wedge S r →
    (∑ y ∈ rich k S r, e S y) < δ k S * q S (r+1) →
    ((exceptions k S r).card:ℝ) < (1+2*((r:ℝ)+1)) * δ k S * q S (r+1) →
    False

theorem exclude_iff (hC : 0 ≤ C) (hKM : KMInput230le265 C) :
    ExcludeDrop C k ↔ NoProduced k := by
  constructor
  · intro hn N _ X Y Y0 Xp X'' d f ht
    obtain ⟨r,hc,h1,h2,h3⟩ := critical_exists hC hKM ht
    exact hn ht r hc h1 h2 h3 (prevalence ht hc h1)
  · intro hn N _ X Y Y0 Xp X'' d f ht
    exact (hn ht).elim

open Erdos787Analytic.Sub401Endpoint
theorem endpoint_of_exclude (hC : 0 ≤ C) (hKM : KMInput230le265 C)
    (hx : ∃ W : ℕ, ∀ k ≥ W, ExcludeDrop C k) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
        ∧ B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨W,hw⟩ := hx
  exact g787_and_g787Real_of_KM_and_weighted287 Sub412KMFinal.exists_KMInput412
    ⟨W,fun k hk => weighted_of_none ((exclude_iff hC hKM).mp (hw k hk))⟩

#print axioms exclude_iff
#print axioms endpoint_of_exclude
#print axioms noProduced_iff_noThreshold
#print axioms equivalent_targets
end Erdos787Analytic.Sub430Logic429
