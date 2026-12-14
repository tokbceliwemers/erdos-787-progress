import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub203HostPrefix

/-!
# Sub208: near-ambient reproved with updated inputs

Scratch only: `C:\Temp\opencode\sub208_nearambient2.lean`.

* ThresholdData production is now the in-tree
  `Sub203HostPrefix.exists_thresholdData203_host`
  (`Sub203HostPrefix.lean:1003-1015`), whose hypotheses are exactly
  `hApos`, `hx : 640000 ≤ log |A|`, the Sub61 package `hx61` at
  `log |A|`, `hc0`, `hc`, `hMboundReal` over `A`, and `hlt`. No
  removed-bound hypothesis is assumed: the A2 component inside that
  lemma is proved via the `(1 + |S|)` translation bound plus the
  `Mr` bound (`stageCandidate203_A2_pair_of_Mr_lt`).
* The counting input is restricted to produced tuples below
  (`CountingInputProd208`): the `Xp` is the `ssv87_of_thresholdData`
  output at a `ThresholdData kf X Y d` with its threshold hypothesis,
  and `(N, X'', f)` is the `exists_odd_N_and_embedding` output at
  that `Xp`. Tracing the previous near-ambient proof: the tuple fed
  to the former unrestricted counting input there was exactly this
  produced tuple (`hXpne`, `hXpdouble`, the Plünnecke-derived real
  `N` bound, `hX''sub`, `hX''card`, `hf`, `hNodd`), so the
  restriction changes nothing at the application site; the extra
  antecedents below (`hY0Y`, the `Y0` diagonal, `Xp ⊆ Y0 ∩ X`, the
  `Xp` diagonal, the threshold export, and the two natural-number
  embedding bounds) are all components of the ssv87 / embedding
  exports, satisfied by construction at that site.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal
open scoped Pointwise

namespace Erdos787Analytic.Sub208NearAmbient

/-- **Produced-tuple counting input.** For every `ThresholdData kf X Y d`
with `oneThirteenthThreshold (1/1024) kf ≤ |X|`, every ssv87 output
`(Y0, Xp)` at that data (verbatim export shape:
`Y0 ⊆ Y`, `∀ y ∈ Y0, y + y ∉ Y`, `Xp ⊆ Y0 ∩ X`, doubling at
`Sub69MdblBound.Dd kf`, `∀ a ∈ Xp, a + a ∉ Y`, `Xp.Nonempty`, and the
threshold export), and every embedding output `(N, X'', f)` at that
`Xp` (verbatim export shape: `X'' ⊆ Xp`, halving, order-2 Freiman
isomorphism, the two natural-number bounds
`4 * |2•Xp - 2•Xp| < N` and `N ≤ 8 * |2•Xp - 2•Xp| + 1`, the real
Plünnecke modulus bound, and `Odd N`), the two counting conclusions
hold verbatim (midpoint bound at denominator `8 * exp (363 * kf)` and
midpoint-extension representation) — which is the single restricted
hypothesis replacing the former unrestricted tuple quantification. -/
def CountingInputProd208 (kf : ℕ) : Prop :=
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
        (((X''.image f).card : ℝ) ^ 2
          / (8 * Real.exp (363 * (kf : ℝ)))
          ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
        Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) 1 0

/-- **Arbitrary-host near-ambient lemma at the 1/13 threshold, updated
inputs.** Hypotheses match `exists_thresholdData203_host` exactly
(`hApos`, `hx`, `hx61`, `hc0`, `hc`, `hMboundReal`, `hlt`; no
removed-bound hypothesis), plus the produced-tuple counting input
`CountingInputProd208` at `kf = ⌊oneThirteenthScale (log |A|)⌋₊`:
`False`. Proof: host production (`exists_thresholdData203_host`,
which also exports the threshold bound at the stage candidate) →
ssv87 → embedding → Plünnecke modulus bound → `CountingInputProd208`
at the produced tuple → density/`tau1Canon` → collision threshold →
good-prefix extension → injective midpoint configuration → Freiman
pullback contradicting `hno`. -/
theorem nearAmbient208 {A : Finset ℤ} {c Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hx : 640000 ≤ Real.log (A.card : ℝ))
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale (Real.log (A.card : ℝ))
      ∧ 1 ≤ Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * (((Nat.floor
        (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      * (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ)))))
    (hCountingProd208 : CountingInputProd208
      (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))) :
    False := by
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := hx61.2.2
  have hk2 : 2 ≤ kf := Nat.le_floor hx61.2.1
  have hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ) := hx61.1
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) := hkbig
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  obtain ⟨_t, i, Sfail, d, _htle, _htgt, _hi0, _hit, _hSsub, _hSfree, _hfail,
    _hDle, _hnearAmb, hdata, hthrX⟩ :=
    Sub203HostPrefix.exists_thresholdData203_host hApos hx hx61 hc0 hc
      hMboundReal hlt
  have hdata2 := hdata
  obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnearX, _hdiff, _hdle,
    _hrawX, _hkbigX⟩ := hdata2
  obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
    hthrXp⟩ := ssv87_of_thresholdData hdata hthrX
  have havoid : ∀ y ∈ Y0 ∩ Sub203HostPrefix.stageCandidate203
        (Sub203HostPrefix.hostZ203 kf A) i Sfail,
      y + y ∉ Sub203HostPrefix.hostZ203 kf A i :=
    fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
  obtain ⟨N, X'', f, hNodd, hNgt, hNle, hX''sub, hX''card, hf⟩ :=
    exists_odd_N_and_embedding hXpne
  have hNposNat : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  haveI : NeZero N := ⟨hNposNat.ne'⟩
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
  obtain ⟨hP1S, hRepS⟩ := hCountingProd208
    (Sub203HostPrefix.stageCandidate203 (Sub203HostPrefix.hostZ203 kf A) i Sfail)
    (Sub203HostPrefix.hostZ203 kf A i) d hdata hthrX Y0 Xp hY0Y hY0diag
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
  have hKpos : (0 : ℝ) < (8 * Real.exp (363 * (kf : ℝ))) * 1 ^ 0 := by
    simp only [pow_zero, mul_one]
    positivity
  obtain ⟨τ, σ, _hτeq, _hσeq, hσnn, hpos, htauavg, hsigmaavg, hthresh2,
    _hτ1, _hclosed⟩ :=
    Sub59MidAvgExt.exists_tau_sigma_of_midAvgExtRep44
      (S := X''.image f) (k := kf)
      hNodd hSpos hKpos (Sub57FinalAssembly.tau1Canon_pos hSpos)
      (Sub57FinalAssembly.midRepSum44_eq_sum_midpointExt1 hNodd _).le
      rfl hRepS (by simpa only [pow_zero, mul_one] using hthresh)
  classical
  have hStep : ∀ r, r < kf → ∀ y ∈ goodPrefixes (X''.image f) τ r,
      σ r * (N : ℝ) ≤
        (((Finset.univ.filter
          (fun (a : ZMod N) =>
            Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
            ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f) τ (r + 1))).card
          : ℝ)) :=
    fun r hr y hy =>
      Sub38ExtensionEnergy.hStep_of_pairEnergy_avgHalf_forall
        (fun y' hy' => hpos r hr y' hy')
        (fun y' hy' => htauavg r hr y' hy')
        (fun y' hy' => hsigmaavg r hr y' hy') y hy
  obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
    exists_injective_midpoint_config_of_good_prefixes
      (S := X''.image f) (τ := τ) (σ := σ) (k := kf)
      hσnn hStep hthresh2
  refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
    (hX''sub.trans hXpsub) havoid hf hno haS haInj (fun i j hij => ?_)
  obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
  exact ⟨c0, hc0mem, hcEq⟩

end Erdos787Analytic.Sub208NearAmbient

#print axioms Erdos787Analytic.Sub208NearAmbient.CountingInputProd208
#print axioms Erdos787Analytic.Sub208NearAmbient.nearAmbient208
