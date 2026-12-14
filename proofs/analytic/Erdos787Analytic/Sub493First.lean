import Erdos787Analytic.Sub490Weighted
import Erdos787Analytic.Sub252MainTerm
import Erdos787Analytic.Sub255FibreUniform
import Erdos787Analytic.Sub479KM
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub237HFNum

/-!
# Sub484 (scratch): `FirstMoment247` at produced tuples — KM/`hp1` alone is
quantitatively insufficient (barriers §3); proved modulo the quoted
produced hypothesis `UniformInt252` at `(Dd kf)^C0` (§4, Sub250+Sub252);
`t0 ≤ τ(0) = τ₁` from Sub412 KM level-0 (§2); `HNum1_483` disposed (§5–§6:
level-1 hybrid ported to `KMInput230le265` proves `AvgPairWeak` at `r=1`
directly, so `HNum1_483` is deleted from the Sub490 package).

Scratch only: `C:\Temp\opencode\sub484_first.lean` (+ `.md` report).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub484_first.lean` (retry once on olean
errors). No `sorry`/`native_decide`. Namespace
`Erdos787Analytic.Sub493First`.

## Headlines (details in the `.md`)

* `t0 = τ(0)` identification (§2): `tau44 τ₁ K 0 = τ₁` (truncated
  subtraction, Sub44 `tau44_zero`), and at produced tuples
  `t0 := |S|·exp(−C·(B237 kf)^12)/2 ≤ tau1Canon S = tau44 … 0` from KM
  level-0 (Sub412, any `C ≥ 0`, via Sub479 `km_midRep476`) +
  `ℓ_S ≤ B237 kf` (Sub230 density floor). So the `2t0` in
  `FirstMoment247` is `≤ 2τ(0)`, but this identification alone does not
  prove the first moment (next bullet).
* `Σ_p|T_p|` mapping (§3): `Σ_{p good}|T_p| = Σ_{x∈S} pairSet(E_x)`
  (Sub250 identity, restated), `#good = pairSet(S) = pairEnergy(0)`.
  The best bound KM at the level-1 fibres + diagonal + `good_1` mass
  gives is `Σ|T_p| ≥ (τ₁·L(τ₁)/2)·#good` with
  `L(τ₁)=exp(−C·(log(2N/τ₁))^12)` (proved, `sum_Tfin_ge_km484`), i.e. it
  would need `L(τ₁) ≥ 4t0/τ₁`; at density-floor scale
  `log(2N/τ₁) ≈ B237 + C·B237^12`, so `L(τ₁)` is smaller than the needed
  factor by `exp(−C·Λ₁^12 + C·B237^12)` — the exact shortfall (§3 barriers).
  Formalised barriers for the Sub250 CS route: KM level-0 gives
  `MainTerm250` only with `lam1 = α/L_B` (`mainTerm_of_km484`), and then
  budget `4·lam1·lam2·L_B ≤ α²` is *false* whenever `α ≤ lam2`
  (`km_budget1_false484`; `α ≤ lam2` is necessary for `FibrePair250`,
  `alpha_le_lam2_of_fibrePair484`); overshoot factor `4·lam2/α ≥ 4`.
  The `363kf` form of `hp1` (`lam1 = 8α·e^{363kf}`) needs
  `32·lam2·e^{363kf}·L_C ≤ α`, incompatible with the `hkfBig` budget
  `C·Λ₁^12 ≤ kf` by the factor `exp(363kf − C·B237^12)`
  (`hp1_363_budget_incompatible484`). Conclusion: `FirstMoment247` does
  **not** follow from `hp1`/KM level-0 alone; it needs `MainTerm250`
  with `lam1 = (Dd kf)^{O(1)}` (main-term precision `θ ≥ α/(Dd kf)^{O(1)}`,
  stronger than KM `θ ≥ exp(−C·B^12)`), exactly as Sub250/Sub252 found.
* Positive result (§4): modulo the quoted produced hypothesis
  `UniformInt252 X'' ((Dd kf)^C0)` (`C0 ≤ 200`, Sub252 — every
  `A ⊆ X''` has `|A|² ≤ (Dd kf)^C0·intPairCount X'' A`), at every
  produced tuple `FirstMoment247 (C:=C)` holds for every `1 ≤ C`
  (`firstMoment_produced_of_uniform484`), by Sub252
  `MainTerm250_of_uniform252`/`FibrePair250_of_uniform252` +
  `budgets_produced252` + Sub250 `FirstMoment247_of_equid250`.
  KM is used only to supply an unconditional `C ≥ 1`
  (`exists_C_ge_one_KM484`, Sub412 + monotonicity in `C`); the
  `(Dd)^{O(1)}` loss is absorbed precisely by the Sub252 budgets
  (`(Dd kf)^{2C0}·exp(−C·B^12) ≪ α²`), while the KM loss
  `exp(−C·B^12)` at `S` is *not* absorbable (barriers above).
* `HNum1_483` verdict (§5–§6): `HNum1_483` is verbatim `HNum235` at
  `r=1` with `τ₁=tau1Canon S`, `K=8exp(363kf)`. Sub237 records
  `HNum235(1)` FALSE at produced scale (subgroup ratio
  `2exp(−C·ℓ^12) → 0`; no in-tree formal disproof — header numerics).
  It is also *unnecessary*: porting Sub237's level-1 hybrid
  `avgPairWeak_level1_hybrid237` from the (false) `KMInput230 C` to
  `KMInput230le265 C` (`pair_div_ge484`, `hybrid484`,
  `avgPairWeak_level1_produced484`) proves the `r=1` AvgPairWeak bound
  directly under the budget `C·Λ₁^12 ≤ kf`. Hence the Sub490 package
  `GapFibre247 + FirstMoment247 + HNum1_483` improves to
  `GapFibre247 + UniformInt252` (⇒ `FirstMoment247`) + KM (Sub412) +
  `hkfBig` ⇒ `WeightedAt kf` (`weightedAt484_of_gap_uniform`,
  `exists_C_kf0_weightedAt484`): `HNum1_483` is disposed.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub247Pairstep
open Erdos787Analytic.Sub250GapFibre
open Erdos787Analytic.Sub252MainTerm
open Erdos787Analytic.Sub255FibreUniform
open Erdos787Analytic.Sub479KM
open Erdos787Analytic.Sub490Weighted
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub493First

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Exact specifications (quoted verbatim) -/

/-- `FirstMoment247` quoted (Sub247Pairstep:385-391):
`2·(|S|·exp(−C·(B237 kf)^12)/2)·#good ≤ Σ_{p good}|T_p|`. -/
theorem firstMoment247_spec484 {C : ℝ} {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    FirstMoment247 (C := C) (kf := kf) S ↔
      2 * ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
          * (((S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ twoS38 S)).card : ℝ)
        ≤ ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ twoS38 S),
            ((Tfin225 S p.1 p.2).card : ℝ) :=
  Iff.rfl

/-- `HNum1_483` quoted (Sub490Weighted:477-492): `HNum235` at `r=1`,
`τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`. -/
theorem hNum1_483_spec484 {kf N : ℕ} [NeZero N] (C : ℝ) (S : Finset (ZMod N)) :
    Sub490Weighted.HNum1_483 (kf := kf) C S ↔
      tau44 (Sub57FinalAssembly.tau1Canon S)
            (8 * Real.exp (363 * (kf : ℝ))) 1
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ 1)
        + 2 * tau44 (Sub57FinalAssembly.tau1Canon S)
            (8 * Real.exp (363 * (kf : ℝ))) (1 + 1)
            * ((goodPrefixes S (tau44
                (Sub57FinalAssembly.tau1Canon S)
                (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ 1)
        / (S.card : ℝ) ^ (1 - 1) :=
  Iff.rfl

/-- `tau44` closed form (Sub44Propagation, TuranConflict:14059-14060). -/
theorem tau44_spec484 (τ₁ K : ℝ) (r : ℕ) :
    tau44 τ₁ K r = τ₁ / (2 * K) ^ (r - 1) :=
  rfl

/-- `tau1Canon` quoted (Sub57FinalAssembly, TuranConflict:17102). -/
theorem tau1Canon_spec484 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Sub57FinalAssembly.tau1Canon S =
      Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) :=
  rfl

/-- `B237` quoted (Sub237HFNum:688). -/
theorem b237_spec484 (kf : ℕ) :
    B237 kf = 1000 * Real.log (kf : ℝ) + 3000 :=
  rfl

/-- `KMInput230le265` quoted (Sub302KmAssembly:83-88). -/
theorem kmInput230le265_spec484 (C : ℝ) :
    KMInput230le265 C ↔
      ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
        T.card ≤ M →
        (T.card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
          ≤ midRepInt T :=
  Iff.rfl

/-- `pairSet241c` quoted (Sub241cPairstep:127-129). -/
theorem pairSet241c_spec484 {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) :
    pairSet241c S U =
      ((((U ×ˢ U).filter
        (fun q => q.1 + q.2 ∈ twoS38 S)).card : ℝ)) :=
  rfl

/-- `Tfin225` quoted (Sub225Q1Clique:544-547): `T_{a,b} = E_a ∩ E_b`,
level-1 fibres `E_a = extSet38 S 1 (fun _ => a)`. -/
theorem tfin225_spec484 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a b : ZMod N) :
    Tfin225 S a b =
      extSet38 S 1 (fun _ => a) ∩ extSet38 S 1 (fun _ => b) :=
  rfl

/-- `#good = pairSet241c S S` (Sub250 `card_good_eq_pairSet250`). -/
theorem card_good_spec484 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (((S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ twoS38 S)).card : ℝ)
      = pairSet241c S S :=
  Sub250GapFibre.card_good_eq_pairSet250 S

/-- `UniformInt252` quoted (Sub252MainTerm:228-229). -/
theorem uniformInt252_spec484 (X'' : Finset ℤ) (lam : ℝ) :
    UniformInt252 X'' lam ↔
      ∀ A ⊆ X'', (A.card : ℝ) ^ 2 ≤ lam * intPairCount X'' A :=
  Iff.rfl

/-- `MainTerm250` quoted (Sub250GapFibre:262-263). -/
theorem mainTerm250_spec484 {N : ℕ} [NeZero N] (lam1 : ℝ) (S : Finset (ZMod N)) :
    MainTerm250 lam1 S ↔
      alpha250 S * (S.card : ℝ) ^ 2 ≤ lam1 * pairSet241c S S :=
  Iff.rfl

/-- `FibrePair250` quoted (Sub250GapFibre:268-272). -/
theorem fibrePair250_spec484 {N : ℕ} [NeZero N] (lam2 : ℝ) (S : Finset (ZMod N)) :
    FibrePair250 lam2 S ↔
      ∀ x ∈ S,
        ((extSet38 S 1 (fun _ => x)).card : ℝ) ≤ lam2 / alpha250 S
          ∨ alpha250 S * ((extSet38 S 1 (fun _ => x)).card : ℝ) ^ 2
            ≤ lam2 * pairSet241c S (extSet38 S 1 (fun _ => x)) :=
  Iff.rfl

/-- KM level-0 pair bound, `hp1` shape (Sub479 `km_pairSet476`):
`|S|²·exp(−CKM·ℓ_S^12) ≤ pairSet(S)`, `ℓ_S = log(2N/|S|)`. -/
theorem hp1_shape484 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) (hS : 0 < S.card) :
    (S.card : ℝ) ^ 2
        * Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12))
      ≤ pairSet241c S S :=
  Sub479KM.km_pairSet476 hKM hNodd S hS

/-! ## §1. Unconditional KM at some `C ≥ 1` (Sub412 + monotonicity) -/

/-- `KMInput230le265` is monotone in `C` (larger `C` weakens the LHS). -/
theorem km_mono484 {C C' : ℝ} (hCC' : C ≤ C') (hKM : KMInput230le265 C) :
    KMInput230le265 C' := by
  intro M T hsub hpos hle
  have hpow : (0 : ℝ) ≤ (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12 := by
    have e : (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12
        = ((Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 6) ^ 2 := by ring
    rw [e]
    exact sq_nonneg _
  have hexp : Real.exp (-(C' * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hCC' hpow
    linarith [h]
  exact le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) (hKM M T hsub hpos hle)

/-- Unconditional KM at some `C ≥ 1` (Sub412 `exists_KMInput412` enlarged). -/
theorem exists_C_ge_one_KM484 :
    ∃ C : ℝ, 1 ≤ C ∧ KMInput230le265 C := by
  obtain ⟨C, _hC, hKM⟩ := Sub412KMFinal.exists_KMInput412
  exact ⟨max C 1, le_max_right C 1, km_mono484 (le_max_left C 1) hKM⟩

/-! ## §2. `t0 ≤ τ(0) = τ₁` from KM level-0 at produced tuples -/

/-- **`|S|·exp(−C·B^12)/2 ≤ τ₁`** (the `le265` port of Sub237
`tau1Canon_ge237`: KM enters only through Sub479 `km_midRep476` at `S`;
`ℓ_S ≤ B237 kf` from the density floor, Sub230). -/
theorem tau1Canon_ge484 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ)) :
    (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2
      ≤ Sub57FinalAssembly.tau1Canon S := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hℓB : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ B237 kf := hℓle
  have hmidKM := Sub479KM.km_midRep476 hKM S hSpos
  have hexp : Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have hpowle : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12 ≤ (B237 kf) ^ 12 :=
      pow_le_pow_left₀ hℓnn hℓB 12
    have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
    linarith [hmul]
  have hmid : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Sub44Propagation.midRepSum44 S :=
    le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hmidKM
  have hdef : Sub57FinalAssembly.tau1Canon S
      = Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) := rfl
  rw [hdef]
  have hdiv : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12)) / (2 * (S.card : ℝ))
      ≤ Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) :=
    (div_le_div_iff_of_pos_right
      (mul_pos (show (0 : ℝ) < 2 by norm_num) hsposR)).mpr hmid
  have heq : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12)) / (2 * (S.card : ℝ))
      = (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 := by
    field_simp
  linarith [hdiv, heq.le]

/-- **`t0 ≤ τ(0)`**: `tau44 τ₁ K 0 = τ₁` (Sub44 `tau44_zero`, truncated
subtraction `(0-1 : ℕ) = 0`), and `t0 = |S|·exp(−C·B^12)/2 ≤ τ₁` by KM
level-0 above. Hence the `2t0` of `FirstMoment247` is at most `2τ(0)`. -/
theorem t0_le_tau44_zero484 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    (K : ℝ) :
    (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2
      ≤ tau44 (Sub57FinalAssembly.tau1Canon S) K 0 := by
  rw [Sub44Propagation.tau44_zero]
  exact tau1Canon_ge484 hCnn hKM hkf2 hSpos hdens

/-- `t0 ≤ τ(0)` at produced tuples (density floor Sub230
`density34_min230`; `Sub486 ell_S_bound482` is the same `ℓ_S ≤ B237`
bound packaged at produced tuples). -/
theorem t0_le_tau44_zero_produced484 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (K : ℝ) :
    ((X''.image f).card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2
      ≤ tau44 (Sub57FinalAssembly.tau1Canon (X''.image f)) K 0 := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hk2 : 2 ≤ kf :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hX''pos : 0 < X''.card := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSpos : 0 < (X''.image f).card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp hX''pos) f)
  exact t0_le_tau44_zero484 hCnn hKM hk2 hSpos hdens34 K

/-! ## §3. The map `Σ_p|T_p| → pair counts`; KM-alone barriers -/

/-- **Triple-count identity** (Sub250 `sum_Tfin_card_eq_sum_pairSet250`,
restated): `Σ_{p good}|T_p| = Σ_{x∈S} pairSet(E_x)` — both sides count
triples `(a,b,x)` with `a+b, a+x, b+x ∈ 2S` (`T_p = E_a ∩ E_b`,
`E_x = extSet38 S 1 (const x)`). -/
theorem sum_Tfin_card_eq484 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ twoS38 S),
        ((Tfin225 S p.1 p.2).card : ℝ))
      = ∑ x ∈ S, pairSet241c S (extSet38 S 1 (fun _ => x)) :=
  Sub250GapFibre.sum_Tfin_card_eq_sum_pairSet250 S

/-- **Best KM-alone first-moment bound**: KM at the level-1 fibres
(Sub479 `km_pairSet_subset476`), downgraded at `|E_x| ≥ τ₁`, summed over
`good_1` (Sub237 `sum_good1_E_ge237`: `Σ_{good_1}|E| ≥ pair(S)/2`), gives
`Σ_p|T_p| ≥ (τ₁·L(τ₁)/2)·#good`, `L(τ₁) = exp(−C·(log(2N/τ₁))^12)`.
`FirstMoment247` would need `τ₁·L(τ₁)/2 ≥ 2t0`, i.e.
`L(τ₁) ≥ 4t0/τ₁` — at density-floor scale `log(2N/τ₁) ≤ Λ₁ =
B + C·B^12 + 2` (Sub237 `log_two_div_le237`, §5 below) so the KM factor
available is only `exp(−C·Λ₁^12)`, short of the target by
`exp(−C·Λ₁^12 + C·B^12)`; see the two formal barriers after this theorem. -/
theorem sum_Tfin_ge_km484 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {K : ℝ} :
    (Sub57FinalAssembly.tau1Canon S
        * Real.exp (-(C * (Real.log (2 * (N : ℝ)
            / Sub57FinalAssembly.tau1Canon S)) ^ 12)) / 2)
      * (((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S)).card : ℝ)
    ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
        ((Tfin225 S p.1 p.2).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set Lτ : ℝ := Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) with hLdef
  set A : Finset (ZMod N) := S.filter
    (fun t => τ₁ ≤ ((extSet38 S 1 (fun _ => t)).card : ℝ)) with hAdef
  have hgood1 : goodPrefixes S (tau44 τ₁ K) 1
      = A.image (fun t => (fun _ : Fin 1 => t)) := by
    have h := good1_eq_image237 S τ₁ K
    rwa [Sub44Propagation.tau44_one] at h
  have hsumgood : (∑ y ∈ goodPrefixes S (tau44 τ₁ K) 1,
        ((extSet38 S 1 y).card : ℝ))
      = ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [hgood1, Finset.sum_image]
    intro x _ y _ hxy
    have h0 := congrFun hxy (0 : Fin 1)
    simpa using h0
  have hEg' : (((pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)) / 2
      ≤ ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
    have h1 := sum_good1_E_ge237 hNodd hSpos (K := K)
    rwa [hsumgood] at h1
  have hpair_good : (((pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ))
      = (((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S)).card : ℝ) := by
    rw [card_good_spec484]
    have h := Sub255FibreUniform.pairSet_ext S (0 : Fin 0 → ZMod N)
    rw [extSet38_zero] at h
    exact h.symm
  have hterm : ∀ t ∈ A, τ₁ * Lτ * ((extSet38 S 1 (fun _ => t)).card : ℝ)
      ≤ pairSet241c S (extSet38 S 1 (fun _ => t)) := by
    intro t ht
    have htA : τ₁ ≤ ((extSet38 S 1 (fun _ => t)).card : ℝ) :=
      (Finset.mem_filter.mp ht).2
    have hEposR : (0 : ℝ) < ((extSet38 S 1 (fun _ => t)).card : ℝ) :=
      lt_of_lt_of_le hτpos htA
    have hEposN : 0 < (extSet38 S 1 (fun _ => t)).card := by exact_mod_cast hEposR
    have hEleN : ((extSet38 S 1 (fun _ => t)).card : ℝ) ≤ (N : ℝ) := by
      have h1 : ((extSet38 S 1 (fun _ => t)).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (extSet38_subset S 1 _)
      have h2 : (S.card : ℝ) ≤ (N : ℝ) := by
        have h := Finset.card_le_univ S
        rw [ZMod.card N] at h
        exact_mod_cast h
      linarith [h1, h2]
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)
        / ((extSet38 S 1 (fun _ => t)).card : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hEposR]
      linarith [hEleN, hNposR]
    have hlogle : Real.log (2 * (N : ℝ)
          / ((extSet38 S 1 (fun _ => t)).card : ℝ))
        ≤ Real.log (2 * (N : ℝ) / τ₁) :=
      Real.log_le_log (div_pos (by linarith [hNposR]) hEposR)
        (div_le_div_of_nonneg_left (by linarith [hNposR]) hτpos htA)
    have hexp : Lτ
        ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ)
            / ((extSet38 S 1 (fun _ => t)).card : ℝ))) ^ 12)) := by
      rw [hLdef]
      apply Real.exp_le_exp.mpr
      have hpowle := pow_le_pow_left₀ hlognn hlogle 12
      have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
      linarith [hmul]
    have hkm := km_pairSet_subset476 hKM hNodd (extSet38_subset S 1 _) hEposN
    have hLnn : (0 : ℝ) ≤ Lτ := by rw [hLdef]; exact (Real.exp_pos _).le
    calc τ₁ * Lτ * ((extSet38 S 1 (fun _ => t)).card : ℝ)
        = (τ₁ * ((extSet38 S 1 (fun _ => t)).card : ℝ)) * Lτ := by ring
      _ ≤ (((extSet38 S 1 (fun _ => t)).card : ℝ)
            * ((extSet38 S 1 (fun _ => t)).card : ℝ)) * Lτ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htA hEposR.le) hLnn
      _ = ((extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2 * Lτ := by ring
      _ ≤ ((extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / ((extSet38 S 1 (fun _ => t)).card : ℝ))) ^ 12)) :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ ≤ pairSet241c S (extSet38 S 1 (fun _ => t)) := hkm
  have hsumA : (∑ t ∈ A, τ₁ * Lτ * ((extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ ∑ t ∈ A, pairSet241c S (extSet38 S 1 (fun _ => t)) :=
    Finset.sum_le_sum hterm
  have hfactor : (∑ t ∈ A, τ₁ * Lτ * ((extSet38 S 1 (fun _ => t)).card : ℝ))
      = (τ₁ * Lτ) * ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [Finset.mul_sum]
  have hsub : (∑ t ∈ A, pairSet241c S (extSet38 S 1 (fun _ => t)))
      ≤ ∑ x ∈ S, pairSet241c S (extSet38 S 1 (fun _ => x)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => Sub250GapFibre.pairSet241c_nonneg250 S _)
  have hnn : (0 : ℝ) ≤ τ₁ * Lτ :=
    mul_nonneg hτpos.le (by rw [hLdef]; exact (Real.exp_pos _).le)
  have hEg2 : (τ₁ * Lτ) * ((((pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)) / 2)
      ≤ (τ₁ * Lτ) * ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) :=
    mul_le_mul_of_nonneg_left hEg' hnn
  have hgoal_eq : (τ₁ * Lτ / 2)
        * (((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S)).card : ℝ)
      = (τ₁ * Lτ) * ((((pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)) / 2) := by
    rw [← hpair_good]
    ring
  rw [hgoal_eq]
  refine le_trans hEg2 ?_
  rw [← hfactor]
  exact le_trans hsumA (le_trans hsub (le_of_eq (sum_Tfin_card_eq484 S).symm))

/-- **KM level-0 gives `MainTerm250` only with `lam1 = α/L_B`**
(`L_B = exp(−C·(B237 kf)^12)`, `ℓ_S ≤ B237 kf` at the density floor):
`α·|S|² ≤ (α/L_B)·pairSet(S)`. Overshoot vs the `Dd^{O(1)}` form needed
in §4 is the factor `(α/L_B)/(Dd kf)^{O(1)}`. -/
theorem mainTerm_of_km484 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ)) :
    MainTerm250 (alpha250 S / Real.exp (-(C * (B237 kf) ^ 12))) S := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hℓB : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ B237 kf := hℓle
  have hexp : Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have hpowle := pow_le_pow_left₀ hℓnn hℓB 12
    have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
    linarith [hmul]
  have hpair : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ pairSet241c S S :=
    le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
      (hp1_shape484 hKM hNodd S hSpos)
  have hLpos : (0 : ℝ) < Real.exp (-(C * (B237 kf) ^ 12)) := Real.exp_pos _
  have hαnn : (0 : ℝ) ≤ alpha250 S := by
    unfold alpha250
    exact div_nonneg (Nat.cast_nonneg _) hNposR.le
  show alpha250 S * (S.card : ℝ) ^ 2
    ≤ (alpha250 S / Real.exp (-(C * (B237 kf) ^ 12))) * pairSet241c S S
  have heq : alpha250 S * (S.card : ℝ) ^ 2
      = (alpha250 S / Real.exp (-(C * (B237 kf) ^ 12)))
        * ((S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))) := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left hpair (div_nonneg hαnn hLpos.le)

/-- **`α ≤ lam2` is necessary for `FibrePair250 lam2 S`** (when
`pairSet(S) > 0`): some `E_x` is nonempty; the left disjunct gives
`lam2/α ≥ |E_x| ≥ 1`, the right gives `α·|E|² ≤ lam2·pairSet(E) ≤
lam2·|E|²`. -/
theorem alpha_le_lam2_of_fibrePair484 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) (hpairpos : 0 < pairSet241c S S)
    {lam2 : ℝ} (hF : FibrePair250 lam2 S) :
    alpha250 S ≤ lam2 := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : (0 : ℝ) < alpha250 S := by
    unfold alpha250
    exact div_pos hsposR hNposR
  have hαnn : (0 : ℝ) ≤ alpha250 S := hαpos.le
  have hSeq : (∑ x ∈ S, ((extSet38 S 1 (fun _ => x)).card : ℝ))
      = pairSet241c S S := by
    calc (∑ x ∈ S, ((extSet38 S 1 (fun _ => x)).card : ℝ))
        = ∑ x ∈ S, (((S ∩ extSet38 S 1 (fun _ => x)).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.inter_eq_right.mpr (extSet38_subset S 1 _)]
      _ = pairSet241c S S :=
          sum_inter_Ecard_eq_pairSet241c (Finset.Subset.refl S)
  obtain ⟨x, hxS, hxpos⟩ : ∃ x ∈ S,
      (0 : ℝ) < ((extSet38 S 1 (fun _ => x)).card : ℝ) := by
    by_contra hc
    push_neg at hc
    have hzero : (∑ x ∈ S, ((extSet38 S 1 (fun _ => x)).card : ℝ)) = 0 :=
      Finset.sum_eq_zero (fun x hx =>
        le_antisymm (hc x hx) (Nat.cast_nonneg _))
    rw [hSeq] at hzero
    linarith [hpairpos]
  set E : Finset (ZMod N) := extSet38 S 1 (fun _ => x) with hEdef
  have hEposN : 0 < E.card := by exact_mod_cast hxpos
  rcases hF x hxS with hleft | hright
  · have h1 : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hEposN
    have h2 : (1 : ℝ) ≤ lam2 / alpha250 S := le_trans h1 hleft
    exact (one_le_div hαpos).mp h2
  · have hpsle : pairSet241c S E ≤ (E.card : ℝ) ^ 2 := by
      unfold pairSet241c
      have h := Finset.card_le_card (Finset.filter_subset
        (fun q => q.1 + q.2 ∈ twoS38 S) (E ×ˢ E))
      rw [Finset.card_product] at h
      have hc : ((((E ×ˢ E).filter
            (fun q => q.1 + q.2 ∈ twoS38 S)).card : ℝ))
          ≤ ((E.card * E.card : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hc
      rw [pow_two]
      exact hc
    have hpp : (0 : ℝ) < pairSet241c S E :=
      lt_of_lt_of_le hxpos (card_le_pairSet241c (extSet38_subset S 1 _))
    have hlam2nn : (0 : ℝ) ≤ lam2 := by
      by_contra hc
      push_neg at hc
      have hnn : (0 : ℝ) ≤ lam2 * pairSet241c S E :=
        le_trans (mul_nonneg hαnn (sq_nonneg _)) hright
      have hneg := mul_neg_of_neg_of_pos hc hpp
      linarith [hnn, hneg]
    have h2 : alpha250 S * (E.card : ℝ) ^ 2 ≤ lam2 * (E.card : ℝ) ^ 2 :=
      le_trans hright (mul_le_mul_of_nonneg_left hpsle hlam2nn)
    exact le_of_mul_le_mul_right h2 (pow_pos hxpos 2)

/-- **Barrier 1 (KM `B^12` form): Sub250 budget `hbud1` is false at the
KM `MainTerm250` loss `lam1 = α/L_B` whenever `α ≤ lam2`** (which
`FibrePair250` forces, previous theorem). The budget would read
`4α·lam2 ≤ α²`, overshoot factor `4·lam2/α ≥ 4`. I.e. the
`(Dd)^{O(1)}` absorption in §4 is at `lam1 = (Dd)^{O(1)}`, not at the
KM `lam1 = α·exp(C·B^12)`. -/
theorem km_budget1_false484 {α lam2 C B : ℝ} (hαpos : 0 < α) (hαlam : α ≤ lam2) :
    ¬ (4 * (α / Real.exp (-(C * B ^ 12))) * lam2
        * Real.exp (-(C * B ^ 12)) ≤ α ^ 2) := by
  intro h
  have hLpos : (0 : ℝ) < Real.exp (-(C * B ^ 12)) := Real.exp_pos _
  have heq : 4 * (α / Real.exp (-(C * B ^ 12))) * lam2
        * Real.exp (-(C * B ^ 12)) = 4 * α * lam2 := by
    field_simp
  rw [heq, pow_two] at h
  have hmul : (4 * α) * α ≤ (4 * α) * lam2 :=
    mul_le_mul_of_nonneg_left hαlam (by linarith [hαpos])
  have hpos : (0 : ℝ) < α * α := mul_pos hαpos hαpos
  nlinarith [h, hmul, hpos]

/-- **Barrier 2 (`363kf` `hp1` form): budget `hbud1` at
`lam1 = 8α·exp(363kf)` (Sub250 `MainTerm250_of_hp1`) is incompatible
with the `hkfBig` budget `C·Λ₁^12 ≤ kf`** (`Λ₁ = B + C·B^12 + 2`,
`B ≥ 0`): `hbud1` forces `32·exp(363kf)·exp(−C·B^12) ≤ 1`, i.e.
`363kf < C·B^12 ≤ C·Λ₁^12 ≤ kf < 363kf` (for `kf > 0`), shortfall
factor `exp(363kf − C·B^12) ≥ exp(362·kf)`. Hence `hp1` in either shape
cannot feed Sub250's `FirstMoment247_of_equid250` at produced scale;
`MainTerm250` with `lam1 = (Dd kf)^{O(1)}` is genuinely needed. -/
theorem hp1_363_budget_incompatible484 {C α lam2 B kfr : ℝ}
    (hCnn : 0 ≤ C) (hαpos : 0 < α) (hαlam : α ≤ lam2) (hBnn : 0 ≤ B)
    (hkfpos : 0 < kfr)
    (hkfBig : C * (B + C * B ^ 12 + 2) ^ 12 ≤ kfr)
    (hbud1 : 4 * (8 * α * Real.exp (363 * kfr)) * lam2
        * Real.exp (-(C * B ^ 12)) ≤ α ^ 2) : False := by
  have hlam2pos : (0 : ℝ) < lam2 := lt_of_lt_of_le hαpos hαlam
  have hstep1 : 32 * lam2 * Real.exp (363 * kfr)
        * Real.exp (-(C * B ^ 12)) ≤ α := by
    have heq : 4 * (8 * α * Real.exp (363 * kfr)) * lam2
          * Real.exp (-(C * B ^ 12))
        = α * (32 * lam2 * Real.exp (363 * kfr) * Real.exp (-(C * B ^ 12))) := by ring
    rw [heq, pow_two] at hbud1
    exact le_of_mul_le_mul_left hbud1 hαpos
  have hstep2 : 32 * Real.exp (363 * kfr) * Real.exp (-(C * B ^ 12)) ≤ 1 := by
    have h1 : lam2 * (32 * Real.exp (363 * kfr) * Real.exp (-(C * B ^ 12)))
        ≤ lam2 * 1 := by
      have e1 : lam2 * (32 * Real.exp (363 * kfr) * Real.exp (-(C * B ^ 12)))
          = 32 * lam2 * Real.exp (363 * kfr) * Real.exp (-(C * B ^ 12)) := by ring
      rw [e1, mul_one]
      exact le_trans hstep1 hαlam
    have h := le_of_mul_le_mul_left h1 hlam2pos
    linarith [h]
  have hexp1 : Real.exp (363 * kfr - C * B ^ 12) ≤ 1 / 32 := by
    have heq2 : Real.exp (363 * kfr) * Real.exp (-(C * B ^ 12))
        = Real.exp (363 * kfr - C * B ^ 12) := by
      rw [← Real.exp_add]
      congr 1
    rw [le_div_iff₀ (show (0 : ℝ) < 32 by norm_num)]
    have h2 : Real.exp (363 * kfr - C * B ^ 12) * 32
        = 32 * Real.exp (363 * kfr) * Real.exp (-(C * B ^ 12)) := by
      rw [← heq2]
      ring
    rw [h2]
    linarith [hstep2]
  have hlt0 : 363 * kfr - C * B ^ 12 < 0 := by
    by_contra hc
    push_neg at hc
    have hge : Real.exp 0 ≤ Real.exp (363 * kfr - C * B ^ 12) :=
      Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at hge
    linarith [hexp1, hge]
  have hCBnn : (0 : ℝ) ≤ C * B ^ 12 := mul_nonneg hCnn (pow_nonneg hBnn 12)
  have hCB : C * B ^ 12 ≤ kfr := by
    calc C * B ^ 12 ≤ C * (B + C * B ^ 12 + 2) ^ 12 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hBnn (by linarith [hCBnn] : B ≤ B + C * B ^ 12 + 2) 12)
            hCnn
      _ ≤ kfr := hkfBig
  linarith [hlt0, hCB, hkfpos]

/-! ## §4. `FirstMoment247` at produced tuples modulo `UniformInt252` -/

/-- **`FirstMoment247` at produced tuples modulo `UniformInt252
((Dd kf)^C0)`** (`C0 ≤ 200`, `1 ≤ C`): Sub252
`MainTerm250_of_uniform252` + `FibrePair250_of_uniform252` (from the
Freiman transfer) + Sub252 budgets `budgets_produced252`
(`(Dd kf)^{2C0}·exp(−C·B^12) ≤ α²` etc. — the `(Dd)^{O(1)}` loss is
absorbed here) into Sub250 `FirstMoment247_of_equid250`. KM (Sub412)
is not needed for this implication beyond §1's `C ≥ 1` supply; the
level-0 KM/`hp1` bound alone is insufficient by §3 barriers. -/
theorem firstMoment_produced_of_uniform484 {C : ℝ} (hC1 : 1 ≤ C)
    {C0 : ℕ} (hC0 : C0 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hU : UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ C0)) :
    FirstMoment247 (C := C) (kf := kf) (X''.image f) := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hk1 : 1 ≤ kf := by
    have hk2 : 2 ≤ kf :=
      (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
    omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hk1)
  have hlampos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ C0 := pow_pos hDdpos C0
  have hX''pos : 0 < X''.card := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSpos : 0 < (X''.image f).card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp hX''pos) f)
  obtain ⟨_hbud0, hbud1, hbud2⟩ := budgets_produced252 hC1 hC0 hprod0
  exact FirstMoment247_of_equid250 hSpos hlampos hlampos
    (MainTerm250_of_uniform252 hf hU) (FibrePair250_of_uniform252 hf hU)
    hbud1 hbud2

/-- **Eventual-free form with unconditional KM**: there is `C ≥ 1` with
`KMInput230le265 C` (Sub412) such that at every produced tuple,
`UniformInt252 X'' ((Dd kf)^200)` implies `FirstMoment247 (C:=C)`. -/
theorem exists_C_firstMoment484_of_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ KMInput230le265 C ∧
      ∀ {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ 200) →
        FirstMoment247 (C := C) (kf := kf) (X''.image f) := by
  obtain ⟨C, hC1, hKM⟩ := exists_C_ge_one_KM484
  refine ⟨C, hC1, hKM, fun hprod hU => ?_⟩
  exact firstMoment_produced_of_uniform484 hC1 (le_refl 200) hprod hU

/-! ## §5. Level-1 hybrid ported to `KMInput230le265` (disposes `HNum1_483`) -/

/-- **Per-fibre bound on `good_1`, `le265` port** of Sub237
`pair_div_ge237` (KM at `E_t` via Sub479 `km_pairSet_subset476` +
`pairSet_ext`): `|E_t|·exp(−C(log(2N/τ₁))^12) ≤ pair(E_t)/|E_t|`. -/
theorem pair_div_ge484 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)} {t : ZMod N} {τ₁ : ℝ}
    (hτpos : 0 < τ₁)
    (ht : τ₁ ≤ ((extSet38 S 1 (fun _ => t)).card : ℝ)) :
    ((extSet38 S 1 (fun _ => t)).card : ℝ)
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
      ≤ ((pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
        / ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
  classical
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hEposR : (0 : ℝ) < ((extSet38 S 1 (fun _ => t)).card : ℝ) :=
    lt_of_lt_of_le hτpos ht
  have hEposN : 0 < (extSet38 S 1 (fun _ => t)).card := by exact_mod_cast hEposR
  have hEleN : ((extSet38 S 1 (fun _ => t)).card : ℝ) ≤ (N : ℝ) := by
    have h1 : ((extSet38 S 1 (fun _ => t)).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (extSet38_subset S 1 _)
    have h2 : (S.card : ℝ) ≤ (N : ℝ) := by
      have h := Finset.card_le_univ S
      rw [ZMod.card N] at h
      exact_mod_cast h
    linarith [h1, h2]
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)
      / ((extSet38 S 1 (fun _ => t)).card : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hEposR]
    linarith [hEleN, hNposR]
  have hlogle : Real.log (2 * (N : ℝ)
        / ((extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ Real.log (2 * (N : ℝ) / τ₁) :=
    Real.log_le_log (div_pos (by linarith [hNposR]) hEposR)
      (div_le_div_of_nonneg_left (by linarith [hNposR]) hτpos ht)
  have hexp : Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((extSet38 S 1 (fun _ => t)).card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have hpowle := pow_le_pow_left₀ hlognn hlogle 12
    have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
    linarith [hmul]
  have hpairge : ((extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
      ≤ ((pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
    rw [← Sub255FibreUniform.pairSet_ext]
    exact le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
      (km_pairSet_subset476 hKM hNodd (extSet38_subset S 1 _) hEposN)
  rw [le_div_iff₀ hEposR]
  have heq : ((extSet38 S 1 (fun _ => t)).card : ℝ)
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
        * ((extSet38 S 1 (fun _ => t)).card : ℝ)
      = ((extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) := by ring
  rwa [heq]

/-- **Level-1 AvgPairWeak (hybrid), `le265` port** of Sub237
`avgPairWeak_level1_hybrid237` (its `KMInput230 C` hypothesis is false
for every `C`, Sub490 §0; the two KM uses are `tau1Canon_ge484` (§2) and
`pair_div_ge484` above). Budget `C·Λ₁^12 ≤ log(K/2)`,
`Λ₁ = B237 kf + C·(B237 kf)^12 + 2`. -/
theorem hybrid484 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    {K : ℝ} (hKpos : 0 < K)
    (hBud : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ Real.log (K / 2)) :
    (2 * tau44 (Sub57FinalAssembly.tau1Canon S) K (1 + 1))
        * ((goodPrefixes S
            (tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((extSet38 S 1 y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set pairS : ℝ := ((pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
    with hpairdef
  have hpairpos : 0 < pairS := by
    rw [hpairdef, pair_eq_midRep237 hNodd S]
    have hmid := midRep_eq223 hNodd hSpos
    rw [hmid]
    exact mul_pos (mul_pos (by norm_num) hsposR) hτpos
  have hτge : (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 ≤ τ₁ :=
    tau1Canon_ge484 hCnn hKM hkf2 hSpos hdens
  have hΛnn : (0 : ℝ) ≤ B237 kf + C * (B237 kf) ^ 12 + 2 := by
    have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
    have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hCnn (pow_nonneg hBnn 12)
    linarith [hBnn, hnn]
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / τ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hτpos]
    have hτleN : τ₁ ≤ (N : ℝ) := by
      have h1 : τ₁ ≤ (S.card : ℝ) := Sub57FinalAssembly.tau1Canon_le_card
      have h2 : (S.card : ℝ) ≤ (N : ℝ) := by
        have h := Finset.card_le_univ S
        rw [ZMod.card N] at h
        exact_mod_cast h
      linarith [h1, h2]
    linarith [hτleN, hNposR]
  have hlogle : Real.log (2 * (N : ℝ) / τ₁) ≤ B237 kf + C * (B237 kf) ^ 12 + 2 :=
    log_two_div_le237 hCnn hkf2 hSpos hdens hτpos hτge
  have hLge : 2 / K ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) := by
    have hexp : Real.exp (-(C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
        ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) := by
      apply Real.exp_le_exp.mpr
      have hpowle := pow_le_pow_left₀ hlognn hlogle 12
      have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
      linarith [hmul]
    have heq : Real.exp (-Real.log (K / 2)) = 2 / K := by
      rw [Real.exp_neg, Real.exp_log (div_pos hKpos (by norm_num)), inv_div]
    have hle : Real.exp (-Real.log (K / 2))
        ≤ Real.exp (-(C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12)) :=
      Real.exp_le_exp.mpr (by linarith [hBud])
    linarith [hexp, hle, heq.le]
  set A : Finset (ZMod N) := S.filter
    (fun t => τ₁ ≤ ((extSet38 S 1 (fun _ => t)).card : ℝ)) with hAdef
  have hgood1 : goodPrefixes S (tau44 τ₁ K) 1
      = A.image (fun t => (fun _ : Fin 1 => t)) := by
    have h := good1_eq_image237 S τ₁ K
    rwa [Sub44Propagation.tau44_one] at h
  have hsumgood : (∑ y ∈ goodPrefixes S (tau44 τ₁ K) 1,
        ((extSet38 S 1 y).card : ℝ))
      = ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [hgood1, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  have hsumdiv : (∑ y ∈ goodPrefixes S (tau44 τ₁ K) 1,
        ((pairEnergy38 S 1 y : ℕ) : ℝ)
          / ((extSet38 S 1 y).card : ℝ))
      = ∑ t ∈ A, ((pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
          / ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [hgood1, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  have hmain : pairS / K
      ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ K) 1,
          ((pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((extSet38 S 1 y).card : ℝ) := by
    have hterm : ∀ t ∈ A,
        ((extSet38 S 1 (fun _ => t)).card : ℝ)
            * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
          ≤ ((pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
            / ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
      intro t ht
      exact pair_div_ge484 hCnn hKM hNodd hτpos (Finset.mem_filter.mp ht).2
    have hsumge := Finset.sum_le_sum hterm
    have hfactor : (∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ)
          * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)))
        = Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
          * ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    have hEg := sum_good1_E_ge237 hNodd hSpos (K := K)
    have hEg' : pairS / 2
        ≤ ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) := by
      have h1 : pairS / 2
          ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ K) 1,
              ((extSet38 S 1 y).card : ℝ) := hEg
      rwa [hsumgood] at h1
    have hLnn : (0 : ℝ) ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) :=
      (Real.exp_pos _).le
    have hge : (2 / K) * (pairS / 2)
        ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
          * ∑ t ∈ A, ((extSet38 S 1 (fun _ => t)).card : ℝ) :=
      mul_le_mul hLge hEg' (by linarith [hpairpos]) (by linarith [hLge, hKpos])
    have heq2 : (2 / K) * (pairS / 2) = pairS / K := by field_simp
    rw [hsumdiv]
    linarith [hsumge, hfactor, hge, heq2.le]
  have htarget : (2 * tau44 τ₁ K (1 + 1))
        * ((goodPrefixes S (tau44 τ₁ K) 1).card : ℝ)
      ≤ pairS / K := by
    have hτ2 : tau44 τ₁ K (1 + 1) = τ₁ / (2 * K) := by
      simp [tau44]
    have hcard := card_good1_le237 hNodd hSpos (K := K)
    have hmul : ((goodPrefixes S (tau44 τ₁ K) 1).card : ℝ) * τ₁
        ≤ pairS := by
      have h := (le_div_iff₀ hτpos).mp hcard
      have hpairS : pairS = ((pairEnergy38 S 0
          (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := rfl
      rw [← hpairS] at h
      exact h
    have heq : (2 * tau44 τ₁ K (1 + 1))
          * ((goodPrefixes S (tau44 τ₁ K) 1).card : ℝ)
        = (((goodPrefixes S (tau44 τ₁ K) 1).card : ℝ) * τ₁) / K := by
      rw [hτ2]
      field_simp
    rw [heq]
    exact (div_le_div_iff_of_pos_right hKpos).mpr hmul
  exact le_trans htarget hmain

/-- **Produced level-1 hybrid, `le265` port** of Sub237
`avgPairWeak_level1_produced237`: `KMInput230le265 C` + budget
`C·Λ₁^12 ≤ kf` at produced tuples imply the level-1 AvgPairWeak bound.
This is the `r=1` case of §6, replacing `HNum1_483`. -/
theorem avgPairWeak_level1_produced484 {C : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (2 * tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) (1 + 1))
        * ((goodPrefixes (X''.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1,
          ((pairEnergy38 (X''.image f) 1 y : ℕ) : ℝ)
            / ((extSet38 (X''.image f) 1 y).card : ℝ) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  obtain ⟨_, hk2⟩ := (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata)
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hkpos : 0 < kf := by omega
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ)
        < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens34]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hlogK2 : Real.log ((8 * Real.exp (363 * (kf : ℝ))) / 2)
      = 363 * (kf : ℝ) + Real.log 4 := by
    have heq : (8 * Real.exp (363 * (kf : ℝ))) / 2 = 4 * Real.exp (363 * (kf : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hBud : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12
      ≤ Real.log ((8 * Real.exp (363 * (kf : ℝ))) / 2) := by
    rw [hlogK2]
    have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hkfR : (0 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkpos.le
    linarith [hkfBig, hlog4nn, hkfR]
  exact hybrid484 hC.le hKM hNodd hk2 hSpos hdens34 hKpos hBud

/-! ## §6. `AvgPairWeak`/`WeightedAt` modulo `GapFibre247` + `UniformInt252`
(`HNum1_483` deleted) -/

/-- **AvgPairWeak at produced tuples modulo `GapFibre247` +
`FirstMoment247` + KM (`le265`) + budget, with `HNum1_483` replaced by
the §5 hybrid at `r=1`** (Sub490 `avgPairWeak_produced483` with the
level-1 branch swapped to `avgPairWeak_level1_produced484`; `r ≥ 2` via
Sub490 `scale236_produced483` + Sub237 `HNum235_of_scale236`). -/
theorem avgPairWeak_produced484 {C : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hGap : GapFibre247 (kf := kf) (X''.image f))
    (hFirst : FirstMoment247 (C := C) (kf := kf) (X''.image f)) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hprod0 := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hX''pos : 0 < X''.card := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSpos : 0 < (X''.image f).card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp hX''pos) f)
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hF : Erdos787Analytic.Sub235CliqueKM.HF235 (kf := kf) (X''.image f) :=
    Sub247Pairstep.HF235_produced_of_gap247 hprod0 hGap
  have hScale : Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C :=
    Sub490Weighted.scale236_produced483 hC hkfBig hprod0 hKM hFirst
  intro r hr1 hrkf
  by_cases hr1eq : r = 1
  · subst hr1eq
    exact avgPairWeak_level1_produced484 hC hKM hkfBig hprod0
  · have hr2 : 2 ≤ r := by omega
    exact Sub490Weighted.avgPairWeak_level_of_HF_HNum483 hKM hSpos hτpos hKpos r hr1
      (hF r hr1 hrkf)
      (HNum235_of_scale236 hC.le hSpos hScale r hr2 hrkf)

/-- **`WeightedAt kf` modulo `GapFibre247` + `UniformInt252` at produced
tuples** (and KM `le265` + the eventual budget): the reduced Sub490
package — `FirstMoment247` comes from §4, level `r=1` from the §5
hybrid, `HNum1_483` is not assumed. -/
theorem weightedAt484_of_gap_uniform {C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C)
    (hKM : KMInput230le265 C) {C0 : ℕ} (hC0 : C0 ≤ 200) {kf : ℕ}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hPack : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      GapFibre247 (kf := kf) (X''.image f)
        ∧ UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ C0)) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  refine Erdos787Analytic.Sub416WeightedCheck.weightedAt_iff_avgPairWeak416.mpr ?_
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨hGap, hU⟩ := hPack hprod
  have hFirst := firstMoment_produced_of_uniform484 hC1 hC0 hprod hU
  exact avgPairWeak_produced484 hC hKM hkfBig hprod hGap hFirst

/-- **Eventual form, unconditional KM**: there exist `C ≥ 1` with
`KMInput230le265 C` (Sub412) and `kf0` (Sub237 `exists_kf0_scale237`
budget) such that for every `kf ≥ kf0`, `GapFibre247` +
`UniformInt252 ((Dd kf)^200)` at produced tuples imply `WeightedAt kf`.
This is Sub490 `exists_C_kf0_weightedAt483` with `HNum1_483` disposed
(§5 hybrid) and `FirstMoment247` discharged modulo `UniformInt252` (§4);
`GapFibre247` remains the sole other named input. -/
theorem exists_C_kf0_weightedAt484 :
    ∃ C : ℝ, ∃ kf0 : ℕ, 0 < C ∧ 1 ≤ C ∧ KMInput230le265 C ∧
      ∀ kf : ℕ, kf0 ≤ kf →
        (∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
          Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
          GapFibre247 (kf := kf) (X''.image f)
            ∧ UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ 200)) →
        Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨C, hC1, hKM⟩ := exists_C_ge_one_KM484
  have hC : 0 < C := by linarith [hC1]
  obtain ⟨kf0, hk0⟩ := Sub237HFNum.exists_kf0_scale237 hC
  refine ⟨C, kf0, hC, hC1, hKM, fun kf hkf hPack => ?_⟩
  exact weightedAt484_of_gap_uniform hC hC1 hKM (le_refl 200) (hk0 kf hkf).1 hPack

end Erdos787Analytic.Sub493First

#print axioms Erdos787Analytic.Sub493First.t0_le_tau44_zero484
#print axioms Erdos787Analytic.Sub493First.sum_Tfin_ge_km484
#print axioms Erdos787Analytic.Sub493First.mainTerm_of_km484
#print axioms Erdos787Analytic.Sub493First.km_budget1_false484
#print axioms Erdos787Analytic.Sub493First.hp1_363_budget_incompatible484
#print axioms Erdos787Analytic.Sub493First.firstMoment_produced_of_uniform484
#print axioms Erdos787Analytic.Sub493First.exists_C_firstMoment484_of_uniform
#print axioms Erdos787Analytic.Sub493First.hybrid484
#print axioms Erdos787Analytic.Sub493First.avgPairWeak_produced484
#print axioms Erdos787Analytic.Sub493First.weightedAt484_of_gap_uniform
#print axioms Erdos787Analytic.Sub493First.exists_C_kf0_weightedAt484
