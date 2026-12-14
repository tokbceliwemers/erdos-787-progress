import Erdos787Analytic.Sub247Pairstep
import Erdos787Analytic.Sub233Assembly
import Erdos787Analytic.Sub244KMAudit

/-!
# Sub250: FirstMoment247 from hp1 modulo named main-term/fibre equidistribution,
and GapFibre247 (D2) with explicit loss lam^{r-1} from produced structure,
composed to WeightedFibreBound233 modulo TraceAlt242/KMInput230 + named inputs.

Scratch only: `C:\Temp\opencode\sub250_gapfibre.lean` (+ `sub250_numeric.py`).
No edits to `proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub250_gapfibre.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Task A verdict (FirstMoment247 from hp1): exact algebra + exact shortfall

Definitions (verbatim, Sub247): `FirstMoment247` is
`2·t0·#good ≤ Σ_{p good}|T_p|`, `t0=|S|·exp(−C·(B237 kf)^12)/2`,
`#good = pairSet241c S S` (proved `card_good_eq_pairSet250`: `#good` in
`FirstMoment247`/`hBig237` is exactly the unfiltered `(S×ˢS).filter(a+b∈2S)`
count, no `a≤b`/GT restriction; `Tfin225 S a b = E_a∩E_b`, level-1 fibres
`E_a = extSet38 S 1 (const a) = {s∈S : a+s∈2S}`).

Identity (§1, proved): `Σ_{p good}|T_p| = Σ_{x∈S} pairSet(E_x)`
(triple count `(a,b,x)` with `a+b, a+x, b+x ∈ 2S`; symmetry
`x∈E_a ↔ a∈E_x` via `mem_Efib223`/`mem_Tfin225`).

With `α=|S|/N`, `θ=pairSet(S)/|S|²`, equidistribution at ambient density
`pairSet(E_x) ≥ min(|E_x|, α|E_x|²/lam2)` (diag bound for small fibres;
named input `FibrePair250 lam2` for large fibres) and main-term input
`MainTerm250 lam1` (`α|S|² ≤ lam1·pairSet(S)`, i.e. `θ ≥ α/lam1`), CS split at
`|E_x|=lam2/α` gives (§3, proved `FirstMoment247_of_equid250`)
`Σ|T_p| ≥ α·#good²/(4lam2|S|)`, hence `FirstMoment247` under the explicit
budgets `4lam1lam2·exp(−C·B237^12) ≤ α²` and `2lam1lam2 ≤ α²|S|`.
`hp1` (`|S|²/(8e^{363kf}) ≤ midRep(S)`, via `midRep ≤ pairSet` odd `N`)
gives `MainTerm250` only with `lam1,hp = 8α·e^{363kf}` (§3,
`MainTerm250_of_hp1`, and at produced tuples `MainTerm250_of_TraceAlt250`
via Sub244 `hp1_prod209_of_TraceAlt244` modulo `TraceAlt242`).
Budget `4lam1,hplam2L_C ≤ α²` is then `32lam2e^{363kf}L_C ≤ α`, i.e.
`C·B237^12 ≥ 363kf + log(32lam2/α)`: **incompatible** with the
`hkfBig` budget `C·Λ₁^12 ≤ kf` that `hBig237`/`Scale236` use
(`exists_kf0_scale237`). Quantified shortfall: `exp(363kf − C·B237^12)`
(up to `lam2/α` factors). So `FirstMoment247` (t0 in `C`-form) does **not**
follow from `hp1` + fibre equidistribution; it needs `MainTerm250` with
`lam1 = Dd^{O(1)}` (main-term precision `θ ≥ α/Dd^{O(1)}`, strictly stronger
than `hp1` `θ ≥ e^{−363kf}/8` and than KM `θ ≥ e^{−C·B^12}`), under which
budget `C·B237^12 ≥ 2·log(1/α) + log(4lam1lam2)` holds for `kf ≥ kf0(C)`
(`log(1/α) ≤ B237` by density floor Sub230; `lam1lam2=Dd^{O(1)}`).

`hBig237` (§4, proved `hBig250_of_firstMoment_main250`): Sub247's Engel
chain (`sum_Tfin_sq_ge247`) with `#good ≥ |S|²L_C` now from `MainTerm250`
(`lam1L_C ≤ α`) instead of KM. `Scale236_produced_of_250inputs` follows via
Sub237 `Scale236_produced_of_big237` (KM-free given `hBig`).

## Task B verdict (GapFibre247/D2 from produced structure)

`GapFibre247` exact (`lam=1`) is `D2`; it is false random-like (Sub247) and
the covering/Jensen routes lose `α^{O(k)}` per level (prompt analysis,
confirmed by `sub250_numeric.py`: `lam_k^{needed}=1/D2_k` grows on
GAP-density-α models, `≈1` only on interval/subgroup/Bohr).
Proved here (§5–§6): the loss form `GapFibre250loss lam`
(`midRep·F_k ≤ lam|S|·Σ_{GT}pairSet(E_y∩T_p)` on gap pairs only;
non-gap pairs by Sub241b monotonicity) telescopes to
`HF235`-loss `ΣmidRep^r ≤ (lam|S|)^{r-1}ΣF_r` (`PairCumLoss250`).
Loss absorption: `Scale236` numeric domination (Sub237 proof) has margin
`(r−1)·log(2K) − (r+2)CΛ₁^12 − (2r+2)CB^12 − (2r+1)log2 ≥ kf·(360r−367)`
(`log(2K)=363kf+log16`, budgets `CΛ₁^12,CB^12 ≤ kf`): the strengthened
hprod `2^{2r+1}lam^{r-1} ≤ e^{−(r+2)CΛ₁^12}L^{2r+2}(2K)^{r-1}` holds under the
explicit log-budget hypothesis `hlogJ` of `ScaleMargin250`
(`(r−1)loglam ≤ kf(360r−367) − O(r)`: true for `lam=Dd^{C₀}`, `kf≥kf0(C,C₀)`,
since `loglam=O(log kf)` and `360r−367 ≥ 353` for `r≥2`; also `log|S|≥kf^13/2048`
Sub227 gives far more slack if needed). Hence `HNum235`-margin
`lam^{r-1}·(τ(r)Σ|T|^r + 2τ(r+1)#good_r|S|²) ≤ ΣKM/|S|^{r-1}`
(`HNumMargin250`, adapting Sub237 `HNum235_level_of_scale236`), which
cancels the `lam^{r-1}` HF-loss exactly in Sub231 `avgPairWeak_level_of_Fmass231`
(`avgPairWeak_level250`, `r≥2`; `r=1` by Sub237 level-1 hybrid, KM modulo).
Covering equidistribution in ℤ fibres (Ruzsa covering of `X''` by
`≤Dd` translates of `X''−X''`, Plünnecke `|2•Xp−2•Xp|≤Dd⁴|Xp|` Sub233,
Sub51 transfer `pairSet_S(fA)=pairSet_{X''}(A)`) is *not* formalised here:
the remaining named inputs are exactly `GapFibre250loss lam` at produced `S`
(equivalently averaged fibre-pair equidistribution `D2` with loss `lam`),
`MainTerm250 lam1`, `FibrePair250 lam2`, `KMInput230 C` (per-fibre KM in the
Sub235 conversion `ΣKM ≤ ΣmidRep^r` and level-1 hybrid; `TraceAlt242`
replaces KM only for `hp1`/`τ₁` at `S`-level, Sub244), and budgets.

## Composition (§6)

`avgPairWeak_produced_of_250inputs`: at a produced tuple
(`ProducedTuple209`), `KMInput230 C` + `hkfBig` + `GapFibre250loss lam` +
`MainTerm250`/`FibrePair250` + budgets ⟹ `AvgPairWeak231` at
`S=X''.image f`, `τ₁=tau1Canon S`, `K=8e^{363kf}`, all `1≤r<kf`
(=`WeightedFibreBound233` conclusion at that tuple).
`WeightedFibreBound233_of_250inputs`: ∀-form modulo ∀-quantified inputs
(incl. budget `∀kf, C·Λ₁(kf)^12 ≤ kf`, true eventually by
`exists_kf0_scale237`; downstream assembly only needs large `kf`).
Exact remaining: `KMInput230` (Sub229 scope), `TraceAlt242` (only inside
`MainTerm250_of_TraceAlt250` corollary), named equidistribution inputs
above, and the ℤ covering proof of `GapFibre250loss`/`FibrePair250`/
`MainTerm250` with `lam,lam1,lam2 = Dd^{O(1)}` from produced structure.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub239CumRatio
open Erdos787Analytic.Sub238HF235
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub235CliqueKM
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub241bRatioKM
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub247Pairstep
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub250GapFibre

set_option maxRecDepth 8192

/-! ## §1. Triple-count identity: `Σ_{p good}|T_p| = Σ_x pairSet(E_x)` -/

/-- `#good` in `FirstMoment247`/`hBig237` is exactly `pairSet241c S S`
(no `a≤b`/GT restriction). -/
theorem card_good_eq_pairSet250 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (((S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      = pairSet241c S S := rfl

/-- Nonnegativity of `pairSet241c`. -/
theorem pairSet241c_nonneg250 {N : ℕ} [NeZero N] (S V : Finset (ZMod N)) :
    (0 : ℝ) ≤ pairSet241c S V := by
  unfold pairSet241c
  exact Nat.cast_nonneg _

/-- **First-moment identity**: `Σ_{p good}|T_p| = Σ_{x∈S} pairSet(E_x)`
(triple count over `(a,b,x)` with `a+b, a+x, b+x ∈ 2S`;
`x∈E_a ↔ a∈E_x` by `mem_Efib223`). -/
theorem sum_Tfin_card_eq_sum_pairSet250 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Tfin225 S p.1 p.2).card : ℝ))
      = ∑ x ∈ S, pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)) := by
  classical
  have hTsub : ∀ a b : ZMod N, Tfin225 S a b ⊆ S :=
    fun a b x hx => ((mem_Tfin225 S a b x).mp hx).1
  have hcardT : ∀ a b : ZMod N, ((Tfin225 S a b).card : ℝ)
      = ∑ x ∈ S, (if x ∈ Tfin225 S a b then (1 : ℝ) else 0) := by
    intro a b
    have hfilter : S.filter (fun x => x ∈ Tfin225 S a b) = Tfin225 S a b := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hTsub a b h, h⟩⟩
    rw [← hfilter, Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro x _
    rw [hfilter]
  have hLHS : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Tfin225 S p.1 p.2).card : ℝ))
      = ∑ q ∈ S ×ˢ S, ∑ x ∈ S,
          (if (q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S
              ∧ q.1 + x ∈ Sub38ExtensionEnergy.twoS38 S
              ∧ q.2 + x ∈ Sub38ExtensionEnergy.twoS38 S) then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hg : q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S
    · rw [if_pos hg, hcardT]
      apply Finset.sum_congr rfl
      intro x hxS
      have hmem : x ∈ Tfin225 S q.1 q.2
          ↔ (q.1 + x ∈ Sub38ExtensionEnergy.twoS38 S
            ∧ q.2 + x ∈ Sub38ExtensionEnergy.twoS38 S) :=
        ⟨fun h => ⟨((mem_Tfin225 S q.1 q.2 x).mp h).2.1,
          ((mem_Tfin225 S q.1 q.2 x).mp h).2.2⟩,
          fun h => (mem_Tfin225 S q.1 q.2 x).mpr ⟨hxS, h.1, h.2⟩⟩
      by_cases h1 : q.1 + x ∈ Sub38ExtensionEnergy.twoS38 S <;>
        by_cases h2 : q.2 + x ∈ Sub38ExtensionEnergy.twoS38 S <;>
        simp [hmem, hg, h1, h2]
    · rw [if_neg hg]
      exact (Finset.sum_eq_zero (fun x _ => if_neg (fun h => hg h.1))).symm
  have hRHS : (∑ x ∈ S, pairSet241c S
        (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)))
      = ∑ q ∈ S ×ˢ S, ∑ x ∈ S,
          (if (q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S
              ∧ q.1 + x ∈ Sub38ExtensionEnergy.twoS38 S
              ∧ q.2 + x ∈ Sub38ExtensionEnergy.twoS38 S) then (1 : ℝ) else 0) := by
    have hperx : ∀ x ∈ S, pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))
        = ∑ q ∈ S ×ˢ S,
            (if (q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S
                ∧ q.1 + x ∈ Sub38ExtensionEnergy.twoS38 S
                ∧ q.2 + x ∈ Sub38ExtensionEnergy.twoS38 S) then (1 : ℝ) else 0) := by
      intro x _
      have h1 : pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))
          = ∑ q ∈ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))
                ×ˢ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)),
              (if q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0) := by
        unfold pairSet241c
        rw [Finset.card_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h2 : (∑ q ∈ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))
              ×ˢ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)),
            (if q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0))
          = ∑ q ∈ S ×ˢ S,
              (if (q.1 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
                  ∧ q.2 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
                  ∧ q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S) then (1 : ℝ) else 0) := by
        calc (∑ q ∈ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))
              ×ˢ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)),
            (if q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0))
            = ∑ q ∈ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))
                ×ˢ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)),
              (if (q.1 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
                  ∧ q.2 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
                  ∧ q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S) then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro q hq
              obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
              by_cases hs : q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S <;>
                simp [hq1, hq2, hs]
          _ = ∑ q ∈ S ×ˢ S,
              (if (q.1 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
                  ∧ q.2 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
                  ∧ q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S) then (1 : ℝ) else 0) :=
              Finset.sum_subset
                (Finset.product_subset_product
                  (Sub38ExtensionEnergy.extSet38_subset S 1 _)
                  (Sub38ExtensionEnergy.extSet38_subset S 1 _))
                (fun q _ hqE => if_neg (fun h =>
                  hqE (Finset.mem_product.mpr ⟨h.1, h.2.1⟩)))
      rw [h1, h2]
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have e1 : q.1 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
          ↔ q.1 + x ∈ Sub38ExtensionEnergy.twoS38 S := by
        rw [mem_Efib223]
        exact ⟨fun h => by rw [add_comm]; exact h.2, fun h => ⟨hq1, by rwa [add_comm]⟩⟩
      have e2 : q.2 ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)
          ↔ q.2 + x ∈ Sub38ExtensionEnergy.twoS38 S := by
        rw [mem_Efib223]
        exact ⟨fun h => by rw [add_comm]; exact h.2, fun h => ⟨hq2, by rwa [add_comm]⟩⟩
      by_cases hs : q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S <;>
        by_cases hh1 : q.1 + x ∈ Sub38ExtensionEnergy.twoS38 S <;>
        by_cases hh2 : q.2 + x ∈ Sub38ExtensionEnergy.twoS38 S <;>
        simp [e1, e2, hs, hh1, hh2]
    rw [Finset.sum_congr rfl hperx]
    exact Finset.sum_comm
  rw [hLHS, hRHS]

/-! ## §2. Named inputs and loss forms -/

/-- Ambient density `α = |S|/N`. -/
noncomputable def alpha250 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : ℝ :=
  (S.card : ℝ) / (N : ℝ)

/-- **Main-term input (`MainTerm250 lam1`)**: `α|S|² ≤ lam1·pairSet(S)`
(main term `θ ≥ α/lam1`). `hp1` gives only `lam1 = 8αe^{363kf}` (§3). -/
def MainTerm250 {N : ℕ} [NeZero N] (lam1 : ℝ) (S : Finset (ZMod N)) : Prop :=
  alpha250 S * (S.card : ℝ) ^ 2 ≤ lam1 * pairSet241c S S

/-- **Fibre equidistribution input (`FibrePair250 lam2`)**: for level-1
fibres, `pairSet(E_x) ≥ min(|E_x|, α|E_x|²/lam2)` in disjunctive form
(small fibres by diagonal, large fibres by equidistribution). -/
def FibrePair250 {N : ℕ} [NeZero N] (lam2 : ℝ) (S : Finset (ZMod N)) : Prop :=
  ∀ x ∈ S,
    ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) ≤ lam2 / alpha250 S
      ∨ alpha250 S * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) ^ 2
        ≤ lam2 * pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))

/-- **Gap fibre-pair input with loss (`GapFibre250loss lam`)**: `D2` only at
gap pairs `midRep(T_p) > |S|`, with explicit loss `lam ≥ 1`. -/
def GapFibre250loss {kf N : ℕ} [NeZero N] (lam : ℝ) (S : Finset (ZMod N)) : Prop :=
  ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
    ∀ k : ℕ, 1 ≤ k → k < kf →
      (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ lam * (S.card : ℝ)
          * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2),
              pairSet241c S
                (Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2)

/-- **PairStep with loss `lam`** (all good pairs). -/
def PairStepLoss250 {kf N : ℕ} [NeZero N] (lam : ℝ) (S : Finset (ZMod N)) : Prop :=
  ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
    ∀ k : ℕ, 1 ≤ k → k < kf →
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ lam * (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2)

/-! ## §3. FirstMoment247 modulo `MainTerm250` + `FibrePair250`; hp1 instantiation -/

/-- **FirstMoment247 modulo `MainTerm250 lam1` + `FibrePair250 lam2`**
with explicit budgets `4lam1lam2L_C ≤ α²`, `2lam1lam2 ≤ α²|S|`
(CS split at `|E_x|=lam2/α` over the identity §1). -/
theorem FirstMoment247_of_equid250 {C : ℝ} {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmain : MainTerm250 lam1 S) (hequid : FibrePair250 lam2 S)
    (hbud1 : 4 * lam1 * lam2 * Real.exp (-(C * (B237 kf) ^ 12)) ≤ (alpha250 S) ^ 2)
    (hbud2 : 2 * lam1 * lam2 ≤ (alpha250 S) ^ 2 * (S.card : ℝ)) :
    FirstMoment247 (C := C) (kf := kf) S := by
  classical
  set α : ℝ := alpha250 S with hαdef
  set L : ℝ := Real.exp (-(C * (B237 kf) ^ 12)) with hLdef
  set G : ℝ := pairSet241c S S with hGdef
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : 0 < α := by
    rw [hαdef]
    unfold alpha250
    exact div_pos hsposR hNposR
  have hmain0 : α * (S.card : ℝ) ^ 2 ≤ lam1 * G := hmain
  have hSeq : (∑ x ∈ S,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) = G := by
    calc (∑ x ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))
        = ∑ x ∈ S, (((S ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.inter_eq_right.mpr (Sub38ExtensionEnergy.extSet38_subset S 1 _)]
      _ = pairSet241c S S :=
          sum_inter_Ecard_eq_pairSet241c (Finset.Subset.refl S)
      _ = G := rfl
  have hGpos : 0 < G := by
    have h1 : (0 : ℝ) < lam1 * G :=
      lt_of_lt_of_le (mul_pos hαpos (pow_pos hsposR 2)) hmain0
    by_contra hc
    push_neg at hc
    have h2 : lam1 * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam1.le hc
    linarith
  have hGge : α * (S.card : ℝ) ^ 2 / lam1 ≤ G := by
    rw [div_le_iff₀ hlam1, mul_comm G lam1]
    exact hmain0
  set Sbig := S.filter (fun x => lam2 / α
    < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) with hSbigdef
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun x => lam2 / α < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))
    (fun x => ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))
  rw [← hSbigdef] at hsplit
  have hsmall_le : (∑ x ∈ S.filter (fun x => ¬ lam2 / α
        < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))
      ≤ (S.card : ℝ) * (lam2 / α) := by
    calc (∑ x ∈ S.filter (fun x => ¬ lam2 / α
          < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))
        ≤ ∑ _x ∈ S.filter (fun x => ¬ lam2 / α
            < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)), (lam2 / α) :=
          Finset.sum_le_sum (fun x hx => le_of_not_gt (Finset.mem_filter.mp hx).2)
      _ = (((S.filter (fun x => ¬ lam2 / α
            < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))).card : ℝ))
          * (lam2 / α) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (lam2 / α) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
            (div_nonneg hlam2.le hαpos.le)
  have hSv0_le : (S.card : ℝ) * (lam2 / α) ≤ G / 2 := by
    have hαGge : α * (α * (S.card : ℝ) ^ 2 / lam1) ≤ α * G :=
      mul_le_mul_of_nonneg_left hGge hαpos.le
    have hbud2' : 2 * (S.card : ℝ) * lam2 ≤ α * (α * (S.card : ℝ) ^ 2 / lam1) := by
      have hmul := mul_le_mul_of_nonneg_right hbud2 hsposR.le
      have e : α * (α * (S.card : ℝ) ^ 2 / lam1) = (α ^ 2 * (S.card : ℝ) ^ 2) / lam1 := by
        rw [← mul_div_assoc]
        congr 1
        ring
      have e2 : (2 * (S.card : ℝ) * lam2) * lam1 = (2 * lam1 * lam2) * (S.card : ℝ) := by ring
      have e3 : α ^ 2 * (S.card : ℝ) ^ 2 = (α ^ 2 * (S.card : ℝ)) * (S.card : ℝ) := by ring
      rw [e, le_div_iff₀ hlam1]
      linarith [hmul, e2, e3]
    have h2le : 2 * ((S.card : ℝ) * lam2) ≤ α * G := by
      have h1 := le_trans hbud2' hαGge
      have e : 2 * (S.card : ℝ) * lam2 = 2 * ((S.card : ℝ) * lam2) := by ring
      linarith [h1, e]
    have e : (S.card : ℝ) * (lam2 / α) = ((S.card : ℝ) * lam2) / α := by
      rw [← mul_div_assoc]
    rw [e, div_le_iff₀ hαpos]
    linarith [h2le]
  have hSbig_ge : G / 2 ≤ ∑ x ∈ Sbig,
      ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) := by
    linarith [hsplit, hSeq, hsmall_le, hSv0_le]
  have hCS : (∑ x ∈ Sbig,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) ^ 2
      ≤ (S.card : ℝ) * ∑ x ∈ Sbig,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) ^ 2 := by
    have hC := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 Sbig
      (fun x => ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))
      (fun x _ => Nat.cast_nonneg _) 1
    have hC2 : (∑ x ∈ Sbig,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) ^ 2
        ≤ (Sbig.card : ℝ) * ∑ x ∈ Sbig,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) ^ 2 := by
      simpa using hC
    have hcardle : (Sbig.card : ℝ) ≤ (S.card : ℝ) := by
      rw [hSbigdef]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact le_trans hC2 (mul_le_mul_of_nonneg_right hcardle
      (Finset.sum_nonneg (fun x _ => pow_nonneg (Nat.cast_nonneg _) 2)))
  have hCpair : α * (∑ x ∈ Sbig,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) ^ 2)
      ≤ lam2 * ∑ x ∈ Sbig, pairSet241c S
        (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hx' : x ∈ S.filter (fun x => lam2 / α
        < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) := hx
    have hxS : x ∈ S := (Finset.mem_filter.mp hx').1
    have hxlt := (Finset.mem_filter.mp hx').2
    obtain h | h := hequid x hxS
    · exfalso
      linarith [h, hxlt]
    · exact h
  have hDpair : (∑ x ∈ Sbig, pairSet241c S
        (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)))
      ≤ ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((Tfin225 S p.1 p.2).card : ℝ) := by
    rw [sum_Tfin_card_eq_sum_pairSet250]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => pairSet241c_nonneg250 S _)
    rw [hSbigdef]
    exact Finset.filter_subset _ _
  have hB : (G / 2) ^ 2 ≤ (∑ x ∈ Sbig,
      ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hGpos.le]) hSbig_ge 2
  have hchain : α * (G / 2) ^ 2 ≤ (S.card : ℝ) * lam2
      * ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((Tfin225 S p.1 p.2).card : ℝ) := by
    calc α * (G / 2) ^ 2
        ≤ α * (∑ x ∈ Sbig,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hB hαpos.le
      _ ≤ α * ((S.card : ℝ) * ∑ x ∈ Sbig,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS hαpos.le
      _ = (S.card : ℝ) * (α * ∑ x ∈ Sbig,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) ^ 2) := by ring
      _ ≤ (S.card : ℝ) * (lam2 * ∑ x ∈ Sbig, pairSet241c S
            (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x))) :=
          mul_le_mul_of_nonneg_left hCpair hsposR.le
      _ ≤ (S.card : ℝ) * (lam2 * ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((Tfin225 S p.1 p.2).card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hDpair hlam2.le) hsposR.le
      _ = (S.card : ℝ) * lam2 * ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((Tfin225 S p.1 p.2).card : ℝ) := by ring
  have hαG : 4 * lam2 * L * (S.card : ℝ) ^ 2 ≤ α * G := by
    have hα2ge : 4 * lam2 * L ≤ α ^ 2 / lam1 := by
      rw [le_div_iff₀ hlam1]
      have e : (4 * lam2 * L) * lam1 = 4 * lam1 * lam2 * L := by ring
      linarith [hbud1, e]
    have h1 : α * (α * (S.card : ℝ) ^ 2 / lam1) ≤ α * G :=
      mul_le_mul_of_nonneg_left hGge hαpos.le
    have h2 : (4 * lam2 * L) * (S.card : ℝ) ^ 2 ≤ (α ^ 2 / lam1) * (S.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hα2ge (pow_nonneg hsposR.le 2)
    have e : (α ^ 2 / lam1) * (S.card : ℝ) ^ 2 = α * (α * (S.card : ℝ) ^ 2 / lam1) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      congr 1
      ring
    have e2 : 4 * lam2 * L * (S.card : ℝ) ^ 2 = (4 * lam2 * L) * (S.card : ℝ) ^ 2 := by ring
    linarith [h1, h2, e, e2]
  have hkey : (S.card : ℝ) * lam2 * ((S.card : ℝ) * L * G) ≤ α * (G / 2) ^ 2 := by
    have hGG : (4 * lam2 * L * (S.card : ℝ) ^ 2) * G ≤ (α * G) * G :=
      mul_le_mul_of_nonneg_right hαG hGpos.le
    have e1 : α * (G / 2) ^ 2 = (α * G) * G / 4 := by ring
    have e2 : (S.card : ℝ) * lam2 * ((S.card : ℝ) * L * G)
        = (4 * lam2 * L * (S.card : ℝ) ^ 2) * G / 4 := by ring
    linarith [hGG, e1, e2]
  have hfin : (S.card : ℝ) * L * G
      ≤ ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((Tfin225 S p.1 p.2).card : ℝ) := by
    have hpos : (0 : ℝ) < (S.card : ℝ) * lam2 := mul_pos hsposR hlam2
    have h := le_trans hkey hchain
    exact le_of_mul_le_mul_left h hpos
  unfold FirstMoment247
  rw [card_good_eq_pairSet250, ← hLdef, ← hGdef]
  have e : 2 * ((S.card : ℝ) * L / 2) * G = (S.card : ℝ) * L * G := by ring
  linarith [hfin, e]

/-- **`hp1` gives `MainTerm250` only with `lam1 = 8α·e^{363kf}`**
(`midRep ≤ pairSet`, odd `N`): the exact shortfall vs `Dd^{O(1)}`. -/
theorem MainTerm250_of_hp1 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hNodd : Odd N)
    (hHp1 : ((S.card : ℝ) ^ 2) / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 S) :
    MainTerm250 (8 * alpha250 S * Real.exp (363 * (kf : ℝ))) S := by
  have hpair : Sub44Propagation.midRepSum44 S ≤ pairSet241c S S :=
    midRep_le_pairSet241b hNodd (S := S) (V := S) (Finset.Subset.refl S)
  have hαnn : (0 : ℝ) ≤ alpha250 S := by
    unfold alpha250
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hnn : (0 : ℝ) ≤ 8 * alpha250 S * Real.exp (363 * (kf : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hαnn) (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (le_trans hHp1 hpair) hnn
  have heq : (8 * alpha250 S * Real.exp (363 * (kf : ℝ)))
        * (((S.card : ℝ) ^ 2) / (8 * Real.exp (363 * (kf : ℝ))))
      = alpha250 S * (S.card : ℝ) ^ 2 := by
    have h8e : (8 : ℝ) * Real.exp (363 * (kf : ℝ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
    rw [mul_div_assoc', div_eq_iff h8e]
    ring
  show alpha250 S * (S.card : ℝ) ^ 2
    ≤ (8 * alpha250 S * Real.exp (363 * (kf : ℝ))) * pairSet241c S S
  linarith [h, heq]

/-- **FirstMoment247 from `hp1` + `FibrePair250`** with the explicit
(budget-failing at produced scale, header) numeric hypotheses at
`lam1 = 8αe^{363kf}`. -/
theorem FirstMoment247_of_hp1_equid250 {C : ℝ} {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) (hNodd : Odd N)
    (hHp1 : ((S.card : ℝ) ^ 2) / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 S)
    {lam2 : ℝ} (hlam2 : 0 < lam2) (hequid : FibrePair250 lam2 S)
    (hbud1 : 4 * (8 * alpha250 S * Real.exp (363 * (kf : ℝ))) * lam2
        * Real.exp (-(C * (B237 kf) ^ 12)) ≤ (alpha250 S) ^ 2)
    (hbud2 : 2 * (8 * alpha250 S * Real.exp (363 * (kf : ℝ))) * lam2
        ≤ (alpha250 S) ^ 2 * (S.card : ℝ)) :
    FirstMoment247 (C := C) (kf := kf) S := by
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : 0 < alpha250 S := by
    unfold alpha250
    exact div_pos hsposR hNposR
  have hlam1pos : (0 : ℝ) < 8 * alpha250 S * Real.exp (363 * (kf : ℝ)) :=
    mul_pos (mul_pos (by norm_num) hαpos) (Real.exp_pos _)
  exact FirstMoment247_of_equid250 hSpos hlam1pos hlam2
    (MainTerm250_of_hp1 hNodd hHp1) hequid hbud1 hbud2

/-- **`MainTerm250` at produced tuples from `TraceAlt242`** (Sub244
`hp1_prod209_of_TraceAlt244`), with `lam1 = 8αe^{363kf}`. -/
theorem MainTerm250_of_TraceAlt250 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    MainTerm250 (8 * alpha250 (X''.image f) * Real.exp (363 * (kf : ℝ)))
      (X''.image f) := by
  obtain ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
    hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩ := hprod
  exact MainTerm250_of_hp1 hNodd
    (Erdos787Analytic.Sub244KMAudit.hp1_prod209_of_TraceAlt244 hTrace hdata hthrX
      hY0Y hY0diag hXpsub hdouble hXpdiag hXpne hthrXp hXsub hhalf hf hNgt hNle
      hNbound hNodd)

/-! ## §4. `#good` lower bound + `hBig237` + `Scale236` from `MainTerm250` -/

/-- `#good ≥ |S|²·exp(−C·B237^12)` from `MainTerm250 lam1` + budget `lam1L_C ≤ α`. -/
theorem card_good_ge250 {C : ℝ} {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {lam1 : ℝ} (hlam1 : 0 < lam1) (hmain : MainTerm250 lam1 S)
    (hbud0 : lam1 * Real.exp (-(C * (B237 kf) ^ 12)) ≤ alpha250 S) :
    (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
  rw [card_good_eq_pairSet250]
  have hmain0 : alpha250 S * (S.card : ℝ) ^ 2 ≤ lam1 * pairSet241c S S := hmain
  have h1 : lam1 * ((S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12)))
      ≤ lam1 * pairSet241c S S := by
    have hm := mul_le_mul_of_nonneg_right hbud0 (pow_nonneg (Nat.cast_nonneg S.card) 2)
    have e1 : (lam1 * Real.exp (-(C * (B237 kf) ^ 12))) * (S.card : ℝ) ^ 2
        = lam1 * ((S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))) := by ring
    linarith [hm, hmain0, e1]
  exact le_of_mul_le_mul_left h1 hlam1

/-- **`hBig237` modulo `FirstMoment247` + `MainTerm250`** (Sub247 Engel
chain with `#good` from `MainTerm250` instead of KM). -/
theorem hBig250_of_firstMoment_main250 {C : ℝ} (hCnn : 0 ≤ C) {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf)
    {S : Finset (ZMod N)} {lam1 : ℝ} (hlam1 : 0 < lam1) (hmain : MainTerm250 lam1 S)
    (hbud0 : lam1 * Real.exp (-(C * (B237 kf) ^ 12)) ≤ alpha250 S)
    (hFirst : FirstMoment247 (C := C) (kf := kf) S) :
    (S.card : ℝ) ^ 4 * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 4
        * Real.exp (-(2 * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))) / 8
      ≤ ∑ p ∈ ((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
          (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2 := by
  classical
  set L := Real.exp (-(C * (B237 kf) ^ 12)) with hLdef
  set Λ₁ := B237 kf + C * (B237 kf) ^ 12 + 2 with hΛdef
  set t0 := (S.card : ℝ) * L / 2 with ht0def
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hCBnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
    mul_nonneg hCnn (pow_nonneg hBnn 12)
  have hLpos : (0 : ℝ) < L := by rw [hLdef]; exact Real.exp_pos _
  have ht0nn : (0 : ℝ) ≤ t0 := by
    rw [ht0def]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hLpos.le) (by norm_num)
  have hLle1 : L ≤ 1 := by
    rw [hLdef]
    have h := Real.exp_le_exp.mpr (show (-(C * (B237 kf) ^ 12) : ℝ) ≤ 0 by linarith [hCBnn])
    simpa using h
  have hΛnn : (0 : ℝ) ≤ Λ₁ := by rw [hΛdef]; linarith [hBnn, hCBnn]
  have hEle1 : Real.exp (-(2 * (C * Λ₁ ^ 12))) ≤ 1 := by
    have hnn : (0 : ℝ) ≤ 2 * (C * Λ₁ ^ 12) :=
      mul_nonneg (by norm_num) (mul_nonneg hCnn (pow_nonneg hΛnn 12))
    have h := Real.exp_le_exp.mpr (show (-(2 * (C * Λ₁ ^ 12)) : ℝ) ≤ 0 by linarith [hnn])
    simpa using h
  have hLE2 : L * Real.exp (-(2 * (C * Λ₁ ^ 12))) ≤ 2 := by
    have h := mul_le_mul hLle1 hEle1 (Real.exp_pos _).le (by norm_num)
    simp at h
    linarith [h]
  have hA := sum_Tfin_sq_ge247 hFirst
  rw [← hLdef, ← ht0def] at hA
  have hB := card_good_ge250 hlam1 hmain hbud0
  rw [← hLdef] at hB
  have hsnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hstep2 : (S.card : ℝ) ^ 4 * L ^ 3 / 4
      ≤ t0 ^ 2 * (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
    have h1 : t0 ^ 2 * ((S.card : ℝ) ^ 2 * L)
        ≤ t0 ^ 2 * (((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hB (pow_nonneg ht0nn 2)
    have heq : t0 ^ 2 * ((S.card : ℝ) ^ 2 * L) = (S.card : ℝ) ^ 4 * L ^ 3 / 4 := by
      rw [ht0def]
      ring
    linarith [h1, heq]
  have hs4L3nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 4 * L ^ 3 :=
    mul_nonneg (pow_nonneg hsnn 4) (pow_nonneg hLpos.le 3)
  have hstep3 : (S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8
      ≤ (S.card : ℝ) ^ 4 * L ^ 3 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hLE2 hs4L3nn
    have e1 : (S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12)))
        = ((S.card : ℝ) ^ 4 * L ^ 3) * (L * Real.exp (-(2 * (C * Λ₁ ^ 12)))) := by ring
    rw [e1]
    linarith [hmul]
  exact le_trans hstep3 (le_trans hstep2 hA)

/-- **`Scale236` at produced tuples modulo `MainTerm250` + `FibrePair250`**
(KM-free given `hBig`; Sub237 `Scale236_produced_of_big237`). -/
theorem Scale236_produced_of_250inputs {C : ℝ} (hC : 0 < C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmain : MainTerm250 lam1 (X''.image f)) (hequid : FibrePair250 lam2 (X''.image f))
    (hbud0 : lam1 * Real.exp (-(C * (B237 kf) ^ 12)) ≤ alpha250 (X''.image f))
    (hbud1 : 4 * lam1 * lam2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ (alpha250 (X''.image f)) ^ 2)
    (hbud2 : 2 * lam1 * lam2 ≤ (alpha250 (X''.image f)) ^ 2 * ((X''.image f).card : ℝ)) :
    Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  have hk2 : 2 ≤ kf :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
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
  have hFirst := FirstMoment247_of_equid250 hSpos hlam1 hlam2 hmain hequid hbud1 hbud2
  have hBig := hBig250_of_firstMoment_main250 hC.le hk2 hlam1 hmain hbud0 hFirst
  exact Scale236_produced_of_big237 hC hkfBig hprod0 hBig

/-! ## §5. Margin Scale236/HNum235 with loss `lam^(r-1)` (Sub237 proof adapted) -/

/-- **Scale236 with margin `lam^(r-1)`**: same witnesses as Sub237
`Scale236_of_big237`, numeric domination strengthened by `lam^(r-1)`
under the explicit log-budget `hlogJ`
(`(2r+1)log2 + (r-1)log lam ≤ -(r+2)CΛ₁^12 - (2r+2)CB^12 + (r-1)log(2K)`;
true for `lam=Dd^{O(1)}`, `kf≥kf0`, margin `kf·(360r-367)` in Sub237 proof). -/
theorem ScaleMargin250 {C lam : ℝ} (hCnn : 0 ≤ C) (hlampos : 0 < lam)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    (hBud1 : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hBig : (S.card : ℝ) ^ 4 * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 4
          * Real.exp (-(2 * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))) / 8
        ≤ ∑ p ∈ ((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
            (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)
    (hlogJ : ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2 + ((r - 1 : ℕ) : ℝ) * Real.log lam
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) :
    ∀ r : ℕ, 2 ≤ r → r < kf →
      ∃ (P' : Finset (ZMod N × ZMod N)) (t0 Λ : ℝ),
        P' ⊆ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)
        ∧ 0 < t0
        ∧ (∀ p ∈ P', t0 ≤ (((Tfin225 S p.1 p.2).card : ℝ)))
        ∧ (∀ p ∈ P', Real.log (2 * (N : ℝ)
            / (((Tfin225 S p.1 p.2).card : ℝ))) ≤ Λ)
        ∧ lam ^ (r - 1)
            * ((S.card : ℝ) ^ (r - 1)
              * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
                    (8 * Real.exp (363 * (kf : ℝ))) r
                  * (∑ p ∈ (S ×ˢ S).filter
                      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                      (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
                + 2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
                    (8 * Real.exp (363 * (kf : ℝ))) (r + 1)
                    * ((goodPrefixes S (Sub44Propagation.tau44
                        (Sub57FinalAssembly.tau1Canon S)
                        (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
                    * (S.card : ℝ) ^ 2))
          ≤ Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
            * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) := by
  intro r hr2 hrkf
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set Kprod : ℝ := 8 * Real.exp (363 * (kf : ℝ)) with hKdef
  set L : ℝ := Real.exp (-(C * (B237 kf) ^ 12)) with hLdef
  set Λ₁ : ℝ := B237 kf + C * (B237 kf) ^ 12 + 2 with hΛdef
  set t0 : ℝ := (S.card : ℝ) * L / 2 with ht0def
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hΛnn : 0 ≤ Λ₁ := by
    rw [hΛdef]
    have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hCnn (pow_nonneg hBnn 12)
    linarith [hBnn, hnn]
  have hLpos : 0 < L := by rw [hLdef]; exact Real.exp_pos _
  have ht0pos : 0 < t0 := by
    rw [ht0def]
    exact div_pos (mul_pos hsposR hLpos) (by norm_num)
  have hKpos : 0 < Kprod := by rw [hKdef]; positivity
  have hKge1 : (1 : ℝ) ≤ Kprod := by
    rw [hKdef]
    have h1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    linarith [h1]
  have h2Kpos : (0 : ℝ) < 2 * Kprod := by linarith [hKpos]
  have h2Kge2 : (2 : ℝ) ≤ 2 * Kprod := by linarith [hKge1]
  have hτhalf : τ₁ ≤ (S.card : ℝ) / 2 := tau1Canon_le_half237 hSpos
  have hτhalf2 : 2 * τ₁ ≤ (S.card : ℝ) := by linarith [hτhalf]
  have hBud2 : C * (B237 kf) ^ 12 ≤ (kf : ℝ) := by
    have hBΛ : B237 kf ≤ Λ₁ := by
      rw [hΛdef]
      have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
        mul_nonneg hCnn (pow_nonneg hBnn 12)
      linarith [hnn]
    calc C * (B237 kf) ^ 12 ≤ C * Λ₁ ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBΛ 12) hCnn
      _ ≤ (kf : ℝ) := hBud1
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    ring
  have hKlog : Real.log (2 * Kprod) = 363 * (kf : ℝ) + Real.log 16 := by
    rw [hKdef]
    have heq : (2 : ℝ) * (8 * Real.exp (363 * (kf : ℝ)))
        = 16 * Real.exp (363 * (kf : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hr1 : 1 ≤ r := by omega
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hkf1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast (show 1 ≤ kf by omega)
  set P' : Finset (ZMod N × ZMod N) := ((S ×ˢ S).filter
      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
      (fun p => t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ)) with hP'def
  refine ⟨P', t0, Λ₁, Finset.filter_subset _ _, ht0pos, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    exact log_two_div_le237 hCnn hkf2 hSpos hdens
      (lt_of_lt_of_le ht0pos (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hp).2
  · have hτr : Sub44Propagation.tau44 τ₁ Kprod r = τ₁ / (2 * Kprod) ^ (r - 1) := rfl
    have hτr1 : Sub44Propagation.tau44 τ₁ Kprod (r + 1) = τ₁ / (2 * Kprod) ^ r := by
      unfold Sub44Propagation.tau44
      rw [Nat.add_sub_cancel]
    have hSumTfin := sum_Tfin_pow_le237 S r
    have hgood : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
        ≤ (S.card : ℝ) ^ r := by
      have h := Erdos787Analytic.Sub214OffDiag.card_goodPrefixes_le214 S
        (Sub44Propagation.tau44 τ₁ Kprod) r
      have hc : (((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℕ) : ℝ)
          ≤ (((S.card ^ r : ℕ)) : ℝ) := by exact_mod_cast h
      push_cast at hc
      exact hc
    have hterm1 : Sub44Propagation.tau44 τ₁ Kprod r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        ≤ (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
      calc Sub44Propagation.tau44 τ₁ Kprod r
            * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
          = (τ₁ / (2 * Kprod) ^ (r - 1))
            * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                (((Tfin225 S p.1 p.2).card : ℝ)) ^ r) := by rw [hτr]
        _ ≤ (τ₁ / (2 * Kprod) ^ (r - 1)) * (S.card : ℝ) ^ (r + 2) :=
            mul_le_mul_of_nonneg_left hSumTfin (div_nonneg hτpos.le (pow_pos h2Kpos _).le)
        _ ≤ (((S.card : ℝ) / 2) / (2 * Kprod) ^ (r - 1)) * (S.card : ℝ) ^ (r + 2) :=
            mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_right (pow_pos h2Kpos _)).mpr hτhalf)
              (pow_nonneg hsposR.le _)
        _ = (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
            rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
            field_simp
            ring
    have hterm2 : 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
          * (S.card : ℝ) ^ 2
        ≤ (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
      have hpow2K : (2 * Kprod) ^ r = (2 * Kprod) ^ (r - 1) * (2 * Kprod) := by
        nth_rewrite 1 [show r = (r - 1) + 1 by omega]
        rw [pow_succ]
      calc 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
            * (S.card : ℝ) ^ 2
          = (2 * τ₁ / (2 * Kprod) ^ r)
            * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
              * (S.card : ℝ) ^ 2) := by rw [hτr1]; ring
        _ ≤ (2 * τ₁ / (2 * Kprod) ^ r) * ((S.card : ℝ) ^ r * (S.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hgood (pow_nonneg hsposR.le 2))
              (div_nonneg (mul_nonneg (by norm_num) hτpos.le) (pow_pos h2Kpos _).le)
        _ = (2 * τ₁ / (2 * Kprod) ^ r) * (S.card : ℝ) ^ (r + 2) := by
            rw [← pow_add]
        _ ≤ ((S.card : ℝ) / (2 * Kprod) ^ r) * (S.card : ℝ) ^ (r + 2) :=
            mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_right (pow_pos h2Kpos _)).mpr hτhalf2)
              (pow_nonneg hsposR.le _)
        _ = (S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ r := by
            rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
            ring
        _ ≤ (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
            apply div_le_div_of_nonneg_left (pow_nonneg hsposR.le _)
              (mul_pos (by norm_num) (pow_pos h2Kpos _))
            calc 2 * (2 * Kprod) ^ (r - 1) = (2 * Kprod) ^ (r - 1) * 2 := by ring
              _ ≤ (2 * Kprod) ^ (r - 1) * (2 * Kprod) :=
                  mul_le_mul_of_nonneg_left h2Kge2 (pow_nonneg h2Kpos.le _)
              _ = (2 * Kprod) ^ r := hpow2K.symm
    have hLHSle : Sub44Propagation.tau44 τ₁ Kprod r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
            * (S.card : ℝ) ^ 2
        ≤ (S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ (r - 1) := by
      have h := add_le_add hterm1 hterm2
      have heq : (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1))
          + (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1))
          = (S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ (r - 1) := by
        field_simp
        ring
      linarith [h, heq.le]
    have hLpow : L ^ (2 * r + 2)
        = Real.exp (-(((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))) := by
      rw [hLdef, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2Kpow : (2 * Kprod) ^ (r - 1)
        = Real.exp (((r - 1 : ℕ) : ℝ) * Real.log (2 * Kprod)) := by
      rw [Real.exp_nat_mul, Real.exp_log h2Kpos]
    have hprodeq : Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
          * (2 * Kprod) ^ (r - 1)
        = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))
            - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
            + ((r - 1 : ℕ) : ℝ) * Real.log (2 * Kprod)) := by
      rw [hLpow, h2Kpow, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> push_cast [Nat.cast_sub hr1.le] <;> ring
    have hprod_geJ : (2 : ℝ) ^ (2 * r + 1) * lam ^ (r - 1)
        ≤ Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
          * (2 * Kprod) ^ (r - 1) := by
      have e2 : (2 : ℝ) ^ (2 * r + 1)
          = Real.exp (((2 * r + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have elam : lam ^ (r - 1)
          = Real.exp (((r - 1 : ℕ) : ℝ) * Real.log lam) := by
        rw [Real.exp_nat_mul, Real.exp_log hlampos]
      calc (2 : ℝ) ^ (2 * r + 1) * lam ^ (r - 1)
          = Real.exp (((2 * r + 1 : ℕ) : ℝ) * Real.log 2
              + ((r - 1 : ℕ) : ℝ) * Real.log lam) := by
            rw [e2, elam, ← Real.exp_add]
        _ ≤ Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))
              - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
              + ((r - 1 : ℕ) : ℝ) * Real.log (2 * Kprod)) :=
            Real.exp_le_exp.mpr (hlogJ r hr2 hrkf)
        _ = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
              * (2 * Kprod) ^ (r - 1) := hprodeq.symm
    have hdivgeJ : lam ^ (r - 1) / (2 * Kprod) ^ (r - 1)
          ≤ Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
            / (2 : ℝ) ^ (2 * r + 1) := by
      rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _), div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos h2Kpos _)]
      have h := hprod_geJ
      rw [mul_comm ((2 : ℝ) ^ (2 * r + 1)) (lam ^ (r - 1))] at h
      exact h
    have hexp2 : Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12)))
          * Real.exp (-(2 * (C * Λ₁ ^ 12)))
        = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpowS : (S.card : ℝ) ^ (2 * r - 2) * (S.card : ℝ) ^ 4
        = (S.card : ℝ) ^ (2 * r + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hpowL : L ^ (2 * r - 2) * L ^ 4 = L ^ (2 * r + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow2 : (2 : ℝ) ^ (2 * r - 2) * 8 = (2 : ℝ) ^ (2 * r + 1) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
      congr 1
      omega
    have heqRHS : Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
          * ((S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8)
        = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
          * (S.card : ℝ) ^ (2 * r + 2) / (2 : ℝ) ^ (2 * r + 1) := by
      calc Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
            * ((S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8)
          = (Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12)))
              * Real.exp (-(2 * (C * Λ₁ ^ 12))))
            * ((S.card : ℝ) ^ (2 * r - 2) * (S.card : ℝ) ^ 4)
            * (L ^ (2 * r - 2) * L ^ 4) / ((2 : ℝ) ^ (2 * r - 2) * 8) := by
            rw [ht0def, div_pow, mul_pow]
            ring
        _ = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
            * (S.card : ℝ) ^ (2 * r + 2) / (2 : ℝ) ^ (2 * r + 1) := by
            rw [hexp2, hpowS, hpowL, hpow2]
            ring
    have hRHSgeJ : lam ^ (r - 1)
          * ((S.card : ℝ) ^ (2 * r + 2) / (2 * Kprod) ^ (r - 1))
        ≤ Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
          * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) := by
      calc lam ^ (r - 1) * ((S.card : ℝ) ^ (2 * r + 2) / (2 * Kprod) ^ (r - 1))
          = (lam ^ (r - 1) / (2 * Kprod) ^ (r - 1))
            * (S.card : ℝ) ^ (2 * r + 2) := by ring
        _ ≤ (Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
              / (2 : ℝ) ^ (2 * r + 1)) * (S.card : ℝ) ^ (2 * r + 2) :=
            mul_le_mul_of_nonneg_right hdivgeJ (pow_nonneg hsposR.le _)
        _ = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
              * (S.card : ℝ) ^ (2 * r + 2) / (2 : ℝ) ^ (2 * r + 1) := by ring
        _ = Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
              * ((S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8) :=
            heqRHS.symm
        _ ≤ Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
              * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hBig
              (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0pos.le _))
    have hpowabs : (S.card : ℝ) ^ (r - 1) * (S.card : ℝ) ^ (r + 3)
        = (S.card : ℝ) ^ (2 * r + 2) := by
      rw [← pow_add]
      congr 1
      omega
    calc lam ^ (r - 1) * ((S.card : ℝ) ^ (r - 1)
          * (Sub44Propagation.tau44 τ₁ Kprod r
              * (∑ p ∈ (S ×ˢ S).filter
                  (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
                * (S.card : ℝ) ^ 2))
        ≤ lam ^ (r - 1) * ((S.card : ℝ) ^ (r - 1)
            * ((S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ (r - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLHSle (pow_nonneg hsposR.le _))
            (pow_nonneg hlampos.le _)
      _ = lam ^ (r - 1) * ((S.card : ℝ) ^ (2 * r + 2) / (2 * Kprod) ^ (r - 1)) := by
          rw [← mul_div_assoc, hpowabs]
      _ ≤ Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
            * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) := hRHSgeJ

/-- **`HNum235` with margin `lam^(r-1)`** (levels `r≥2`), adapting Sub237
`HNum235_level_of_scale236`. -/
theorem HNumMargin250 {C lam : ℝ} (hCnn : 0 ≤ C)
    {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ}
    (hScaleM : ∀ r : ℕ, 2 ≤ r → r < kf →
      ∃ (P' : Finset (ZMod N × ZMod N)) (t0 Λ : ℝ),
        P' ⊆ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)
        ∧ 0 < t0
        ∧ (∀ p ∈ P', t0 ≤ (((Tfin225 S p.1 p.2).card : ℝ)))
        ∧ (∀ p ∈ P', Real.log (2 * (N : ℝ)
            / (((Tfin225 S p.1 p.2).card : ℝ))) ≤ Λ)
        ∧ lam ^ (r - 1)
            * ((S.card : ℝ) ^ (r - 1)
              * (Sub44Propagation.tau44 τ₁ K r
                  * (∑ p ∈ (S ×ˢ S).filter
                      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                      (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
                + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
                    * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
                    * (S.card : ℝ) ^ 2))
          ≤ Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
            * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)) :
    ∀ r : ℕ, 2 ≤ r → r < kf →
      lam ^ (r - 1)
          * (Sub44Propagation.tau44 τ₁ K r
              * (∑ p ∈ (S ×ˢ S).filter
                  (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
                * (S.card : ℝ) ^ 2)
        ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
              * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                  / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
          / (S.card : ℝ) ^ (r - 1) := by
  intro r hr2 hrkf
  obtain ⟨P', t0, Λ, hP'sub, ht0, hT0, hΛ, hNumScale⟩ := hScaleM r hr2 hrkf
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hper : ∀ p ∈ P',
      Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
          * (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2
        ≤ (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r := by
    intro p hp
    set T := Tfin225 S p.1 p.2 with hTdef
    have hTposR : (0 : ℝ) < (T.card : ℝ) :=
      lt_of_lt_of_le ht0 (hT0 p hp)
    have hTleN : (T.card : ℝ) ≤ (N : ℝ) := by
      have h := Finset.card_le_univ T
      rw [ZMod.card N] at h
      exact_mod_cast h
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / (T.card : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hTposR]
      linarith [hTleN, hNposR]
    have hpowle : (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12 ≤ Λ ^ 12 :=
      pow_le_pow_left₀ hlognn (hΛ p hp) 12
    have hexp : Real.exp (-((r : ℝ) * (C * Λ ^ 12)))
        ≤ Real.exp (-((r : ℝ)
            * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) := by
      apply Real.exp_le_exp.mpr
      have h1 : (0 : ℝ) ≤ (r : ℝ)
          * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12) := by
        positivity
      have h2 : (r : ℝ) * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)
          ≤ (r : ℝ) * (C * Λ ^ 12) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hpowle hCnn
      linarith [h1, h2]
    have hTpow : t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2
        ≤ (T.card : ℝ) ^ (2 * r) := by
      have h1 : (T.card : ℝ) ^ (2 * r)
          = (T.card : ℝ) ^ 2 * (T.card : ℝ) ^ (2 * r - 2) := by
        nth_rewrite 1 [show 2 * r = 2 + (2 * r - 2) by omega]
        rw [pow_add]
      have h2 : t0 ^ (2 * r - 2) ≤ (T.card : ℝ) ^ (2 * r - 2) :=
        pow_le_pow_left₀ ht0.le (hT0 p hp) _
      rw [h1]
      calc t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2
          = (T.card : ℝ) ^ 2 * t0 ^ (2 * r - 2) := by ring
        _ ≤ (T.card : ℝ) ^ 2 * (T.card : ℝ) ^ (2 * r - 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have heq : ((((T.card : ℝ)) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) ^ r)
        = (T.card : ℝ) ^ (2 * r)
          * Real.exp (-((r : ℝ)
              * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      have harg : ((r : ℝ) * (-(C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)))
          = -((r : ℝ) * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)) := by ring
      rw [harg]
    rw [heq]
    calc Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2
        = (t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2)
          * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) := by ring
      _ ≤ (T.card : ℝ) ^ (2 * r) * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) :=
          mul_le_mul_of_nonneg_right hTpow (Real.exp_pos _).le
      _ ≤ (T.card : ℝ) ^ (2 * r)
          * Real.exp (-((r : ℝ)
              * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsumP' : (∑ p ∈ P', Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
        * (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)
      ≤ ∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r :=
    Finset.sum_le_sum hper
  have hfactor : (∑ p ∈ P', Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
        * (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)
      = Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
        * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) := by
    rw [Finset.mul_sum]
  have hsubset : (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg hP'sub
      (fun p _ _ => pow_nonneg
        (mul_nonneg (sq_nonneg (((Tfin225 S p.1 p.2).card : ℝ))) (Real.exp_pos _).le) r)
  rw [le_div_iff₀ (pow_pos hsposR _)]
  linarith [hNumScale, hsumP', hfactor, hsubset]

/-! ## §6. Loss telescope + composition to WeightedFibreBound233 -/

/-- **PairStep with loss from `GapFibre250loss`** (non-gap pairs by
Sub241b monotonicity, `lam ≥ 1`). -/
theorem PairStepLoss250_of_gapLoss250 {kf N : ℕ} [NeZero N] {lam : ℝ} (hlam : 1 ≤ lam)
    {S : Finset (ZMod N)} (hGap : GapFibre250loss lam (kf := kf) S) :
    PairStepLoss250 lam (kf := kf) S := by
  intro p hp k hk hkf
  by_cases hle : Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ (S.card : ℝ)
  · calc Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) :=
          PairStep_of_midRep_le_card241b S (Tfin225 S p.1 p.2) hle hk
      _ ≤ lam * (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (Nat.cast_nonneg _) hlam)
            (Fmass231_nonneg241b S _ _)
  · calc Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ lam * (S.card : ℝ)
          * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2),
              pairSet241c S
                (Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2) :=
          hGap p hp k hk hkf (lt_of_not_ge hle)
      _ ≤ lam * (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) :=
          mul_le_mul_of_nonneg_left (sum_pairSet_le_Fmass_succ247 S (Tfin225 S p.1 p.2) k)
            (mul_nonneg (le_trans zero_le_one hlam) (Nat.cast_nonneg _))

/-- **PairCum with loss**: `midRep(T_p)^r ≤ (lam·|S|)^{r-1}·F_r(T_p)`
(adapt Sub241b `PairCum_of_PairStep241b`). -/
theorem PairCumLoss250 {kf N : ℕ} [NeZero N] (hNodd : Odd N) {lam : ℝ} (hlamnn : 0 ≤ lam)
    (S : Finset (ZMod N)) (hPair : PairStepLoss250 lam (kf := kf) S)
    (p : ZMod N × ZMod N)
    (hp : p ∈ (S ×ˢ S).filter
      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S))
    (r : ℕ) (hr : 1 ≤ r) (hrkf : r ≤ kf) :
    (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ r
      ≤ (lam * (S.card : ℝ)) ^ (r - 1) * Fmass231 S r (Tfin225 S p.1 p.2) := by
  classical
  have hTS : Tfin225 S p.1 p.2 ⊆ S :=
    fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1
  have hmnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) :=
    midRepSum44_nonneg235 _
  have hsn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hbase : (0 : ℝ) ≤ lam * (S.card : ℝ) := mul_nonneg hlamnn hsn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hmain : ∀ n : ℕ, n + 1 ≤ kf →
      (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1)
        ≤ (lam * (S.card : ℝ)) ^ n
          * Fmass231 S (n + 1) (Tfin225 S p.1 p.2) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.zero_add, pow_one, pow_zero, one_mul]
      exact Fmass_one_ge235 hNodd hTS
    | succ n ih =>
      intro hn1
      have hn1' : n + 1 ≤ kf := by omega
      have ih' := ih hn1'
      have hstep := hPair p hp (n + 1) (by omega) (by omega)
      calc (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1 + 1)
          = (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1)
            * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := by
            rw [pow_succ]
        _ ≤ ((lam * (S.card : ℝ)) ^ n
              * Fmass231 S (n + 1) (Tfin225 S p.1 p.2))
            * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) :=
            mul_le_mul_of_nonneg_right ih' hmnn
        _ = (lam * (S.card : ℝ)) ^ n
            * (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
              * Fmass231 S (n + 1) (Tfin225 S p.1 p.2)) := by ring
        _ ≤ (lam * (S.card : ℝ)) ^ n
            * (lam * (S.card : ℝ)
              * Fmass231 S (n + 1 + 1) (Tfin225 S p.1 p.2)) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hbase n)
        _ = (lam * (S.card : ℝ)) ^ (n + 1)
            * Fmass231 S (n + 1 + 1) (Tfin225 S p.1 p.2) := by
            rw [pow_succ]
            ring
  have h := hmain n (by omega)
  simpa using h

/-- **HF235 with loss**: `Σ_p midRep(T_p)^r ≤ (lam·|S|)^{r-1}·Σ_p F_r(T_p)`. -/
theorem HF235loss250_of_gapLoss250 {kf N : ℕ} [NeZero N] (hNodd : Odd N) {lam : ℝ}
    (hlam : 1 ≤ lam) (S : Finset (ZMod N))
    (hGap : GapFibre250loss lam (kf := kf) S) :
    ∀ r : ℕ, 1 ≤ r → r < kf →
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
        ≤ (lam * (S.card : ℝ)) ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Fmass231 S r (Tfin225 S p.1 p.2) := by
  have hPair := PairStepLoss250_of_gapLoss250 hlam hGap
  have hlamnn : (0 : ℝ) ≤ lam := le_trans zero_le_one hlam
  intro r hr1 hrkf
  calc (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (lam * (S.card : ℝ)) ^ (r - 1) * Fmass231 S r (Tfin225 S p.1 p.2) := by
        apply Finset.sum_le_sum
        intro p hp
        exact PairCumLoss250 hNodd hlamnn S hPair p hp r hr1 (by omega)
    _ = (lam * (S.card : ℝ)) ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Fmass231 S r (Tfin225 S p.1 p.2) := by
        rw [Finset.mul_sum]

/-- **Level bound at `r≥2` from HF-loss + HNum-margin + KM** (margin
`lam^(r-1)` cancels HF loss `lam^(r-1)` exactly; Sub231 assembly). -/
theorem avgPairWeak_level250 {C lam : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C) (hlam : 1 ≤ lam)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hGap : GapFibre250loss lam (kf := kf) S)
    (r : ℕ) (hr2 : 2 ≤ r) (hrkf : r < kf)
    (hHNumJ : lam ^ (r - 1)
          * (Sub44Propagation.tau44 τ₁ K r
              * (∑ p ∈ (S ×ˢ S).filter
                  (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
                * (S.card : ℝ) ^ 2)
        ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
              * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                  / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
          / (S.card : ℝ) ^ (r - 1)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hperKM : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r
        ≤ Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r := by
    intro p _
    refine pow_le_pow_left₀ ?_
      (midRep_ge_KM235 hKM (Tfin225 S p.1 p.2)) r
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsumKM := Finset.sum_le_sum hperKM
  have hFloss := HF235loss250_of_gapLoss250 hNodd hlam S hGap r (by omega) hrkf
  have hdivle : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)
      ≤ lam ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Fmass231 S r (Tfin225 S p.1 p.2) := by
    rw [div_le_iff₀ (pow_pos hsposR _)]
    have heq : (lam ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Fmass231 S r (Tfin225 S p.1 p.2))
        * (S.card : ℝ) ^ (r - 1)
      = (lam * (S.card : ℝ)) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Fmass231 S r (Tfin225 S p.1 p.2) := by
      rw [mul_pow]
      ring
    rw [heq]
    exact le_trans hsumKM hFloss
  have hMass : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Fmass231 S r (Tfin225 S p.1 p.2) :=
    le_of_mul_le_mul_left (le_trans hHNumJ hdivle)
      (pow_pos (lt_of_lt_of_le one_pos hlam) _)
  exact Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Fmass231 hSpos
    hτ₁pos hKpos r (by omega) hMass

/-- **AvgPairWeak at produced tuples modulo the named inputs**
(`KMInput230 C` + `hkfBig` + `GapFibre250loss lam` + `MainTerm250` +
`FibrePair250` + budgets incl. log-margin `hlogJ`): level 1 by Sub237
hybrid, levels `r≥2` by §5/§6 margin cancellation. -/
theorem avgPairWeak_produced_of_250inputs {C lam lam1 lam2 : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    (hlampos : 0 < lam) (hlam : 1 ≤ lam) (hlam1pos : 0 < lam1) (hlam2pos : 0 < lam2)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hmain : MainTerm250 lam1 (X''.image f))
    (hequid : FibrePair250 lam2 (X''.image f))
    (hGap : GapFibre250loss lam (kf := kf) (X''.image f))
    (hbud0 : lam1 * Real.exp (-(C * (B237 kf) ^ 12)) ≤ alpha250 (X''.image f))
    (hbud1 : 4 * lam1 * lam2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ (alpha250 (X''.image f)) ^ 2)
    (hbud2 : 2 * lam1 * lam2
      ≤ (alpha250 (X''.image f)) ^ 2 * ((X''.image f).card : ℝ))
    (hlogJ : ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2 + ((r - 1 : ℕ) : ℝ) * Real.log lam
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  have hk2 : 2 ≤ kf :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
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
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hFirst := FirstMoment247_of_equid250 hSpos hlam1pos hlam2pos hmain hequid hbud1 hbud2
  have hBig := hBig250_of_firstMoment_main250 hC.le hk2 hlam1pos hmain hbud0 hFirst
  have hScaleM := ScaleMargin250 hC.le hlampos hk2 hSpos hdens34 hkfBig hBig hlogJ
  have hHNumJall := HNumMargin250 hC.le hSpos hScaleM
  intro r hr1 hrkf
  by_cases hr1eq : r = 1
  · subst hr1eq
    have hBudlog : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12
        ≤ Real.log ((8 * Real.exp (363 * (kf : ℝ))) / 2) := by
      have e1 : (8 * Real.exp (363 * (kf : ℝ))) / 2
          = 4 * Real.exp (363 * (kf : ℝ)) := by ring
      rw [e1, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hkfnn : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
      linarith [hkfBig, hlog4, hkfnn]
    exact avgPairWeak_level1_hybrid237 hC.le hKM hNodd hk2 hSpos hdens34 hKpos hBudlog
  · have hr2 : 2 ≤ r := by omega
    exact avgPairWeak_level250 hKM hlam hNodd hSpos hτpos hKpos hGap r hr2 hrkf
      (hHNumJall r hr2 hrkf)

/-- **`WeightedFibreBound233` modulo the named inputs** (∀-form;
budget `∀kf, C·Λ₁(kf)^12 ≤ kf` holds eventually by Sub237
`exists_kf0_scale237`). -/
theorem WeightedFibreBound233_of_250inputs {C lam lam1 lam2 : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    (hlampos : 0 < lam) (hlam : 1 ≤ lam) (hlam1pos : 0 < lam1) (hlam2pos : 0 < lam2)
    (hBudAll : ∀ kf : ℕ, C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hmainAll : ∀ (kf N : ℕ) [NeZero N] (S : Finset (ZMod N)), MainTerm250 lam1 S)
    (hequidAll : ∀ (kf N : ℕ) [NeZero N] (S : Finset (ZMod N)), FibrePair250 lam2 S)
    (hGapAll : ∀ (kf N : ℕ) [NeZero N] (S : Finset (ZMod N)),
      GapFibre250loss lam (kf := kf) S)
    (hbud0All : ∀ (kf N : ℕ) [NeZero N] (S : Finset (ZMod N)),
      lam1 * Real.exp (-(C * (B237 kf) ^ 12)) ≤ alpha250 S)
    (hbud1All : ∀ (kf N : ℕ) [NeZero N] (S : Finset (ZMod N)),
      4 * lam1 * lam2 * Real.exp (-(C * (B237 kf) ^ 12)) ≤ (alpha250 S) ^ 2)
    (hbud2All : ∀ (kf N : ℕ) [NeZero N] (S : Finset (ZMod N)),
      2 * lam1 * lam2 ≤ (alpha250 S) ^ 2 * (S.card : ℝ))
    (hlogJAll : ∀ kf : ℕ, ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2 + ((r - 1 : ℕ) : ℝ) * Real.log lam
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) :
    Erdos787Analytic.Sub233Assembly.WeightedFibreBound233 := by
  intro kf X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne hthrXp
    N _instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  exact avgPairWeak_produced_of_250inputs hC hKM hlampos hlam hlam1pos hlam2pos
    (hBudAll kf) hprod (hmainAll kf N (X''.image f)) (hequidAll kf N (X''.image f))
    (hGapAll kf N (X''.image f)) (hbud0All kf N (X''.image f))
    (hbud1All kf N (X''.image f)) (hbud2All kf N (X''.image f)) (hlogJAll kf) r hr1 hrkf

end Erdos787Analytic.Sub250GapFibre

#print axioms Erdos787Analytic.Sub250GapFibre.sum_Tfin_card_eq_sum_pairSet250
#print axioms Erdos787Analytic.Sub250GapFibre.FirstMoment247_of_equid250
#print axioms Erdos787Analytic.Sub250GapFibre.MainTerm250_of_hp1
#print axioms Erdos787Analytic.Sub250GapFibre.FirstMoment247_of_hp1_equid250
#print axioms Erdos787Analytic.Sub250GapFibre.MainTerm250_of_TraceAlt250
#print axioms Erdos787Analytic.Sub250GapFibre.card_good_ge250
#print axioms Erdos787Analytic.Sub250GapFibre.hBig250_of_firstMoment_main250
#print axioms Erdos787Analytic.Sub250GapFibre.Scale236_produced_of_250inputs
#print axioms Erdos787Analytic.Sub250GapFibre.ScaleMargin250
#print axioms Erdos787Analytic.Sub250GapFibre.HNumMargin250
#print axioms Erdos787Analytic.Sub250GapFibre.PairStepLoss250_of_gapLoss250
#print axioms Erdos787Analytic.Sub250GapFibre.PairCumLoss250
#print axioms Erdos787Analytic.Sub250GapFibre.HF235loss250_of_gapLoss250
#print axioms Erdos787Analytic.Sub250GapFibre.avgPairWeak_level250
#print axioms Erdos787Analytic.Sub250GapFibre.avgPairWeak_produced_of_250inputs
#print axioms Erdos787Analytic.Sub250GapFibre.WeightedFibreBound233_of_250inputs
