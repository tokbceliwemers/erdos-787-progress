import Erdos787Analytic.Sub224CloseAvg
import Erdos787Analytic.Sub223AvgPairEighth
import Erdos787Analytic.Sub220TripleTau
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub225: `Q₁` for small `τ₁` via the coset main-set bound, and the general-`r` clique reduction

Scratch only: `C:\Temp\opencode\sub225_q1clique.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub225_q1clique.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports Sub224CloseAvg/Sub223AvgPairEighth/Sub220TripleTau/Sub219ModelSq/
Sub218SignedMain/Sub215FourierPair/Sub214OffDiag (built oleans present).

## Verdict

**Task A (conditional, exact hypothesis isolated).** Proved
(`midRep_ge_of_coset225`, `produced_Q1_ge_of_coset225`): for odd `N`,
nonempty `S`, any Chang finset `D` and `η ≥ 0` with the Sub219 tail
bound `‖Ŝ(ψ)‖ ≤ α·η` outside `closure(D)` and `η ≤ α/4`, the coset
hypothesis
```
hCoset : |S|³ / (2·|mainSet215 D|) ≤ tripleCount218 S S D
```
implies `midRepSum44 S ≥ α|S|²/4`, hence
`Q₁ := Σ_{t∈S}pair(E_{(t)}) ≥ α|S|²/4` (diagonal `Q₁ ≥ midRep`,
`Q1_ge_midRep225`), and at produced tuples
`Q₁ ≥ |S|²/(68·(Dd kf)⁴)` (using `α ≥ 1/(17(Dd kf)⁴)` from Sub215
`density_of_produced215`). Proof: err split at level 0
(`pairRel215_eq_errPart225`): `midRep = (|M_D|/N)·Triple_S +
Re(errPart_{out})`, Sub218's exact errPart=t​riple identity, tail
`‖errPart_out‖ ≤ N²·αη·Σ|Ŝ|² = η|S|²` (Sub215 `norm_errPart215_le` +
Parseval), and `hCoset` gives `(|M|/N)Triple_S ≥ α|S|²/2`.

`hCoset` is the coset-conjecture `E(x) ≥ 1/(2|M|)` for the coset
distribution `x` of `S` over `ann(M_D)`-cosets
(`Triple_S = |S|³·Σ_{A,B}x_Ax_Bx_{(A+B)/2}`): numerics
(`sub225_numeric.py`, random sparse/interval/Dirichlet distributions
on `Z_M`, `M=5..21`) give `min E·(2M) ∈ [1.1, 1.9]`, supporting
`E ≥ 1/(2M)`; the dyadic-Titu argument in the analysis gives only
`E ≥ 1/(27M)` in general (insufficient by the constant), and the
related claims `midRep·|S+S| ≥ |S|³/2` (local-search ratio `0.309`,
`sub225_numeric5.py`) and `E(S) ≤ 2|S|·midRep` (ratio `1.405`,
`sub225_numeric4.py`) are **false**. At produced tuples `η ≤ α/4`
is proved from Sub219 `exists_eta_D219` (`η² ≤ term219(1) ≤ α²/32`)
inside `produced_Q1_ge_of_coset225`; no `InitFirstOrWeak196` used.
`hCoset` for the specific `D219` is **not** proved here.

**Task B (general `r`, proved reduction).**
`Σ_{good_r}pair = Σ_{(a,b):a+b∈2S} N_r(T_{a,b})`
(`sum_pair_good_eq225`, `T_{a,b} = E_a∩E_b` level-1 fibres), and the
Markov-over-cliques bound
`N_r(T_{a,b}) ≥ (Σ_{t∈T_{a,b}}|E_t| − τ(r)|T_{a,b}|^r)/|S|`
(`Nr_ge225`: pairwise tuples in `T^r` split by threshold, constant
tuples contribute `Σ_{t∈T}|E_t|`) gives
```
Σ_{good_r}pair ≥ (Q₂ − τ(r)·midRep·|S|^r)/|S|,   Q₂ := Σ_{t∈S}|E_t|·pair(E_t)
```
(`sum_pair_good_ge_Q2225`, via `Σ_{a+b∈2S}Σ_{t∈T_{a,b}}|E_t| = Q₂`).
Hence level-`r` `AvgPairEighth` follows from the displayed `Q₂`
inequality (`avgPairEighth_level_of_Q2_ge225`). With
`Q₂ ≥ R₂ ≥ midRep²/|S|` (Sub224) this sufficient condition is
**false at `r ≥ 2` at produced scale** (constant tuples lose
`|T|^{r−1}`): interval `r=2` needs `Q₂ ≳ ατ(2)#good_2|S|²/8 ≈
L⁵/(64KN)` while `Q₂ ≈ L³/2`-scale from `R₂`; the sharp missing
input at `r ≥ 2` is a lower bound on the full clique counts
`N_r(T_{a,b}) ≫ |T_{a,b}|` (e.g. `N_r(T) ≥ |T|^r·p_T^{r(r−1)/2}`-type
for sum graphs, unproved here), resp. the TripleTau main term.

So: `Q₁ ≥ α|S|²/4` is proved conditional on the exact coset
hypothesis `hCoset` (with produced corollary `Q₁ ≥ |S|²/(68Dd⁴)`),
and general `r` is reduced to the displayed `Q₂` inequality;
`AvgPairEighth220` in full remains open exactly at `hCoset` (`r=1`,
small `τ₁`) and the clique-count bound (`r ≥ 2`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub225Q1Clique

set_option maxRecDepth 8192

/-! ## §1. `Q₁ ≥ midRep` (diagonal) -/

/-- `Q₁ ≥ midRepSum44 S`: `pair(E) ≥ |E|` fibrewise, summed over `S`. -/
theorem Q1_ge_midRep225 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    Sub44Propagation.midRepSum44 S
      ≤ ∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
  rw [← sum_card_Efib_eq_midRep223 hNodd S]
  apply Finset.sum_le_sum
  intro t _
  exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S 1 (fun _ => t)

/-! ## §2. Level-0 err split and `midRep ≥ α|S|²/4` under `hCoset` -/

/-- `pairRel215 S S` as a real number is `midRepSum44 S` (odd `N`). -/
theorem pairRel_self_eq_midRep225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    ((pairRel215 S S : ℕ) : ℝ) = Sub44Propagation.midRepSum44 S := by
  have h := pairRel215_eq_pairEnergy38 S 0 (0 : Fin 0 → ZMod N)
  rw [Sub38ExtensionEnergy.extSet38_zero] at h
  have hc : ((pairRel215 S S : ℕ) : ℝ)
      = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [hc]
  exact (Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
    (y := (0 : Fin 0 → ZMod N))).symm

/-- Split of `errPart215` at `0` (`0 ∈ M`). -/
theorem errPart_split_zero225 {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    {M : Finset (AddChar (ZMod N) ℂ)} (h0M : (0 : AddChar (ZMod N) ℂ) ∈ M) :
    errPart215 S T M
      = errPart215 S T {0}
        + errPart215 S T (M.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) := by
  classical
  have hfilter : M.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) = M.erase 0 := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact and_comm
  unfold errPart215
  rw [hfilter, Finset.sum_singleton, ← Finset.add_sum_erase M _ h0M, mul_add]

/-- Level-0 err split: `pair(S) = errPart_M + errPart_out` (complex). -/
theorem pairRel_eq_errPart225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    ((pairRel215 S S : ℕ) : ℂ)
      = errPart215 S S (mainSet215 D)
        + errPart215 S S
            (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ mainSet215 D)) := by
  classical
  have h1 := pairRel215_eq_main_add_err hNodd S S
  have h2 := err215_eq_main_add_tail215 S S (mainSet215 D) (zero_mem_mainSet215 D)
  have h3 := errPart_split_zero225 (S := S) (T := S)
    (M := mainSet215 D) (zero_mem_mainSet215 D)
  rw [errPart_zero216] at h3
  calc ((pairRel215 S S : ℕ) : ℂ)
      = ((((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 : ℝ) : ℂ) + err215 S S := h1
    _ = ((((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 : ℝ) : ℂ)
        + (errPart215 S S ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
          + errPart215 S S
              (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ mainSet215 D))) := by
        rw [h2]
    _ = errPart215 S S (mainSet215 D)
        + errPart215 S S
            (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ mainSet215 D)) := by
        rw [← add_assoc ((((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 : ℝ) : ℂ), ← h3]

/-- **Conditional `midRep ≥ α|S|²/4`** from the coset hypothesis
`hCoset : |S|³/(2|M_D|) ≤ Triple_S` and the Sub219 tail bound at
level `η ≤ α/4`. -/
theorem midRep_ge_of_coset225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {D : Finset (AddChar (ZMod N) ℂ)} {η : ℝ} (hηnn : 0 ≤ η)
    (hDtail : ∀ ψ : AddChar (ZMod N) ℂ,
      ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) →
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) * η)
    (hηle : η ≤ ((S.card : ℝ) / (N : ℝ)) / 4)
    (hCoset : (S.card : ℝ) ^ 3 / (2 * ((mainSet215 D).card : ℝ))
      ≤ tripleCount218 S S D) :
    ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 4
      ≤ Sub44Propagation.midRepSum44 S := by
  classical
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNposR.ne'
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsne : (S.card : ℝ) ≠ 0 := hsposR.ne'
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) := div_nonneg hsposR.le hNposR.le
  have hMcardpos : 0 < (mainSet215 D).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_mainSet215 D⟩
  have hMne : (((mainSet215 D).card : ℝ)) ≠ 0 := by
    exact_mod_cast hMcardpos.ne'
  set M := mainSet215 D with hMdef
  set out := Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ M) with houtdef
  -- Tail bound: ‖errPart_out‖ ≤ η·|S|².
  have htailnorm : ‖errPart215 S S out‖ ≤ η * (S.card : ℝ) ^ 2 := by
    have hterm : ∀ ψ ∈ out,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * ‖fourierCoeff (ind215 S) ψ‖ ^ 2
          ≤ (((S.card : ℝ) / (N : ℝ)) * η) * ‖fourierCoeff (ind215 S) ψ‖ ^ 2 := by
      intro ψ hψ
      have hψnot : ψ ∉ M := (Finset.mem_filter.mp hψ).2
      have hψ2 : ψ + ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) := by
        intro hmem
        apply hψnot
        rw [hMdef, mainSet215, Finset.mem_filter]
        exact ⟨Finset.mem_univ ψ, hmem⟩
      exact mul_le_mul_of_nonneg_right (hDtail (ψ + ψ) hψ2) (sq_nonneg _)
    have hsumout : (∑ ψ ∈ out, ‖fourierCoeff (ind215 S) ψ‖ ^ 2)
        ≤ (S.card : ℝ) / (N : ℝ) := by
      rw [← sum_norm_sq_coeff_ind215 S]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ψ _ _ => sq_nonneg _)
    calc ‖errPart215 S S out‖
        ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ out, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * ‖fourierCoeff (ind215 S) ψ‖ ^ 2 :=
          norm_errPart215_le S S out
      _ ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ out,
            (((S.card : ℝ) / (N : ℝ)) * η) * ‖fourierCoeff (ind215 S) ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) * η)
            * ∑ ψ ∈ out, ‖fourierCoeff (ind215 S) ψ‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ψ _
          ring
      _ ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) * η)
            * ((S.card : ℝ) / (N : ℝ)) := by
          have hfac : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) * η) := by
            apply mul_nonneg (by positivity)
            exact mul_nonneg hαnn hηnn
          exact mul_le_mul_of_nonneg_left hsumout hfac
      _ = η * (S.card : ℝ) ^ 2 := by
          field_simp
  have htailre : -η * (S.card : ℝ) ^ 2 ≤ (errPart215 S S out).re := by
    have habs := Complex.abs_re_le_norm (errPart215 S S out)
    have h2 := neg_abs_le (errPart215 S S out).re
    linarith [habs, h2, htailnorm]
  -- Real identity: midRep = (|M|/N)·Triple + Re(err_out).
  have hC := pairRel_eq_errPart225 hNodd S D
  rw [errPart215_mainSet215_eq_triple218 hNodd S S D] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.natCast_re, Complex.add_re, Complex.ofReal_re] at hre
  have hmidreal : Sub44Propagation.midRepSum44 S
      = ((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S S D
        + (errPart215 S S out).re := by
    rw [← pairRel_self_eq_midRep225 hNodd S]
    exact hre
  have htriple : ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 2
      ≤ ((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S S D := by
    have hmul : ((M.card : ℝ) / (N : ℝ))
          * ((S.card : ℝ) ^ 3 / (2 * ((M.card : ℝ))))
        ≤ ((M.card : ℝ) / (N : ℝ)) * tripleCount218 S S D :=
      mul_le_mul_of_nonneg_left hCoset (div_nonneg (Nat.cast_nonneg _) hNposR.le)
    refine le_trans ?_ hmul
    have heq : ((M.card : ℝ) / (N : ℝ))
          * ((S.card : ℝ) ^ 3 / (2 * ((M.card : ℝ))))
        = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 2 := by
      field_simp
    exact le_of_eq heq.symm
  have hηbound : η * (S.card : ℝ) ^ 2
      ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hηle (pow_nonneg hsposR.le 2)
    calc η * (S.card : ℝ) ^ 2
        ≤ (((S.card : ℝ) / (N : ℝ)) / 4) * (S.card : ℝ) ^ 2 := hmul
      _ = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 4 := by ring
  linarith [hmidreal, htailre, htriple, hηbound]

/-- **Produced corollary**: `α|S|²/4 ≤ Q₁` and
`|S|²/(68·(Dd kf)⁴) ≤ Q₁` at produced tuples, conditional on the
coset hypothesis `hCosetAll` for all Chang finsets `D`. -/
theorem produced_Q1_ge_of_coset225 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hCosetAll : ∀ D : Finset (AddChar (ZMod N) ℂ),
      ((X''.image f).card : ℝ) ^ 3 / (2 * ((mainSet215 D).card : ℝ))
        ≤ tripleCount218 (X''.image f) (X''.image f) D) :
    ((X''.image f).card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ∑ t ∈ X''.image f,
          ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 1 (fun _ => t) : ℕ) : ℝ) := by
  classical
  have hdens := density_of_produced215 hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hdata
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNposR
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  set S := X''.image f with hSdef
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have h1le2K : (1 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    linarith [hexp1, Real.exp_pos (363 * (kf : ℝ))]
  have hτle : ∀ r : ℕ,
      Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
          (8 * Real.exp (363 * (kf : ℝ))) r ≤ (S.card : ℝ) := by
    intro r
    have h1 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
          (8 * Real.exp (363 * (kf : ℝ))) r
        ≤ Sub57FinalAssembly.tau1Canon S := by
      unfold Sub44Propagation.tau44
      exact div_le_self hτpos.le (one_le_pow₀ h1le2K)
    exact le_trans h1 Sub57FinalAssembly.tau1Canon_le_card
  have hSleN : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  obtain ⟨η, D, hηnn, _hηhalf, _hDdis, hμout, _hmem, hη2le⟩ :=
    exists_eta_D219 hNodd S hSpos (Sub57FinalAssembly.tau1Canon S)
      (8 * Real.exp (363 * (kf : ℝ))) hτpos hKpos hk2 hτle hSleN
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg hsposR.le hNposR.le
  have hDtail : ∀ ψ : AddChar (ZMod N) ℂ,
      ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) →
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) * η := by
    intro ψ hψ
    rw [Sub215FourierPair.norm_fourierCoeff_ind215_eq]
    exact mul_le_mul_of_nonneg_left (hμout ψ hψ) hαnn
  -- η ≤ α/4 from η² ≤ term219(1) ≤ α²/32.
  have hτ1eq : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
        (8 * Real.exp (363 * (kf : ℝ))) 1
      = Sub57FinalAssembly.tau1Canon S := by
    simp [Sub44Propagation.tau44]
  have hgood1le : ((goodPrefixes S
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
          (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ) ≤ (S.card : ℝ) := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
        (8 * Real.exp (363 * (kf : ℝ)))) 1
    simp only [pow_one] at h
    exact_mod_cast h
  have hη2term : η ^ 2
      ≤ (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
          / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2) := by
    have hη2 := hη2le 1 (le_refl 1) (by omega)
    unfold Sub219ModelSq.term219 at hη2
    rw [hτ1eq] at hη2
    have hdenpos : (0 : ℝ) < 16 * (((1 : ℕ) : ℝ) + 1) * (N : ℝ) ^ 2
        * (S.card : ℝ) ^ (1 + 1) := by positivity
    have hnum : (Sub57FinalAssembly.tau1Canon S) ^ 3
          * ((goodPrefixes S
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
                (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
        ≤ (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hgood1le (pow_nonneg hτpos.le 3)
    have hle := le_trans hη2
      ((div_le_div_iff_of_pos_right hdenpos).mpr hnum)
    refine le_trans hle (le_of_eq ?_)
    push_cast
    ring_nf
  have hηle4 : η ≤ ((S.card : ℝ) / (N : ℝ)) / 4 := by
    by_contra hgt
    push Not at hgt
    have hsq : (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have htermle : (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
          / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2)
        ≤ (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 := by
      have hτle2 : Sub57FinalAssembly.tau1Canon S ≤ (S.card : ℝ) :=
        Sub57FinalAssembly.tau1Canon_le_card
      have hnum : (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
          ≤ (S.card : ℝ) ^ 4 := by
        calc (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
            ≤ (S.card : ℝ) ^ 3 * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hτpos.le hτle2 3) hsposR.le
          _ = (S.card : ℝ) ^ 4 := by ring
      have hdenpos : (0 : ℝ) < 32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2 := by positivity
      calc (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
            / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2)
          ≤ (S.card : ℝ) ^ 4 / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2) :=
            (div_le_div_iff_of_pos_right hdenpos).mpr hnum
        _ = (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 / 2 := by
            field_simp
            ring
        _ ≤ (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 := by
            have hnn : (0 : ℝ) ≤ (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 := by positivity
            linarith [hnn]
    linarith [hη2term, htermle, hsq]
  have hmid := midRep_ge_of_coset225 hNodd hSpos hηnn hDtail hηle4 (hCosetAll D)
  have hQ1 := Q1_ge_midRep225 hNodd S
  have hαge : (1 : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (S.card : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNposR]
    exact hdens
  have hfinal : (S.card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hαge
      (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 / 4)
    have heq : (1 : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) * ((S.card : ℝ) ^ 2 / 4)
        = (S.card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4) := by
      field_simp
      ring
    rw [heq] at hmul
    calc (S.card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ ((S.card : ℝ) / (N : ℝ)) * ((S.card : ℝ) ^ 2 / 4) := hmul
      _ = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 4 := by ring
  linarith [hmid, hQ1, hfinal]

/-! ## §3. Task B: clique-count reduction at general `r` -/

/-- Pair indicator over `S` for a level-`r` fibre. -/
theorem pair_indicator_S225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (y : Fin r → ZMod N) :
    ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
      = ∑ a ∈ S, ∑ b ∈ S,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℝ) else 0) := by
  classical
  have hnat := pairEnergy38_eq_sum_indicator223 S r y
  have hcast : ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
      = ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y,
          ∑ b ∈ Sub38ExtensionEnergy.extSet38 S r y,
            (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0) := by
    rw [hnat]
    push_cast
    rfl
  rw [hcast]
  set E := Sub38ExtensionEnergy.extSet38 S r y with hEdef
  have hsub : E ⊆ S := Sub38ExtensionEnergy.extSet38_subset S r y
  have hinter : S ∩ E = E := Finset.inter_eq_right.mpr hsub
  have hinner : ∀ a ∈ S,
      (∑ b ∈ S, (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
          then (1 : ℝ) else 0))
        = if a ∈ E then (∑ b ∈ E,
            (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)) else 0 := by
    intro a _
    by_cases haE : a ∈ E
    · rw [ite_eq_left haE]
      have hterm : ∀ b ∈ S,
          (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℝ) else 0)
            = if b ∈ E then
                (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)
              else 0 := by
        intro b _
        by_cases hbE : b ∈ E <;> by_cases hab : a + b ∈ Sub38ExtensionEnergy.twoS38 S <;>
          simp [haE, hbE, hab]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, hinter]
    · rw [ite_eq_right haE]
      apply Finset.sum_eq_zero
      intro b _
      simp [haE]
  calc (∑ a ∈ E, ∑ b ∈ E,
          (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0))
      = ∑ a ∈ S ∩ E, (∑ b ∈ E,
          (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)) := by
        rw [hinter]
    _ = ∑ a ∈ S, (if a ∈ E then (∑ b ∈ E,
          (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)) else 0) := by
        rw [Finset.sum_ite_mem S E
          (fun a => ∑ b ∈ E,
            (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0))]
    _ = ∑ a ∈ S, ∑ b ∈ S,
          (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun a ha => (hinner a ha).symm)

/-- `Σ_{good_r}pair = Σ_{(a,b):a+b∈2S} #{y∈good_r : a,b∈E_y}`. -/
theorem sum_pair_good_eq225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ : ℕ → ℝ) (r : ℕ) :
    (∑ y ∈ goodPrefixes S τ r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ))
      = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((goodPrefixes S τ r).filter
            (fun y => p.1 ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ p.2 ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ) := by
  classical
  have hinner : ∀ a ∈ S, ∀ b ∈ S,
      (∑ y ∈ goodPrefixes S τ r,
        (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
          then (1 : ℝ) else 0))
        = if a + b ∈ Sub38ExtensionEnergy.twoS38 S
          then (((goodPrefixes S τ r).filter
              (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ)
          else 0 := by
    intro a _ b _
    by_cases hab : a + b ∈ Sub38ExtensionEnergy.twoS38 S
    · rw [ite_eq_left hab]
      have hsumcard : (∑ y ∈ goodPrefixes S τ r,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℝ) else 0))
          = (((goodPrefixes S τ r).filter
              (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hsumcard]
      congr 2
      ext y
      simp only [Finset.mem_filter, hab, and_true]
    · rw [ite_eq_right hab]
      apply Finset.sum_eq_zero
      intro y _
      rw [ite_eq_right (fun h => hab h.2.2)]
  calc (∑ y ∈ goodPrefixes S τ r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ))
      = ∑ y ∈ goodPrefixes S τ r, ∑ a ∈ S, ∑ b ∈ S,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun y _ => pair_indicator_S225 S r y)
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ y ∈ goodPrefixes S τ r,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ a ∈ S, ∑ b ∈ S,
          (if a + b ∈ Sub38ExtensionEnergy.twoS38 S
            then (((goodPrefixes S τ r).filter
              (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ)
            else 0) :=
        Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))
    _ = ∑ p ∈ S ×ˢ S,
          (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
            then (((goodPrefixes S τ r).filter
              (fun y => p.1 ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ p.2 ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ)
            else 0) := by
        rw [Finset.sum_product]
    _ = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((goodPrefixes S τ r).filter
            (fun y => p.1 ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ p.2 ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ) :=
        (Finset.sum_filter _ _).symm

/-- `T_{a,b} = E_a ∩ E_b` (level-1 fibres). -/
noncomputable def Tfin225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a b : ZMod N) :
    Finset (ZMod N) :=
  Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
    ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)

theorem mem_Tfin225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a b x : ZMod N) :
    x ∈ Tfin225 S a b
      ↔ x ∈ S ∧ a + x ∈ Sub38ExtensionEnergy.twoS38 S
        ∧ b + x ∈ Sub38ExtensionEnergy.twoS38 S := by
  classical
  rw [Tfin225, Finset.mem_inter, mem_Efib223, mem_Efib223]
  constructor
  · rintro ⟨⟨hxS, h1⟩, ⟨-, h2⟩⟩
    exact ⟨hxS, h1, h2⟩
  · rintro ⟨hxS, h1, h2⟩
    exact ⟨⟨hxS, h1⟩, ⟨hxS, h2⟩⟩

/-- **Markov bound for `N_r(T_{a,b})`** (`r ≥ 1`):
`#{y∈good_r : a,b∈E_y} ≥ (Σ_{t∈T_{a,b}}|E_t| − τ(r)|T_{a,b}|^r)/|S|`. -/
theorem Nr_ge225 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) (a b : ZMod N) (haS : a ∈ S) (hbS : b ∈ S) :
    ((∑ t ∈ Tfin225 S a b,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      - Sub44Propagation.tau44 τ₁ K r
        * ((Tfin225 S a b).card : ℝ) ^ r) / (S.card : ℝ)
      ≤ (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).filter
          (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
            ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ) := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K (s + 1) :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos (s + 1)).le
  set GT := goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1) with hGTdef
  set P1 := GT.filter (fun y => ∀ j, y j ∈ Tfin225 S a b) with hP1def
  set G1 := (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1)).filter
    (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S (s + 1) y
      ∧ b ∈ Sub38ExtensionEnergy.extSet38 S (s + 1) y) with hG1def
  have hgood : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1)
      = GT.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) := by
    rw [goodPrefixes_succ]
    congr 1
  have hG1eq : G1 = P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
      ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) := by
    ext y
    simp only [hG1def, hP1def, hgood, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyGT, hτle⟩, haE, hbE⟩
      have hyS : ∀ i, y i ∈ S :=
        (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hyGT).1
      rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at haE hbE
      refine ⟨⟨hyGT, fun j => ?_⟩, hτle⟩
      rw [mem_Tfin225]
      exact ⟨hyS j, by rw [add_comm]; exact haE.2 j, by rw [add_comm]; exact hbE.2 j⟩
    · rintro ⟨⟨hyGT, hyT⟩, hτle⟩
      have hyS : ∀ i, y i ∈ S :=
        (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hyGT).1
      refine ⟨⟨hyGT, hτle⟩, ?_, ?_⟩
      · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
        refine ⟨haS, fun j => ?_⟩
        have hj := (mem_Tfin225 S a b (y j)).mp (hyT j)
        rw [add_comm]
        exact hj.2.1
      · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
        refine ⟨hbS, fun j => ?_⟩
        have hj := (mem_Tfin225 S a b (y j)).mp (hyT j)
        rw [add_comm]
        exact hj.2.2
  have hSumP1ge : (∑ t ∈ Tfin225 S a b,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ ∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
    have himage : (∑ t ∈ Tfin225 S a b,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        = ∑ z ∈ (Tfin225 S a b).image (fun t => (fun _ : Fin (s + 1) => t)),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) z).card : ℝ) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro t _
        rw [extSet38_const223 S s t]
      · intro x _ y _ hxy
        have h0 := congrFun hxy (0 : Fin (s + 1))
        simpa using h0
    rw [himage]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hz
      rw [hP1def, Finset.mem_filter]
      have htS : t ∈ S :=
        (mem_Tfin225 S a b t).mp htT |>.1
      refine ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
        (fun _ => htS) (fun i j _ => ⟨t, htS, rfl⟩), fun _ => htT⟩
    · intro y _ _
      exact Nat.cast_nonneg _
  have hP1card : (P1.card : ℝ) ≤ ((Tfin225 S a b).card : ℝ) ^ (s + 1) := by
    have hsub : P1 ⊆ Fintype.piFinset (fun _ => Tfin225 S a b) := by
      intro y hy
      rw [hP1def, Finset.mem_filter] at hy
      rw [Fintype.mem_piFinset]
      exact hy.2
    have hle := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hle
    have hprod : ∏ _i : Fin (s + 1), (Tfin225 S a b).card = (Tfin225 S a b).card ^ (s + 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod] at hle
    exact_mod_cast hle
  have hsplit := Finset.sum_filter_add_sum_filter_not P1
    (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
      ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
    (fun y => ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
  rw [← hG1eq] at hsplit
  have hgoodle : (∑ y ∈ G1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * (G1.card : ℝ) := by
    calc (∑ y ∈ G1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
        ≤ ∑ _y ∈ G1, (S.card : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact_mod_cast Finset.card_le_card
            (Sub38ExtensionEnergy.extSet38_subset S (s + 1) y)
      _ = (S.card : ℝ) * (G1.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbadle : (∑ y ∈ P1.filter
        (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ Sub44Propagation.tau44 τ₁ K (s + 1)
        * ((Tfin225 S a b).card : ℝ) ^ (s + 1) := by
    calc (∑ y ∈ P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
        ≤ ∑ _y ∈ P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            Sub44Propagation.tau44 τ₁ K (s + 1) := by
          apply Finset.sum_le_sum
          intro y hy
          exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2)
      _ = ((P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))).card : ℝ)
            * Sub44Propagation.tau44 τ₁ K (s + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Tfin225 S a b).card : ℝ) ^ (s + 1)
            * Sub44Propagation.tau44 τ₁ K (s + 1) := by
          apply mul_le_mul_of_nonneg_right _ hτnn
          refine le_trans (by exact_mod_cast Finset.card_filter_le P1 _) hP1card
      _ = Sub44Propagation.tau44 τ₁ K (s + 1)
            * ((Tfin225 S a b).card : ℝ) ^ (s + 1) := by ring
  rw [div_le_iff₀ hsposR]
  have hSumle : (∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * (G1.card : ℝ)
        + Sub44Propagation.tau44 τ₁ K (s + 1)
          * ((Tfin225 S a b).card : ℝ) ^ (s + 1) := by
    linarith [hsplit, hgoodle, hbadle]
  linarith [hSumP1ge, hSumle]

/-- `Q₂ := Σ_{t∈S}|E_t|·pair(E_t)`. -/
noncomputable def Q2225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : ℝ :=
  ∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
    * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)

/-- `Σ_{(a,b):a+b∈2S}Σ_{t∈T_{a,b}}|E_t| = Q₂`. -/
theorem sum_T_eq_Q2225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ∑ t ∈ Tfin225 S p.1 p.2,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = Q2225 S := by
  classical
  have hTsub : ∀ a b : ZMod N, Tfin225 S a b ⊆ S := by
    intro a b
    intro x hx
    exact (mem_Tfin225 S a b x).mp hx |>.1
  have hext : ∀ a b : ZMod N,
      (∑ t ∈ Tfin225 S a b,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        = ∑ t ∈ S, (if t ∈ Tfin225 S a b
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
    intro a b
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hTsub a b)]
  calc (∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ∑ t ∈ Tfin225 S p.1 p.2,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ∑ a ∈ S, ∑ b ∈ S, ∑ t ∈ S,
          (if (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b)
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [hext a b]
        by_cases hab : a + b ∈ Sub38ExtensionEnergy.twoS38 S
        · rw [ite_eq_left hab]
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : t ∈ Tfin225 S a b <;> simp [hab, ht]
        · rw [ite_eq_right hab]
          symm
          apply Finset.sum_eq_zero
          intro t _
          rw [ite_eq_right (fun h => hab h.1)]
    _ = ∑ a ∈ S, ∑ t ∈ S, ∑ b ∈ S,
          (if (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b)
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ t ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b)
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ t ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro t htS
        apply Finset.sum_congr rfl
        intro a haS
        apply Finset.sum_congr rfl
        intro b hbS
        have hiff : (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b)
            ↔ (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S) := by
          simp only [mem_Tfin225, mem_Efib223]
          constructor
          · rintro ⟨hab, htS2, hta, htb⟩
            exact ⟨⟨haS, by rwa [add_comm] at hta⟩,
              ⟨hbS, by rwa [add_comm] at htb⟩, hab⟩
          · rintro ⟨⟨-, hta⟩, ⟨-, htb⟩, hab⟩
            exact ⟨hab, htS, by rwa [add_comm] at hta, by rwa [add_comm] at htb⟩
        by_cases hcond : a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
        · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h))]
    _ = Q2225 S := by
        unfold Q2225
        apply Finset.sum_congr rfl
        intro t _
        rw [pair_indicator_S225 S 1 (fun _ => t), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hcond : a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
            ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
            ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S <;>
          simp [hcond, mul_ite, mul_zero, mul_one]

/-- **Task B reduction**: `Σ_{good_r}pair ≥ (Q₂ − τ(r)·midRep·|S|^r)/|S|`
(odd `N`, `r ≥ 1`). -/
theorem sum_pair_good_ge_Q2225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) :
    (Q2225 S - Sub44Propagation.tau44 τ₁ K r
        * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) / (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hcardpairs : (((S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      = Sub44Propagation.midRepSum44 S := by
    have hc : (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
        = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
      rw [pairEnergy_zero_eq_card_pairs223]
    rw [hc]
    exact (Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
      (y := (0 : Fin 0 → ZMod N))).symm
  have hTle : ∀ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ((Tfin225 S p.1 p.2).card : ℝ) ^ r ≤ (S.card : ℝ) ^ r := by
    intro p _
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have hsub : Tfin225 S p.1 p.2 ⊆ S := by
      intro x hx
      exact (mem_Tfin225 S p.1 p.2 x).mp hx |>.1
    exact_mod_cast Finset.card_le_card hsub
  have hsumTle : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Tfin225 S p.1 p.2).card : ℝ) ^ r)
      ≤ Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r := by
    calc (∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((Tfin225 S p.1 p.2).card : ℝ) ^ r)
        ≤ ∑ _p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            (S.card : ℝ) ^ r :=
          Finset.sum_le_sum hTle
      _ = Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardpairs]
  rw [sum_pair_good_eq225 S (Sub44Propagation.tau44 τ₁ K) r]
  have hper : ∀ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ((∑ t ∈ Tfin225 S p.1 p.2,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        - Sub44Propagation.tau44 τ₁ K r
          * ((Tfin225 S p.1 p.2).card : ℝ) ^ r) / (S.card : ℝ)
        ≤ (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).filter
            (fun y => p.1 ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ p.2 ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Nr_ge225 hSpos hτ₁pos hKpos r hr p.1 p.2 hp1 hp2
  have hsumge := Finset.sum_le_sum hper
  rw [← Finset.sum_div] at hsumge
  have hnum : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((∑ t ∈ Tfin225 S p.1 p.2,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
          - Sub44Propagation.tau44 τ₁ K r
            * ((Tfin225 S p.1 p.2).card : ℝ) ^ r))
      = Q2225 S - Sub44Propagation.tau44 τ₁ K r
          * ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2).card : ℝ) ^ r := by
    rw [Finset.sum_sub_distrib, sum_T_eq_Q2225, Finset.mul_sum]
  rw [hnum] at hsumge
  have hτle : Sub44Propagation.tau44 τ₁ K r
        * ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((Tfin225 S p.1 p.2).card : ℝ) ^ r
      ≤ Sub44Propagation.tau44 τ₁ K r
        * (Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) :=
    mul_le_mul_of_nonneg_left hsumTle hτnn
  refine le_trans ?_ hsumge
  apply (div_le_div_iff_of_pos_right hsposR).mpr
  linarith [hτle]

/-- `Q₂ ≥ R₂` (pair `≥ |E|` fibrewise). -/
theorem Q2225_ge_R2225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    R2224 S ≤ Q2225 S := by
  unfold R2224 Q2225
  apply Finset.sum_le_sum
  intro t _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S 1 (fun _ => t))
    (Nat.cast_nonneg _)

/-- **Conditional level-`r` bound from `Q₂`** (exact remaining
inequality at general `r`): if
`τ(r)·|S|^r·midRep + α·τ(r)·#good_r·|S|²/8 ≤ Q₂` then
`(1/8)α·τ(r)·#good_r ≤ Σ_{good_r}pair/|E|`. -/
theorem avgPairEighth_level_of_Q2_ge225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hQ2 : Sub44Propagation.tau44 τ₁ K r * (S.card : ℝ) ^ r
          * Sub44Propagation.midRepSum44 S
        + (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
        ≤ Q2225 S) :
    (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hred := sum_pair_good_ge_Q2225 hNodd hSpos hτ₁pos hKpos r hr
  have hW := sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K) (r := r)
    (M := (S.card : ℝ)) hsposR (fun y _ =>
      by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y))
  have hstep : (Q2225 S - Sub44Propagation.tau44 τ₁ K r
        * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
        / (S.card : ℝ) ^ 2
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hdiv : (Q2225 S - Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
          / (S.card : ℝ) ^ 2
        = ((Q2225 S - Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
          / (S.card : ℝ)) / (S.card : ℝ) := by
      rw [div_div, ← pow_two]
    rw [hdiv]
    exact le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hred) hW
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (pow_pos hsposR 2)]
  linarith [hQ2]

end Erdos787Analytic.Sub225Q1Clique

#print axioms Erdos787Analytic.Sub225Q1Clique.Q1_ge_midRep225
#print axioms Erdos787Analytic.Sub225Q1Clique.pairRel_self_eq_midRep225
#print axioms Erdos787Analytic.Sub225Q1Clique.errPart_split_zero225
#print axioms Erdos787Analytic.Sub225Q1Clique.pairRel_eq_errPart225
#print axioms Erdos787Analytic.Sub225Q1Clique.midRep_ge_of_coset225
#print axioms Erdos787Analytic.Sub225Q1Clique.produced_Q1_ge_of_coset225
#print axioms Erdos787Analytic.Sub225Q1Clique.pair_indicator_S225
#print axioms Erdos787Analytic.Sub225Q1Clique.sum_pair_good_eq225
#print axioms Erdos787Analytic.Sub225Q1Clique.Nr_ge225
#print axioms Erdos787Analytic.Sub225Q1Clique.sum_T_eq_Q2225
#print axioms Erdos787Analytic.Sub225Q1Clique.sum_pair_good_ge_Q2225
#print axioms Erdos787Analytic.Sub225Q1Clique.Q2225_ge_R2225
#print axioms Erdos787Analytic.Sub225Q1Clique.avgPairEighth_level_of_Q2_ge225
