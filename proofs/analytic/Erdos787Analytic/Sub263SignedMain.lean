import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub220TripleTau
import Erdos787Analytic.Sub223AvgPairEighth
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub231WeakFibre

/-!
# Sub257 (scratch): the open `SignedMain` remainder after `TailGain219`

Scratch only: `C:\Temp\opencode\sub257_signedmain.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. Verify with
`lake env lean C:\Temp\opencode\sub257_signedmain.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What is proved here

* (§1) Level-restricted forms. `SignedMainInput257` is `SignedMain216`
  (Sub216 §4) restricted to the levels actually consumed downstream,
  `1 ≤ r < kf`, at a general `D`; `PartLower257` is the weaker
  triple form `Part216 ≥ (3/8)·α·τ(r)·#good_r` at those levels.
  `SignedMain216 ⇒ SignedMainInput257 ⇒ PartLower257` (the second
  arrow uses Sub216 `alpha_tau_card_le_main0216` and only weakens
  `3/4` to `3/8`; the constant `3/8 = 1/8 + 1/4` is exactly
  target (`αK ≥ 8`, Sub220) + tail (`TailGain`, Sub216/217)).
* (§2) Sufficiency at a level and at produced tuples:
  `PartLower257` at level `r` + `tailCS216 ≤ (1/4)·α·τ(r)·#good_r`
  + `αK ≥ 8` + Chang `hDtail` imply the weak level bound
  (`avgPairWeak_level_of_partLower257`, via Sub216
  `avgPair_level_of_rem216`), and at produced tuples the single
  hypothesis `SignedMainInput257` at the `D219` supplied by Sub219
  `tailGain217_at_produced219` implies `AvgPairWeak231`
  (`avgPairWeak231_of_signedMainInput257_at_produced`, existential
  form over all admissible `D`).
* (§3) Mechanism (i) is insufficient, in the exact sense proved:
  hp1 at level 0 (`|S|²/(8exp(363kf)) ≤ midRepSum44 S`, the
  conclusion of `hp1_prod209_of_TraceAlt244` modulo `TraceAlt242`)
  implies only the level-0, `T = S`, all-characters signed bound
  `Re(err215 S S) ≥ |S|²/(8exp(363kf)) - α|S|² ≥ -α|S|²`
  (`re_err215_self_ge_of_hp1_257`) — essentially a full
  cancellation of the main term at `r = 0` (under `αK ≥ 8` the
  subtracted coefficient `α - 1/(8exp)` lies in `[7α/8, α]`), not
  the `-1/4` bound over `M_D` at `1 ≤ r` weighted by
  `1/|E_y|` over `good_r`.
* (§4) Mechanism (ii): the univ^r autocorrelation identity
  (Sub223 `sum_pair_univ_eq_sum_BA223`, re-exported) is an
  *unweighted* sum over `univ^r`; over `good_r ⊆ univ^r` it gives
  only the upper bound `sum_pair_good_le_sum_univ257`, i.e. the
  wrong direction for a lower bound on `Σ_{good} pair/|E_y|`.
  (Bad-fibre subtraction from the univ^r total loses `≈1/α`:
  Sub223 §3 numerics.)
* (§5) Budget at produced tuples: `8 ≤ αK`, the density floor
  `1/(544·(Dd kf)^4) ≤ α`, and `log(2N/|S|) ≤ 1000·log kf + 3000`
  (`budget_at_produced257`, from Sub215 `density_of_produced215`
  weakened `17 → 544`, Sub216 `eight_le_alpha_mul_K216`, and
  Sub230 `density34_min230`/`log_two_mul_div_le230`).

## What is NOT proved

`SignedMainInput257` (equivalently `PartLower257`) at `D = D219`
from hp1/`TraceAlt242` or from univ^r orthogonality. That is the
exact remaining input; see `sub257_signedmain.md`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub220TripleTau
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub231WeakFibre
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub263SignedMain

set_option maxRecDepth 8192

/-! ## §1. Level-restricted signed main input and its Part form -/

/-- **Level-restricted signed main input** (`SignedMainInput257`):
`SignedMain216` (Sub216 §4: `∀ r ≥ 1, -(1/4)·α·τ(r)·#good_r ≤
Re(errSumPart_{M_D∖{0}})`) restricted to `1 ≤ r < kf`, the levels
consumed by `AvgPairWeak231` (Sub231) / `Rem216` (Sub216). -/
def SignedMainInput257 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    -((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re

/-- **Minimal Part form** (`PartLower257`): `Part216 ≥ (3/8)·α·τ(r)·#good_r`
at levels `1 ≤ r < kf`. The constant `3/8 = 1/8 + 1/4` is the sum of
the target bound `2τ(r+1)#good ≤ (1/8)ατ(r)#good` (from `αK ≥ 8`)
and the tail bound `TailGain ≤ (1/4)ατ(r)#good`; it is weaker than
`TripleTau218`'s `3/4` (Sub218) and implied by `SignedMainInput257`. -/
def PartLower257 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (3 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ part216 S τ₁ K r D

theorem signedMainInput257_of_signedMain216 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {D : Finset (AddChar (ZMod N) ℂ)}
    (h : SignedMain216 S τ₁ K D) :
    SignedMainInput257 (kf := kf) S τ₁ K D :=
  fun r hr1 _ => h r hr1

/-- **`SignedMainInput257 ⇒ PartLower257`**: `Part216`
(Sub216 §2: `Σα|E_y| + Re(main_{M_D∖{0}})`) is `≥ ατ(r)#good -
(1/4)ατ(r)#good = (3/4)ατ(r)#good ≥ (3/8)ατ(r)#good`, using
`alpha_tau_card_le_main0216` for `Σα|E_y| ≥ ατ(r)#good`. -/
theorem partLower257_of_signedMainInput257 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {D : Finset (AddChar (ZMod N) ℂ)}
    (hIn : SignedMainInput257 (kf := kf) S τ₁ K D) :
    PartLower257 (kf := kf) S τ₁ K D := by
  intro r hr1 hrkf
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hXnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg hαnn
      (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le) (Nat.cast_nonneg _)
  have hmain := alpha_tau_card_le_main0216 S τ₁ K hr1
  have hB := hIn r hr1 hrkf
  unfold part216
  linarith [hmain, hB, hXnn]

/-! ## §2. Sufficiency: PartLower + TailGain ⇒ AvgPairWeak231 level -/

/-- **Weak level bound from `PartLower257` + tail gain** at level `r`
(`1 ≤ r`), under `αK ≥ 8` and Chang `hDtail`: via `Rem216` at level
`r` (Sub216 `avgPair_level_of_rem216`), with
`2τ(r+1)#good ≤ (1/8)ατ(r)#good` (Sub220
`two_tau_succ_le_eighth220`) and `tail216 ≤ tailCS216 ≤ (1/4)·…`. -/
theorem avgPairWeak_level_of_partLower257 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {r : ℕ} (hr1 : 1 ≤ r) (D : Finset (AddChar (ZMod N) ℂ))
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2)
    (hαK8 : (8 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hPart : (3 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ part216 S τ₁ K r D)
    (hTail : tailCS216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  have htarget := two_tau_succ_le_eighth220 hτ₁pos hKpos hr1 hαK8
  have htail216le : tail216 S τ₁ K r D ≤ tailCS216 S τ₁ K r D := by
    unfold tail216
    exact min_le_left _ _
  exact avgPair_level_of_rem216 hNodd hSpos hτ₁pos hKpos hr1 D hDtail
    (by linarith [htarget, hPart, le_trans htail216le hTail])

/-- **Produced tuples, minimal input**: if at every admissible `D`
(Chang tail `≤ α/2` outside `closure(D)` and `TailGain217` at levels
`1 ≤ r < kf`) the Part lower bound `PartLower257` holds, then
`AvgPairWeak231` holds at the produced tuple
`S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`.
Instantiated at the single `D219` from Sub219
`tailGain217_at_produced219`; `αK ≥ 8` is proved in-tree
(Sub216 `eight_le_alpha_mul_K216`). -/
theorem avgPairWeak231_of_partLower257_at_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hInput : ∀ D : Finset (AddChar (ZMod N) ℂ),
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D →
      PartLower257 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D) :
    AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨_η, D, _hηnn, _hηle, _hDdis, _hDtailη, hDtail, _hSumSq, hTailGain⟩ :=
    tailGain217_at_produced219 hprod
  have hPart := hInput D hDtail hTailGain
  intro r hr1 hrkf
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact avgPairWeak_level_of_partLower257 hNodd hSpos hτpos hKpos hr1 D
    hDtail hαK8 (hPart r hr1 hrkf) (hTailGain r hr1 hrkf)

/-- **Produced tuples, signed-main input**: `SignedMainInput257` at
every admissible `D` (as in `avgPairWeak231_of_partLower257_at_produced`)
implies `PartLower257` (§1), hence `AvgPairWeak231` at the produced
tuple with `D = D219` from Sub219. Quoted hypothesis at that `D`:
for all `1 ≤ r < kf`,
`-((1/4)·α·τ(r)·#good_r) ≤ Re(errSumPart_{M_{D219}∖{0}})`. -/
theorem avgPairWeak231_of_signedMainInput257_at_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hInput : ∀ D : Finset (AddChar (ZMod N) ℂ),
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D →
      SignedMainInput257 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D) :
    AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  apply avgPairWeak231_of_partLower257_at_produced hprod
  intro D hDtail hTailGain
  -- positivity of τ₁ at the produced tuple, for §1's conversion
  have hkpos : 0 < kf := by
    have hk2 := (hk88_of_threshold215 hprod.1).2
    omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  exact partLower257_of_signedMainInput257 hτpos hKpos
    (hInput D hDtail hTailGain)

/-! ## §3. Mechanism (i): hp1 controls only level 0, with 7/8 loss -/

/-- **hp1 ⇒ level-0 signed bound (only)**. From hp1
`|S|²/(8·exp(363·kf)) ≤ midRepSum44 S` (odd `N`): the level-0
signed Fourier error of `pair_S(S)` satisfies
`Re(err215 S S) ≥ |S|²/(8·exp(363·kf)) - α·|S|² ≥ -α·|S|²`.
This is the *entire* signed content of hp1: one fibre (`T = S`),
all characters, at `r = 0`, cancelling essentially the whole main
term (under the produced margin `αK ≥ 8`, `K = 8·exp(363·kf)`,
the subtracted coefficient `α - 1/(8·exp)` lies in `[7α/8, α]`,
since `αK ≥ 8` gives `1/(8·exp) ≤ α/8`). It does not give the
`-(1/4)·α·τ(r)·#good_r` bound over `M_D` at `1 ≤ r` in
`SignedMainInput257` (different scale `τ(r) ≪ |S|`, weighted
average over `good_r`, restricted character set). -/
theorem re_err215_self_ge_of_hp1_257 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {kf : ℕ}
    (hhp1 : (S.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 S) :
    (S.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
        - ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2
      ≤ (err215 S S).re
    ∧ -(((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2) ≤ (err215 S S).re := by
  have hexppos : (0 : ℝ) < Real.exp (363 * (kf : ℝ)) := Real.exp_pos _
  -- level-0 pair count = midRepSum44
  have hnat : pairRel215 S S
      = Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) := by
    calc pairRel215 S S = pairRel215 S (Sub38ExtensionEnergy.extSet38 S 0
          (0 : Fin 0 → ZMod N)) := by
          rw [Sub38ExtensionEnergy.extSet38_zero]
      _ = Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) :=
          pairRel215_eq_pairEnergy38 S 0 _
  have hmid := Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
    (S := S) (y := (0 : Fin 0 → ZMod N))
  have hpairReal : ((pairRel215 S S : ℕ) : ℝ) = Sub44Propagation.midRepSum44 S := by
    have hc : ((pairRel215 S S : ℕ) : ℝ)
        = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
      rw [hnat]
    rw [hc, ← hmid]
  have hreal := pairRel215_real hNodd S S
  rw [hpairReal] at hreal
  have hnn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ))) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
      (mul_nonneg (by norm_num) hexppos.le)
  constructor <;> linarith [hreal, hhp1, hnn]

/-! ## §4. Mechanism (ii): univ^r orthogonality is the wrong direction -/

/-- Sub223's univ^r autocorrelation identity (re-export):
`Σ_{y∈univ^r} pair(E_y) = Σ_d B(d)·A(d)^r`. -/
theorem sum_pair_univ_eq_sum_BA257 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) :
    ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        Sub38ExtensionEnergy.pairEnergy38 S r y
      = ∑ d : ZMod N, B223 S d * A223 S d ^ r :=
  sum_pair_univ_eq_sum_BA223 hNodd S r

/-- Over `good_r ⊆ univ^r` the univ identity gives only an *upper*
bound on the unweighted pair sum — the wrong direction for
`Σ_{good} pair/|E_y| ≥ 2τ(r+1)#good`. (The passage univ → good by
bad-fibre subtraction is the lossy step analysed in Sub223 §3.) -/
theorem sum_pair_good_le_sum_univ257 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ : ℕ → ℝ) (r : ℕ) :
    (∑ y ∈ goodPrefixes S τ r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ))
      ≤ ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _y _ _ => Nat.cast_nonneg _)

/-! ## §5. Budget at produced tuples -/

/-- **Budget at produced tuples**: `8 ≤ αK` (Sub216), density floor
`1/(544·(Dd kf)^4) ≤ α` (weakening Sub215's `1/(17·(Dd kf)^4)`),
and `log(2N/|S|) ≤ 1000·log kf + 3000` with `0 ≤ log(2N/|S|)`
(Sub230 §4, from the `34·Mdbl⁴ = 544·Dd⁴` floor). In particular
`log(1/α) ≤ log(2/α) ≤ 1000·log kf + 3000`, against the `363·kf`
exponent budget in `K = 8·exp(363·kf)`: the `αK ≥ 8` margin used
in §2 is exactly this comparison (`log(17·Dd⁴) ≤ 363·kf` inside
Sub216 `eight_le_alpha_mul_K216`). No hp1/TraceAlt input is used
for the budget. -/
theorem budget_at_produced257 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (8 : ℝ) ≤ (((X''.image f).card : ℝ) / (N : ℝ))
        * (8 * Real.exp (363 * (kf : ℝ)))
      ∧ 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ ((X''.image f).card : ℝ) / (N : ℝ)
      ∧ 0 ≤ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
      ∧ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
        ≤ 1000 * Real.log (kf : ℝ) + 3000 := by
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hdens17 := density_of_produced215 hprod
  have h544 : 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ((X''.image f).card : ℝ) / (N : ℝ) := by
    have hle : 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
      apply one_div_le_one_div_of_le
        (show (0 : ℝ) < 17 * (Sub69MdblBound.Dd kf) ^ 4 by positivity)
      have hnn : (0 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := by positivity
      linarith [hnn]
    have h17 : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ ((X''.image f).card : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      calc 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) * (N : ℝ)
          ≤ ((X''.image f).card : ℝ) := hdens17
        _ = ((X''.image f).card : ℝ) := rfl
    exact le_trans hle h17
  -- log budget via Sub230's 34·Mdbl⁴ density at the produced tuple
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hdens34 := density34_min230 hk2 hXpne hhalf hf hNbound
  obtain ⟨hlognn, hlogle⟩ := log_two_mul_div_le230 hk2 hdens34
  exact ⟨hαK8, h544, hlognn, hlogle⟩

end Erdos787Analytic.Sub263SignedMain

#print axioms Erdos787Analytic.Sub263SignedMain.partLower257_of_signedMainInput257
#print axioms Erdos787Analytic.Sub263SignedMain.avgPairWeak_level_of_partLower257
#print axioms Erdos787Analytic.Sub263SignedMain.avgPairWeak231_of_partLower257_at_produced
#print axioms Erdos787Analytic.Sub263SignedMain.avgPairWeak231_of_signedMainInput257_at_produced
#print axioms Erdos787Analytic.Sub263SignedMain.re_err215_self_ge_of_hp1_257
#print axioms Erdos787Analytic.Sub263SignedMain.sum_pair_good_le_sum_univ257
#print axioms Erdos787Analytic.Sub263SignedMain.budget_at_produced257
