import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub407WeightedSub
import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub227ProducedScale

/-!
# Sub413 (scratch): `WeightedAt` at levels `r ≥ 2` via the diagonal bound,
the `r = 1` reduction, and the scale obstruction

Scratch only: `C:\Temp\opencode\sub413_weightedrge2.lean`. No edits to
`proofs/`, `verify_all.py`, `README`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub413_weightedrge2.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

Notation: `F = 8 * exp (363 * kf)`, `τ₁ = tau1Canon S`,
`S = X''.image f`, `G = goodPrefixes S (tau44 τ₁ F) r`,
`e_y = pairEnergy38 S r y`, `E_y = extSet38 S r y`.
`tau44 τ₁ K r = τ₁ / (2K)^(r-1)` (TuranConflict:14059-14060), and for
`1 ≤ r`, `2 * tau44 τ₁ K (r+1) = tau44 τ₁ K r / K`
(`Sub407WeightedSub.two_mul_tau44_succ407`), so the `WeightedAt`
left side (Sub366Bridge:145-151) is `τ(r) * |G| / F`.

## What is proved

1. **Diagonal sum** (`sum_ratio_ge_card413`): for `y ∈ G`,
   `|E_y| ≥ τ(r) > 0` (`tau44_le_card_extSet38_of_mem_goodPrefixes`,
   TuranConflict:14173; `tau44_pos`), and `|E_y| ≤ e_y` (diagonal,
   `Sub407WeightedSub.card_le_pairEnergy407`), hence `e_y/|E_y| ≥ 1`
   and `Σ_{y∈G} e_y/|E_y| ≥ |G|`.  Ratio `≥ 1` is best possible
   pointwise: at `S = {0,1,3}` in `ZMod 7`, `r = 0`, `|E| = e = 3`
   (`not_ratio_ge_two413`, `not_e_ge_two_sq413`).

2. **`r ≥ 2` modulo exactly `τ₁ ≤ 2F²`**
   (`weightedAt_rge2_413_core`, `weightedAt_rge2_413`): if
   `τ₁ ≤ 2F²` then `τ(r) = τ₁/(2F)^(r-1) ≤ F` for `r ≥ 2`
   (`tau44_le_of_tau1_le_twoF_sq413`, since `(2F)^(r-1) ≥ 2F`), so
   the needed bound follows from (1).  At produced tuples
   `τ₁ ≤ |S|/2 = |X''|/2 ≤ |Xp|/2` (`tau1Canon_le_half413`, the
   Sub184StageProd:1216 statement `tau1Canon_le_half_card184`
   reproved inline from `midRepSum44_le_sq_card`,
   TuranConflict:17080; `|S| = |X''|` by
   `Sub13Freiman.card_image_eq_card_of_freimanIso`), so
   `weightedAt_rge2_413` discharges `τ₁ ≤ 2F²` from
   `|Xp| ≤ 2F²` (even `|Xp| ≤ 4F²` suffices:
   `weightedAt_rge2_413_of_card_le_four413`).

3. **`r = 1` reduction** (`weightedAt_r1_413`): the needed bound at
   `r = 1` follows from (1) and `τ₁ ≤ F` (`tau44 τ₁ F 1 = τ₁`).
   Exactly, for `|S| > 0`: `τ₁ ≤ F ↔ midRepSum44 S ≤ 2F|S|`
   (`tau1Canon_le_F_iff413`, unfolding
   `τ₁ = midRepSum44 S / (2|S|)`).  In-tree upper bounds on
   `midRepSum44` are only `midRepSum44 S ≤ |S|²`
   (`midRepSum44_le_sq413` = TuranConflict:17080), giving the
   sufficient `|S| ≤ 2F ⇒ τ₁ ≤ F` (`tau1_le_F_of_card_le413`); the
   `Mdbl`-form bounds in-tree (`MidAvg44`, TuranConflict:14119;
   `midRepSum44_ge_sq_div_of_interfaces`, :25281) are **lower**
   bounds on `midRepSum44`, not upper bounds.

## Obstruction (the audit verdict: option (b))

No in-tree upper bound `|Xp| ≤ exp(C·kf)` (any `C`) at produced
tuples exists; in fact the produced hypotheses force the opposite:

* `ThresholdData` (TuranConflict:11830-11840, namespace
  `Sub39FinalAssembly`) contains only lower bounds on `|X|`
  (`3k ≤ |X|`, the raw `((3k+d)·400·C₁²·k^28·144 ≤ |X|)`, and
  `115200·C₁² ≤ k` i.e. `2^88 ≤ kf`), the ratio
  `|Y| ≤ (1 + 1/k^29)|X|`, and `d ≤ |Y|-|X|`.  No absolute upper
  bound on `|X|` or `|Y|` in terms of `k`.
* `ProducedTuple209` (Sub209Hp1Prod:598-617): threshold is a
  **lower** bound on `|Xp|`; doubling bounds `|Xp+Xp|` relative to
  `|Xp|`; `N ≤ 8·Dd⁴·|Xp|+1` and `N ≤ 8|2•Xp−2•Xp|+1` bound `N`
  relative to `|Xp|`; `4|2•Xp−2•Xp| < N` is a lower bound on `N`.
  Sub209's only card inequalities are relative (`|X''| ≤ |Xp|`,
  `|X''| ≤ |2•X''−2•X''|`, Sub209:574-588).
* Sub227: `log|S| ≥ kf^13/2048` (`log_card_ge_produced227`) is a
  lower bound; no `log|S| ≤ …` or `|S| ≤ exp(…)` occurs (grep
  `card_le.*exp|log.*card.*le` in Sub227/Sub209: only
  `|S| ≤ N` via `Finset.card_le_univ`).  Sub203HostPrefix mentions
  neither `Xp` nor `X''`; there is no Sub207 file in-tree.
  (`Sub196InitCases:1675` case-splits on `|T| ≤ 8·exp(363kf)` as a
  diagnostic branch of `hp1_prime169_from_first_or_weak196`, not a
  produced-tuple bound; it is false at produced scale, see (4).)

4. **Formalised**: at every produced tuple,
   `2F² < exp(kf^13/2048) ≤ |S| = |X''| ≤ |Xp|`
   (`twoF_sq_lt_Xp_card413`; also `4F² < |Xp|`), because
   `log|S| ≥ kf^13/2048` and `kf^13/2048 > log(2F²) = log128 + 726kf`
   for `2^88 ≤ kf`.  So the hypothesis `|Xp| ≤ 2F²` of
   `weightedAt_rge2_413` is **false at every produced tuple**, and
   likewise `τ₁ ≤ 2F²` cannot be obtained from the size chain
   `τ₁ ≤ |X''|/2 ≤ |Xp|/2`.  Parameter-level form
   (`obstruction413`): reals `xp = s = 2·threshold(1/1024,kf)`,
   `m = s²`, `t1 = m/(2s)` satisfy the threshold inequality
   `threshold ≤ 691200·C₁²·kf^29·xp`, halving `xp/2 ≤ s`,
   `s ≤ xp`, the trivial midRep bound `m ≤ s²`, the definition
   `t1 = m/(2s)` and `t1 ≤ s/2`, yet `2F² < xp`, `2F² < t1` and
   `F < t1`.  Hence `τ₁ ≤ 2F²` (resp. `τ₁ ≤ F` at `r = 1`) is not
   derivable from the produced size hypotheses plus the trivial
   upper bounds alone.  (This is a parameter counterexample at the
   level of the available inequalities, not a constructed `S`
   with `midRepSum44 S = |S|²`.)

5. **Stronger, conditional form**: under `InitFirstOrWeak196`
   (Sub196InitCases:1571), Sub227 gives
   `τ₁ ≥ |S|/(16·exp(363kf)) = |S|/(2F)`
   (`tau1Canon_ge_FW227`, Sub227:558), and then
   `τ₁ > 2F²` (and `τ₁ > F`) at every produced tuple
   (`tau1_gt_twoF_sq413_of_FW`), since `|S| > 4F³`.  So under that
   input the diagonal sufficient conditions are not merely
   unavailable but false; `r ≥ 2` (and `r = 1`) genuinely needs
   average-energy input: `Σ e_y/|E_y| ≥ τ(r)|G|/F` with
   `τ(r)/F ≫ 1` at produced scale, i.e. average ratio `≫ 1`,
   beyond the pointwise-sharp ratio `≥ 1`.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub414WeightedRge2

set_option maxRecDepth 8192

/-! ## §0. The diagonal bound and the generic weighted estimate -/

/-- **Diagonal sum**: `|G| ≤ Σ_{y∈G} e_y/|E_y|`.  On `G`,
`|E_y| ≥ τ(r) > 0` and `e_y ≥ |E_y|`, so each ratio is `≥ 1`. -/
theorem sum_ratio_ge_card413 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {tau1 K : ℝ} (hK : 0 < K) (htau1 : 0 < tau1) {r : ℕ} (hr : 1 ≤ r) :
    ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
      (1 : ℝ) ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hEc : Sub44Propagation.tau44 tau1 K r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have hτpos : (0 : ℝ) < Sub44Propagation.tau44 tau1 K r :=
      Sub44Propagation.tau44_pos htau1 hK r
    have hcpos : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτpos hEc
    have hdiag : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
      Sub407WeightedSub.card_le_pairEnergy407 S r y
    exact (one_le_div hcpos).mpr hdiag
  calc ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
      = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r, (1 : ℝ) := by
        simp
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum hterm

/-- **Generic weighted bound from the diagonal**: if `τ(r) ≤ K`
then `(2·τ(r+1))|G| ≤ Σ_{y∈G} e_y/|E_y|`, via
`2·τ(r+1) = τ(r)/K` and §0.  This is the `WeightedAt` needed bound
at one level. -/
theorem weighted_bound_diagonal413 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {tau1 K : ℝ} (hK : 0 < K) (htau1 : 0 < tau1)
    {r : ℕ} (hr : 1 ≤ r)
    (htau : Sub44Propagation.tau44 tau1 K r ≤ K) :
    (2 * Sub44Propagation.tau44 tau1 K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hid : 2 * Sub44Propagation.tau44 tau1 K (r + 1)
      = Sub44Propagation.tau44 tau1 K r / K :=
    Sub407WeightedSub.two_mul_tau44_succ407 hK.ne' hr
  have hGnn : (0 : ℝ)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) :=
    Nat.cast_nonneg _
  have hfrac : Sub44Propagation.tau44 tau1 K r / K ≤ 1 := by
    rw [div_le_iff₀ hK]
    simpa using htau
  have hle1 : Sub44Propagation.tau44 tau1 K r
        * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) / K
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) := by
    have heq : Sub44Propagation.tau44 tau1 K r
          * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) / K
        = (Sub44Propagation.tau44 tau1 K r / K)
          * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) := by
      ring
    rw [heq]
    calc (Sub44Propagation.tau44 tau1 K r / K)
          * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
        ≤ 1 * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac hGnn
      _ = ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) := by
          ring
  have htarget : (2 * Sub44Propagation.tau44 tau1 K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
      = Sub44Propagation.tau44 tau1 K r
          * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) / K := by
    rw [hid]
    ring
  rw [htarget]
  exact le_trans hle1 (sum_ratio_ge_card413 hK htau1 hr)

/-- For `r ≥ 2`, `τ₁ ≤ 2F²` implies `τ(r) ≤ F`: indeed
`τ(r) = τ₁/(2F)^(r-1)` and `(2F)^(r-1) ≥ 2F`. -/
theorem tau44_le_of_tau1_le_twoF_sq413 {tau1 F : ℝ} (hF : 0 < F)
    (h2F : (1 : ℝ) ≤ 2 * F) {r : ℕ} (hr : 2 ≤ r)
    (hτ : tau1 ≤ 2 * F ^ 2) :
    Sub44Propagation.tau44 tau1 F r ≤ F := by
  have hpowge : (2 * F) ^ 1 ≤ (2 * F) ^ (r - 1) :=
    pow_le_pow_right₀ h2F (by omega)
  rw [pow_one] at hpowge
  unfold Sub44Propagation.tau44
  rw [div_le_iff₀ (pow_pos (mul_pos (by norm_num) hF) _)]
  calc tau1 ≤ 2 * F ^ 2 := hτ
    _ = F * (2 * F) := by ring
    _ ≤ F * (2 * F) ^ (r - 1) := mul_le_mul_of_nonneg_left hpowge hF.le

/-! ## §1. `τ₁` bounds at produced tuples -/

/-- `|S| = |X''|` at a produced tuple (Freiman iso injective). -/
theorem prod_card_image_eq413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    (X''.image f).card = X''.card := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _⟩ := hprod
  exact Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)

/-- `S` is nonempty at a produced tuple. -/
theorem prod_S_pos413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    0 < (X''.image f).card := by
  have hprod2 := hprod
  obtain ⟨_, _, _, _, _, _, _, hXpne, _, _, hhalf, _, _, _, _, _⟩ := hprod2
  have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXpne
  have hX''posR : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXpposR]
  have hX''pos : 0 < X''.card := by exact_mod_cast hX''posR
  rw [prod_card_image_eq413 hprod]
  exact hX''pos

/-- `τ₁ ≤ |S|/2`: the Sub184StageProd:1216 statement
(`tau1Canon_le_half_card184`), reproved inline from
`midRepSum44_le_sq_card` to stay within the listed imports. -/
theorem tau1Canon_le_half413 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) :
    Sub57FinalAssembly.tau1Canon S ≤ (S.card : ℝ) / 2 := by
  have hle := Sub57FinalAssembly.midRepSum44_le_sq_card (T := S)
  have hcpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hτdef : Sub57FinalAssembly.tau1Canon S
      = Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) := rfl
  rw [hτdef, div_le_iff₀ (mul_pos (by norm_num) hcpos)]
  calc Sub44Propagation.midRepSum44 S ≤ (S.card : ℝ) ^ 2 := hle
    _ = (S.card : ℝ) / 2 * (2 * (S.card : ℝ)) := by ring

/-- At produced tuples: `τ₁ ≤ |Xp|/2`. -/
theorem tau1Canon_le_half_Xp413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    Sub57FinalAssembly.tau1Canon (X''.image f) ≤ (Xp.card : ℝ) / 2 := by
  have hprod2 := hprod
  obtain ⟨_, _, _, _, _, _, _, _, _, hXsub, _, _, _, _, _, _⟩ := hprod2
  have h1 := tau1Canon_le_half413 (prod_S_pos413 hprod)
  have hScard : ((X''.image f).card : ℝ) = (X''.card : ℝ) := by
    exact_mod_cast prod_card_image_eq413 hprod
  have hle : (X''.card : ℝ) ≤ (Xp.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXsub
  rw [hScard] at h1
  linarith [h1, hle]

/-- At produced tuples: `τ₁ ≤ |Xp|`. -/
theorem tau1Canon_le_Xp413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    Sub57FinalAssembly.tau1Canon (X''.image f) ≤ (Xp.card : ℝ) := by
  have hnn : (0 : ℝ) ≤ (Xp.card : ℝ) / 2 := by positivity
  linarith [tau1Canon_le_half_Xp413 hprod, hnn,
    (show (0 : ℝ) ≤ (Xp.card : ℝ) from Nat.cast_nonneg _)]

/-- At produced tuples: `0 < τ₁`. -/
theorem tau1Canon_pos_produced413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    0 < Sub57FinalAssembly.tau1Canon (X''.image f) :=
  Sub57FinalAssembly.tau1Canon_pos (prod_S_pos413 hprod)

/-! ## §2. `WeightedAt` at levels `r ≥ 2`, modulo `τ₁ ≤ 2F²` -/

/-- **Core `r ≥ 2` form**: at a produced tuple, if `τ₁ ≤ 2F²` then
the `WeightedAt` needed bound holds at every `2 ≤ r < kf`. -/
theorem weightedAt_rge2_413_core {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hτ2 : Sub57FinalAssembly.tau1Canon (X''.image f)
      ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2)
    {r : ℕ} (hr2 : 2 ≤ r) (_hrkf : r < kf) :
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
          / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  classical
  have hFpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
    Real.one_le_exp (by positivity)
  have h2F : (1 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
    linarith [hexp1, Real.exp_pos (363 * (kf : ℝ))]
  have htauF : Sub44Propagation.tau44
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) r
      ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
    tau44_le_of_tau1_le_twoF_sq413 hFpos h2F hr2 hτ2
  exact weighted_bound_diagonal413 hFpos
    (tau1Canon_pos_produced413 hprod) (by omega) htauF

/-- **`weightedAt_rge2_413`**: at a produced tuple, modulo exactly
`|Xp| ≤ 2F²` (`F = 8·exp(363·kf)`), the `WeightedAt` needed bound
holds at every `2 ≤ r < kf`, via the diagonal bound.  §4 shows
this modulo hypothesis is false at every produced tuple. -/
theorem weightedAt_rge2_413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hXpbound : (Xp.card : ℝ)
      ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2)
    {r : ℕ} (hr2 : 2 ≤ r) (hrkf : r < kf) :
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
          / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) :=
  weightedAt_rge2_413_core hprod
    (le_trans (tau1Canon_le_Xp413 hprod) hXpbound) hr2 hrkf

/-- Sharper variant: `|Xp| ≤ 4F²` suffices (via `τ₁ ≤ |Xp|/2`). -/
theorem weightedAt_rge2_413_of_card_le_four413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hXpbound : (Xp.card : ℝ)
      ≤ 4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2)
    {r : ℕ} (hr2 : 2 ≤ r) (hrkf : r < kf) :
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
          / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  have hhalf := tau1Canon_le_half_Xp413 hprod
  have hτ2 : Sub57FinalAssembly.tau1Canon (X''.image f)
      ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 := by
    linarith [hhalf, hXpbound]
  exact weightedAt_rge2_413_core hprod hτ2 hr2 hrkf

/-! ## §3. Level `r = 1`: reduction and the `midRepSum44` equivalence -/

/-- **`r = 1` reduction**: at a produced tuple, the needed bound
at `r = 1` follows from the diagonal bound and `τ₁ ≤ F`. -/
theorem weightedAt_r1_413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hτF : Sub57FinalAssembly.tau1Canon (X''.image f)
      ≤ 8 * Real.exp (363 * (kf : ℝ))) :
    (2 * Sub44Propagation.tau44
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) (1 + 1))
      * ((goodPrefixes (X''.image f)
          (Sub44Propagation.tau44
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
    ≤ ∑ y ∈ goodPrefixes (X''.image f)
        (Sub44Propagation.tau44
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ)))) 1,
        ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 1 y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 (X''.image f) 1 y).card : ℝ) := by
  classical
  have hFpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have htau1F : Sub44Propagation.tau44
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) 1
      ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    rw [Sub44Propagation.tau44_one]
    exact hτF
  exact weighted_bound_diagonal413 hFpos
    (tau1Canon_pos_produced413 hprod) (le_refl 1) htau1F

/-- `τ₁ ≤ F ↔ midRepSum44 S ≤ 2·F·|S|` (for `|S| > 0`), by the
definition `τ₁ = midRepSum44 S / (2|S|)`. -/
theorem tau1Canon_le_F_iff413 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) {F : ℝ} :
    Sub57FinalAssembly.tau1Canon S ≤ F
      ↔ Sub44Propagation.midRepSum44 S ≤ 2 * F * (S.card : ℝ) := by
  have hcpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hτdef : Sub57FinalAssembly.tau1Canon S
      = Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) := rfl
  rw [hτdef, div_le_iff₀ (mul_pos (by norm_num) hcpos)]
  constructor <;> intro h
  · have heq : (2 : ℝ) * F * (S.card : ℝ) = F * (2 * (S.card : ℝ)) := by ring
    rw [heq]
    exact h
  · have heq : F * (2 * (S.card : ℝ)) = (2 : ℝ) * F * (S.card : ℝ) := by ring
    rw [← heq] at h
    exact h

/-- The only in-tree upper bound on `midRepSum44`:
`midRepSum44 S ≤ |S|²` (TuranConflict:17080). -/
theorem midRepSum44_le_sq413 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} :
    Sub44Propagation.midRepSum44 S ≤ (S.card : ℝ) ^ 2 :=
  Sub57FinalAssembly.midRepSum44_le_sq_card

/-- Sufficient route to `τ₁ ≤ F` via that bound: `|S| ≤ 2F`. -/
theorem tau1_le_F_of_card_le413 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) {F : ℝ} (h : (S.card : ℝ) ≤ 2 * F) :
    Sub57FinalAssembly.tau1Canon S ≤ F := by
  have h1 := tau1Canon_le_half413 hS
  linarith [h1, h]

/-! ## §4. Exponent arithmetic at produced scale: `2F² < exp(kf^13/2048)` -/

/-- Linear-vs-`kf^13` bound: for `A, B ≤ 2000` and `2^88 ≤ kf`,
`A·kf + B < kf^13/2048`. -/
theorem lin_add_lt_kf13_div2048_413 {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) {A B : ℝ}
    (hA : A ≤ 2000) (hB : B ≤ 2000) :
    A * (kf : ℝ) + B < (kf : ℝ) ^ 13 / 2048 := by
  have hkposR : (0 : ℝ) < (kf : ℝ) :=
    lt_of_lt_of_le (by positivity) hk88
  have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by
    have h2le : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ 88 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    simpa using le_trans h2le hk88
  have hkf12 : (2 : ℝ) ^ 1056 ≤ (kf : ℝ) ^ 12 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (2 : ℝ) ^ 88 by positivity)
      hk88 12
    rwa [← pow_mul] at h
  have hk3R : (3 : ℝ) ≤ (kf : ℝ) := by
    calc (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ 88 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (kf : ℝ) := hk88
  have hnumle : (3000 : ℝ) * 2048 ≤ (2 : ℝ) ^ 1056 := by
    have h23le : (2 : ℝ) ^ 23 ≤ (2 : ℝ) ^ 1056 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) h23le
  have hle1 : A * (kf : ℝ) + B < 3000 * (kf : ℝ) := by
    have hAkf : A * (kf : ℝ) ≤ 2000 * (kf : ℝ) :=
      mul_le_mul_of_nonneg_right hA hkposR.le
    linarith [hAkf, hB, hk3R]
  have h3000le : (3000 : ℝ) ≤ (kf : ℝ) ^ 12 / 2048 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2048)]
    exact le_trans hnumle hkf12
  have hle2 : (3000 : ℝ) * (kf : ℝ) ≤ (kf : ℝ) ^ 13 / 2048 := by
    calc (3000 : ℝ) * (kf : ℝ) ≤ ((kf : ℝ) ^ 12 / 2048) * (kf : ℝ) :=
          mul_le_mul_of_nonneg_right h3000le hkposR.le
      _ = (kf : ℝ) ^ 13 / 2048 := by ring
  exact lt_of_lt_of_le hle1 hle2

/-- `C·exp(A·kf) < exp(kf^13/2048)` for `C > 0`, `A ≤ 2000`,
`log C ≤ 2000`, and `2^88 ≤ kf`. -/
theorem const_mul_exp_lt413 {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) {C A : ℝ}
    (hC : 0 < C) (hA : A ≤ 2000) (hlogC : Real.log C ≤ 2000) :
    C * Real.exp (A * (kf : ℝ)) < Real.exp ((kf : ℝ) ^ 13 / 2048) := by
  have heq : C * Real.exp (A * (kf : ℝ))
      = Real.exp (Real.log C + A * (kf : ℝ)) := by
    calc C * Real.exp (A * (kf : ℝ))
        = Real.exp (Real.log C) * Real.exp (A * (kf : ℝ)) := by
          rw [Real.exp_log hC]
      _ = Real.exp (Real.log C + A * (kf : ℝ)) :=
          (Real.exp_add _ _).symm
  rw [heq]
  apply Real.exp_lt_exp.mpr
  have h := lin_add_lt_kf13_div2048_413 hk88 hA hlogC
  linarith [h]

/-- `log (2^n) ≤ 2000` for the concrete `n` used below (`n ≤ 11`),
via `log 2 ≤ 1`. -/
theorem log_two_pow_le413 {n : ℕ} (hn : n ≤ 2000) :
    Real.log ((2 : ℝ) ^ n) ≤ 2000 := by
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith [h]
  rw [Real.log_pow]
  have hnR : (n : ℝ) ≤ 2000 := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ Real.log (2 : ℝ) :=
    Real.log_nonneg (by norm_num)
  calc ((n : ℝ)) * Real.log (2 : ℝ) ≤ (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ ≤ 2000 := by linarith [hnR]

/-- `2F² < exp(kf^13/2048)` for `2^88 ≤ kf`. -/
theorem twoF_sq_lt_exp413 {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) :
    2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      < Real.exp ((kf : ℝ) ^ 13 / 2048) := by
  have hexp2 : (Real.exp (363 * (kf : ℝ))) ^ 2
      = Real.exp (726 * (kf : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have heq : 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      = 128 * Real.exp (726 * (kf : ℝ)) := by
    calc 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
        = 128 * (Real.exp (363 * (kf : ℝ))) ^ 2 := by ring
      _ = 128 * Real.exp (726 * (kf : ℝ)) := by rw [hexp2]
  rw [heq]
  have hlog128 : Real.log (128 : ℝ) ≤ 2000 := by
    have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
    rw [h128]
    exact log_two_pow_le413 (by norm_num)
  exact const_mul_exp_lt413 hk88 (by norm_num) (by norm_num) hlog128

/-- `4F² < exp(kf^13/2048)` for `2^88 ≤ kf`. -/
theorem fourF_sq_lt_exp413 {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) :
    4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      < Real.exp ((kf : ℝ) ^ 13 / 2048) := by
  have hexp2 : (Real.exp (363 * (kf : ℝ))) ^ 2
      = Real.exp (726 * (kf : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have heq : 4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      = 256 * Real.exp (726 * (kf : ℝ)) := by
    calc 4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
        = 256 * (Real.exp (363 * (kf : ℝ))) ^ 2 := by ring
      _ = 256 * Real.exp (726 * (kf : ℝ)) := by rw [hexp2]
  rw [heq]
  have hlog256 : Real.log (256 : ℝ) ≤ 2000 := by
    have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    rw [h256]
    exact log_two_pow_le413 (by norm_num)
  exact const_mul_exp_lt413 hk88 (by norm_num) (by norm_num) hlog256

/-- `4F³ < exp(kf^13/2048)` for `2^88 ≤ kf`. -/
theorem fourF_cube_lt_exp413 {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) :
    4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 3
      < Real.exp ((kf : ℝ) ^ 13 / 2048) := by
  have hexp3 : (Real.exp (363 * (kf : ℝ))) ^ 3
      = Real.exp (1089 * (kf : ℝ)) := by
    rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have heq : 4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 3
      = 2048 * Real.exp (1089 * (kf : ℝ)) := by
    calc 4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 3
        = 2048 * (Real.exp (363 * (kf : ℝ))) ^ 3 := by ring
      _ = 2048 * Real.exp (1089 * (kf : ℝ)) := by rw [hexp3]
  rw [heq]
  have hlog2048 : Real.log (2048 : ℝ) ≤ 2000 := by
    have h2048 : (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
    rw [h2048]
    exact log_two_pow_le413 (by norm_num)
  exact const_mul_exp_lt413 hk88 (by norm_num) (by norm_num) hlog2048

/-! ## §5. The obstruction at produced tuples: `2F² < |Xp|` -/

/-- `exp(kf^13/2048) ≤ |S|` at produced tuples (Sub227 log bound). -/
theorem exp_kf13_le_S_card413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    Real.exp ((kf : ℝ) ^ 13 / 2048) ≤ ((X''.image f).card : ℝ) := by
  have hlog := Sub227ProducedScale.log_card_ge_produced227 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    exact_mod_cast prod_S_pos413 hprod
  calc Real.exp ((kf : ℝ) ^ 13 / 2048)
      ≤ Real.exp (Real.log ((X''.image f).card : ℝ)) :=
        Real.exp_le_exp.mpr hlog
    _ = ((X''.image f).card : ℝ) := Real.exp_log hSposR

/-- **Obstruction**: at every produced tuple, `2F² < |Xp|`.
Hence the `|Xp| ≤ 2F²` hypothesis of `weightedAt_rge2_413` is
false at produced tuples; the size chain
`τ₁ ≤ |X''|/2 ≤ |Xp|/2` cannot yield `τ₁ ≤ 2F²`. -/
theorem twoF_sq_lt_Xp_card413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 < (Xp.card : ℝ) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, _, _, _, _, _, _, _, _, hXsub, _, _, _, _, _, _⟩ := hprod2
  obtain ⟨hk88, _⟩ := Sub215FourierPair.hk88_of_threshold215 hdata
  have hScard : ((X''.image f).card : ℝ) = (X''.card : ℝ) := by
    exact_mod_cast prod_card_image_eq413 hprod
  have hle : (X''.card : ℝ) ≤ (Xp.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXsub
  calc 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      < Real.exp ((kf : ℝ) ^ 13 / 2048) := twoF_sq_lt_exp413 hk88
    _ ≤ ((X''.image f).card : ℝ) := exp_kf13_le_S_card413 hprod
    _ = (X''.card : ℝ) := hScard
    _ ≤ (Xp.card : ℝ) := hle

/-- Corollary: `|Xp| ≤ 2F²` is false at every produced tuple. -/
theorem not_Xp_card_le_twoF_sq413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    ¬ ((Xp.card : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2) :=
  not_le.mpr (twoF_sq_lt_Xp_card413 hprod)

/-- Also `4F² < |Xp|` at produced tuples (the sharper `4F²`
sufficient condition of §2 is likewise false). -/
theorem fourF_sq_lt_Xp_card413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 < (Xp.card : ℝ) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, _, _, _, _, _, _, _, _, hXsub, _, _, _, _, _, _⟩ := hprod2
  obtain ⟨hk88, _⟩ := Sub215FourierPair.hk88_of_threshold215 hdata
  have hScard : ((X''.image f).card : ℝ) = (X''.card : ℝ) := by
    exact_mod_cast prod_card_image_eq413 hprod
  have hle : (X''.card : ℝ) ≤ (Xp.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXsub
  calc 4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      < Real.exp ((kf : ℝ) ^ 13 / 2048) := fourF_sq_lt_exp413 hk88
    _ ≤ ((X''.image f).card : ℝ) := exp_kf13_le_S_card413 hprod
    _ = (X''.card : ℝ) := hScard
    _ ≤ (Xp.card : ℝ) := hle

/-- **Conditional stronger obstruction**: under
`InitFirstOrWeak196`, `τ₁ > 2F²` at every produced tuple
(from `τ₁ ≥ |S|/(2F)` in Sub227 and `|S| > 4F³`). -/
theorem tau1_gt_twoF_sq413_of_FW {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      < Sub57FinalAssembly.tau1Canon (X''.image f) := by
  classical
  obtain ⟨hk88, _⟩ := Sub215FourierPair.hk88_of_threshold215 hprod.1
  have hge := Sub227ProducedScale.tau1Canon_ge_FW227 hFW hprod
  have hlt : 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
      < ((X''.image f).card : ℝ) / (16 * Real.exp (363 * (kf : ℝ))) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.exp (363 * (kf : ℝ)))]
    calc 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2
          * (16 * Real.exp (363 * (kf : ℝ)))
        = 4 * (8 * Real.exp (363 * (kf : ℝ))) ^ 3 := by ring
      _ < Real.exp ((kf : ℝ) ^ 13 / 2048) := fourF_cube_lt_exp413 hk88
      _ ≤ ((X''.image f).card : ℝ) := exp_kf13_le_S_card413 hprod
  exact lt_of_lt_of_le hlt hge

/-- Under `InitFirstOrWeak196`, also `τ₁ > F` at produced tuples
(so the `r = 1` sufficient condition `τ₁ ≤ F` is false too). -/
theorem tau1_gt_F413 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    8 * Real.exp (363 * (kf : ℝ))
      < Sub57FinalAssembly.tau1Canon (X''.image f) := by
  have hgt := tau1_gt_twoF_sq413_of_FW hFW hprod
  have hFpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hFge : (8 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by linarith [hexp1]
  have hFF : 8 * Real.exp (363 * (kf : ℝ))
      < 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 := by
    have h1lt : (1 : ℝ) < 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
      linarith [hFge]
    have hmul := mul_lt_mul_of_pos_left h1lt hFpos
    calc 8 * Real.exp (363 * (kf : ℝ))
        = (8 * Real.exp (363 * (kf : ℝ))) * 1 := by ring
      _ < (8 * Real.exp (363 * (kf : ℝ)))
          * (2 * (8 * Real.exp (363 * (kf : ℝ)))) := hmul
      _ = 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 := by ring
  exact lt_trans hFF hgt

/-! ## §6. Parameter-level obstruction (unconditional) -/

/-- **Parameter counterexample**: reals `xp = s = 2·threshold`,
`m = s²`, `t1 = m/(2s)` satisfy every size inequality available
from the produced hypotheses and the trivial midRep bound
(threshold lower bound on `xp`, halving, `s ≤ xp`, `m ≤ s²`,
`t1 = m/(2s)`, `t1 ≤ s/2`), yet `2F² < xp`, `2F² < t1` and
`F < t1`.  So `τ₁ ≤ 2F²` (resp. `τ₁ ≤ F`) does not follow from
those inequalities; average-energy input is genuinely needed.
(Parameter-level: no actual `S` with `midRepSum44 S = |S|²` is
constructed.) -/
theorem obstruction413 {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) :
    ∃ xp s m t1 : ℝ, 0 < xp ∧ s = xp ∧ xp / 2 ≤ s ∧ s ≤ xp ∧
      oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 29 * xp ∧
      m ≤ s ^ 2 ∧ t1 = m / (2 * s) ∧ t1 ≤ s / 2 ∧
      2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 < xp ∧
      2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 < t1 ∧
      8 * Real.exp (363 * (kf : ℝ)) < t1 := by
  classical
  set T : ℝ := oneThirteenthThreshold (1 / 1024) kf with hTdef
  have hkposR : (0 : ℝ) < (kf : ℝ) :=
    lt_of_lt_of_le (by positivity) hk88
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by
    have h2le : (2 : ℝ) ^ 88 ≥ (1 : ℝ) := by
      calc (1 : ℝ) ≤ (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ 88 :=
            pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [hk88, h2le]
  have hTpos : 0 < T := by
    rw [hTdef]
    unfold oneThirteenthThreshold
    positivity
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (kf : ℝ)) :=
    Real.log_nonneg (by linarith [hk1R])
  have hpowge : (1 : ℝ) ≤ (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
    one_le_pow₀ (by linarith [hlognn])
  have hexpge : (kf : ℝ) ^ 13 / 2048
      ≤ (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 := by
    have hnn : (0 : ℝ) ≤ (1 / 1024 : ℝ) * (kf : ℝ) ^ 13 := by positivity
    have hle : (1 / 1024 : ℝ) * (kf : ℝ) ^ 13 * 1
        ≤ (1 / 1024 : ℝ) * (kf : ℝ) ^ 13
          * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
      mul_le_mul_of_nonneg_left hpowge hnn
    linarith [hle, hnn]
  have hTge : Real.exp ((kf : ℝ) ^ 13 / 2048) ≤ T := by
    rw [hTdef]
    unfold oneThirteenthThreshold
    exact Real.exp_le_exp.mpr hexpge
  have h2Flt : 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 < T :=
    lt_of_lt_of_le (twoF_sq_lt_exp413 hk88) hTge
  have hFpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hFge : (8 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by linarith [hexp1]
  have hFltT : 8 * Real.exp (363 * (kf : ℝ)) < T := by
    have h1lt : (1 : ℝ) < 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
      linarith [hFge]
    have hmul := mul_lt_mul_of_pos_left h1lt hFpos
    have hFF : 8 * Real.exp (363 * (kf : ℝ))
        < 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 := by
      calc 8 * Real.exp (363 * (kf : ℝ))
          = (8 * Real.exp (363 * (kf : ℝ))) * 1 := by ring
        _ < (8 * Real.exp (363 * (kf : ℝ)))
            * (2 * (8 * Real.exp (363 * (kf : ℝ)))) := hmul
        _ = 2 * (8 * Real.exp (363 * (kf : ℝ))) ^ 2 := by ring
    exact lt_trans hFF h2Flt
  -- The threshold coefficient is `≥ 1`.
  have hC1ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
          mul_le_mul (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
            (by norm_num) (by positivity)
  have hC1sqge1 : (1 : ℝ) ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
    one_le_pow₀ hC1ge1
  have hkf29ge1 : (1 : ℝ) ≤ (kf : ℝ) ^ 29 := one_le_pow₀ hk1R
  have hAge1 : (1 : ℝ)
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 * (kf : ℝ) ^ 29 := by
    have hab : (1 : ℝ)
        ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 * (kf : ℝ) ^ 29 := by
      have hnn := mul_nonneg (sub_nonneg.mpr hC1sqge1)
        (sub_nonneg.mpr hkf29ge1)
      nlinarith [hnn, hC1sqge1, hkf29ge1]
    calc (1 : ℝ) ≤ 691200 * 1 := by norm_num
      _ ≤ 691200
          * ((((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 * (kf : ℝ) ^ 29) :=
          mul_le_mul_of_nonneg_left hab (by norm_num)
      _ = 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2
          * (kf : ℝ) ^ 29 := by ring
  refine ⟨2 * T, 2 * T, (2 * T) ^ 2, T, by linarith [hTpos], rfl,
    by linarith [hTpos.le], le_rfl, ?_, le_rfl, ?_, ?_, ?_, h2Flt, hFltT⟩
  · -- threshold ≤ coefficient · (2T), since the coefficient is ≥ 1
    have hgoal : T ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2
        * (kf : ℝ) ^ 29 * (2 * T) := by
      calc T ≤ 2 * T := by linarith [hTpos.le]
        _ = 1 * (2 * T) := by ring
        _ ≤ (691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2
            * (kf : ℝ) ^ 29) * (2 * T) :=
            mul_le_mul_of_nonneg_right hAge1 (by linarith [hTpos.le])
        _ = 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2
            * (kf : ℝ) ^ 29 * (2 * T) := by ring
    exact hgoal
  · -- T = (2T)^2 / (2 * (2T))
    rw [eq_div_iff_mul_eq
      (mul_pos (by norm_num) (mul_pos (by norm_num) hTpos)).ne']
    ring
  · -- T ≤ (2T)/2
    linarith [hTpos.le]
  · -- 2F² < 2T
    linarith [h2Flt, hTpos.le]

/-! ## §7. Sharpness of the pointwise ratio `≥ 1` -/

/-- Ratio `≥ 2` is false in general: at `S = {0,1,3}` in `ZMod 7`,
`r = 0`, the ratio is `1` (`|E| = e = 3`). -/
theorem not_ratio_ge_two413 {y : Fin 0 → ZMod 7} :
    ¬ (2 : ℝ)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38
            Sub38ExtensionEnergy.sub38CounterS7 0 y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38
            Sub38ExtensionEnergy.sub38CounterS7 0 y).card : ℝ) := by
  intro h
  rw [Sub38ExtensionEnergy.sub38CounterS7_card_extSet38_zero,
    Sub38ExtensionEnergy.sub38CounterS7_pairEnergy38_zero] at h
  norm_num at h

/-- Likewise `e_y ≥ 2|E_y|²` is false in general (`3 ≥ 18` fails). -/
theorem not_e_ge_two_sq413 {y : Fin 0 → ZMod 7} :
    ¬ (2 : ℝ)
      * ((Sub38ExtensionEnergy.extSet38
          Sub38ExtensionEnergy.sub38CounterS7 0 y).card : ℝ) ^ 2
      ≤ ((Sub38ExtensionEnergy.pairEnergy38
          Sub38ExtensionEnergy.sub38CounterS7 0 y : ℕ) : ℝ) := by
  intro h
  rw [Sub38ExtensionEnergy.sub38CounterS7_card_extSet38_zero,
    Sub38ExtensionEnergy.sub38CounterS7_pairEnergy38_zero] at h
  norm_num at h

end Erdos787Analytic.Sub414WeightedRge2

#print axioms Erdos787Analytic.Sub414WeightedRge2.sum_ratio_ge_card413
#print axioms Erdos787Analytic.Sub414WeightedRge2.weighted_bound_diagonal413
#print axioms Erdos787Analytic.Sub414WeightedRge2.tau44_le_of_tau1_le_twoF_sq413
#print axioms Erdos787Analytic.Sub414WeightedRge2.tau1Canon_le_half413
#print axioms Erdos787Analytic.Sub414WeightedRge2.tau1Canon_le_Xp413
#print axioms Erdos787Analytic.Sub414WeightedRge2.weightedAt_rge2_413_core
#print axioms Erdos787Analytic.Sub414WeightedRge2.weightedAt_rge2_413
#print axioms Erdos787Analytic.Sub414WeightedRge2.weightedAt_rge2_413_of_card_le_four413
#print axioms Erdos787Analytic.Sub414WeightedRge2.weightedAt_r1_413
#print axioms Erdos787Analytic.Sub414WeightedRge2.tau1Canon_le_F_iff413
#print axioms Erdos787Analytic.Sub414WeightedRge2.midRepSum44_le_sq413
#print axioms Erdos787Analytic.Sub414WeightedRge2.tau1_le_F_of_card_le413
#print axioms Erdos787Analytic.Sub414WeightedRge2.twoF_sq_lt_exp413
#print axioms Erdos787Analytic.Sub414WeightedRge2.twoF_sq_lt_Xp_card413
#print axioms Erdos787Analytic.Sub414WeightedRge2.not_Xp_card_le_twoF_sq413
#print axioms Erdos787Analytic.Sub414WeightedRge2.tau1_gt_twoF_sq413_of_FW
#print axioms Erdos787Analytic.Sub414WeightedRge2.tau1_gt_F413
#print axioms Erdos787Analytic.Sub414WeightedRge2.obstruction413
#print axioms Erdos787Analytic.Sub414WeightedRge2.not_ratio_ge_two413
#print axioms Erdos787Analytic.Sub414WeightedRge2.not_e_ge_two_sq413
