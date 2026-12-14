import Erdos787Analytic.Sub253UniformHno

/-!
# Sub256: Sub250 budget bookkeeping recomputed — `hlogJ` true at `(Dd kf)^C0`,
false at `lamGap253`, `hBad252` false in general, and `AvgPairWeak231` by the
per-level (full-GT) fibre termwise route with no `hBad`/`lamGap253`/`hlogJ`.

Scratch only: `C:\Temp\opencode\sub256_gapfibre_fix.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. Verify with
`lake env lean C:\Temp\opencode\sub256_gapfibre_fix.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What is proved here (see `sub256_hlogJ_fix.md` for the full recomputation)

* §1 (`PerLevelFibrePair256`): the per-level fibre-pair input
  `∀ r y, |E_y|² ≤ lam·pairSet_S(E_y)` (`E_y = extSet38 S r y`), i.e.
  `FibrePair250` at every level `r` (level 1 is Sub250's `FibrePair250`
  modulo `alpha250 ≤ 1`).  It follows from the uniform modular lemma
  `uniformZMod252` at the same `lam` (`perLevel_of_uniform256`).
  **Termwise theorem** (`avgPairWeak256_of_perLevel`): if `0 < lam ≤ K`
  then the per-level input at loss `lam` implies `AvgPairWeak231` at
  `τ44 τ₁ K` directly, termwise over `y ∈ goodPrefixes`: for such `y`,
  `τ(r) ≤ |E_y|` and `|E_y|² ≤ lam·pair(E_y)`, hence
  `2τ(r+1) = τ(r)/K ≤ |E_y|/lam ≤ pair(E_y)/|E_y|`.  No PairStep
  telescope, no `GapFibre250loss`, no `hBad252`, no `lamGap253`, no KM.
* §2 (budgets, verbatim constants): `B237 kf = 1000·log kf + 3000`,
  `log (Dd kf) ≤ 250·log kf + 700` (`log_Dd_le252`), `K = 8·exp(363·kf)`,
  `log (2K) = 363·kf + log 16`, budgets `C·Λ₁¹² ≤ kf`, `C·B237¹² ≤ kf`
  (`Λ₁ = B237 + C·B237¹² + 2`).  Proved:
  - `hlogJ256_of_Dd`: `hlogJ` (Sub250 shape) at `lam = (Dd kf)^C0`,
    `C0 ≤ 200`, `1 ≤ C`, `kf ≥ 2^88`, `C·Λ₁¹² ≤ kf`.  The margin is
    `(360r − 367)·kf + (2r − 5)·log 2 ≥ (r−1)·kf` after the
    `(2r+1)·log 2` term, and `log lam ≤ kf` (via
    `200·(250·log kf + 700) ≤ (1000·log kf)¹² ≤ B237¹² ≤ C·B237¹² ≤ kf`),
    so `hlogJ` holds with enormous slack.  `log |S| ≥ kf¹³/2048` is
    *not* used and cannot help: in `ScaleMargin250` the powers of `|S|`
    cancel exactly (`|S|^{2r+2}` both sides), and for `lamGap253` the
    lower bound on `log |S|` makes the loss *larger*.
  - `not_hlogJ256_lamGap253`: `hlogJ` at
    `lamGap253 lamU S kf = 2·lamU^kf·|S|^{2kf}` (`lamU = (Dd kf)^(C1+2)`)
    is **false** at every produced tuple (already at `r = 2`):
    `log lamGap253 ≥ 2·kf·log|S| ≥ kf¹⁴/1024`, while the `hlogJ` RHS is
    `≤ log(2K) = 363·kf + log 16 ≤ 363·kf + 4`, and
    `kf¹⁴/1024 > 363·kf + 4` for `kf ≥ 2^88`.
  - `Dd_pow_le_K256`: `(Dd kf)^C0 ≤ 8·exp(363·kf)` at produced tuples
    (`C0 ≤ 200`, `1 ≤ C`, `C·Λ₁¹² ≤ kf`), via Sub252 `budgets_produced252`
    (`hbud0`) — so the termwise budget `lam ≤ K` of §1 holds.
* §3 (`hNum256_of_uniform`): the *minimal* loss discharging Sub252's
  `hNum252` inequality given the uniform lemma at `lamU ≥ 1` is
  `lamGap(k) = 2·lamU^{3k}` at level `k` (using `pairSet(T) ≥ |T|²/lamU`)
  — sharper than Sub253's `2·lamU^kf·|S|^{2kf}`, but still exponential
  in `k`, and `log lamGap(k) ≈ 3k·log lamU` still violates the
  `hlogJ` margin `≈ 360·r·kf` for deep `r` (see report).  The `hNum`
  route needs `hBad252` besides; `hBad252` is **false** as a universal
  statement (GAP-density numerics in `sub256_numeric.py`:
  `BadSq/AllSq = 0.55` at `k=3` rising to `0.98` at `k=7`, while
  interval/subgroup models have `BadSq = 0`).
* §4 (composition): `avgPairWeak256_produced_of_yTransfer` and
  `produced256_of_yTransfer`: at a produced tuple, `YTransfer253`
  (Sub253, giving `UniformInt252 ((Dd kf)^(C1+2))`, `C1+2 ≤ 200`) gives
  `MainTerm250`, `FibrePair250`, the per-level input, the budget
  `lam ≤ K`, `hlogJ` at that (small) loss, and `AvgPairWeak231` —
  modulo `KMInput230 C` (included, but unused: the termwise proof
  needs no KM) and the budget `hkfBig`.  No `hBad252`, no
  `lamGap253`, no `GapFibre250loss` hypothesis.
* §5 (corrected GapFibre bookkeeping): `PerLevelGapFibre256 lamOfK`
  (D2 at level `k` with loss `lamOfK k`) implies the product-loss
  cumulative form (`PairCumProd256`):
  `midRep(T_p)^r ≤ (∏_{k=1}^{r-1} lamOfK k)·|S|^{r-1}·F_r(T_p)`.
  So a uniform `GapFibre250loss lam` is the special case
  `lamOfK ≡ lam` with product `lam^{r-1}` (Sub250 `PairCumLoss250`);
  honestly deriving `lamOfK k = (Dd kf)^{O(1)}` uniformly in `k` from
  level-1 `MainTerm250`/`FibrePair250` alone is exactly the false
  `hBad252`-shaped step — the GT-internal induction gives only
  `lamOfK k = lamU^{O(k²)}` (report §4), whose product violates the
  `hlogJ` margin at deep `r`.  The termwise route of §1 avoids the
  telescope entirely.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub252MainTerm
open Erdos787Analytic.Sub250GapFibre
open Erdos787Analytic.Sub247Pairstep
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub253UniformHno
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub241bRatioKM
open Erdos787Analytic.Sub235CliqueKM
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub261GapFibreFix

set_option maxRecDepth 8192

/-! ## §1. Per-level fibre-pair input and the termwise AvgPairWeak route -/

/-- `pairSet` of a fibre is its pair energy (Sub255 `pairSet_ext`, copied). -/
theorem pairSet_ext256 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {r : ℕ} (y : Fin r → ZMod N) :
    pairSet241c S (Sub38ExtensionEnergy.extSet38 S r y)
      = ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  have hfilter (p : ZMod N × ZMod N) :
      p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S ↔ ∃ z ∈ S, p.1 + p.2 = z + z := by
    simp only [Sub38ExtensionEnergy.twoS38, Finset.mem_image, eq_comm]
  unfold pairSet241c Sub38ExtensionEnergy.pairEnergy38
  rw [Finset.filter_congr (fun p _ => hfilter p)]

/-- **Per-level fibre-pair input**: `|E_y|² ≤ lam·pairSet_S(E_y)` for every
level `r` and every tuple `y` (the level-`r` form of Sub250 `FibrePair250`,
which is the case `r = 1` modulo `alpha250 ≤ 1`). -/
def PerLevelFibrePair256 {N : ℕ} [NeZero N] (lam : ℝ) (S : Finset (ZMod N)) : Prop :=
  ∀ (r : ℕ) (y : Fin r → ZMod N),
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
      ≤ lam * pairSet241c S (Sub38ExtensionEnergy.extSet38 S r y)

/-- Per-level fibre-pair from the uniform modular lemma (same loss). -/
theorem perLevel_of_uniform256 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {lam : ℝ}
    (hUnif : ∀ V ⊆ S, (V.card : ℝ) ^ 2 ≤ lam * pairSet241c S V) :
    PerLevelFibrePair256 lam S :=
  fun r y => hUnif _ (Sub38ExtensionEnergy.extSet38_subset S r y)

/-- **Termwise `AvgPairWeak231` from the per-level input** at loss
`lam ≤ K`: no telescope, no `hBad`, no KM, no `hlogJ`. -/
theorem avgPairWeak256_of_perLevel {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K lam : ℝ} (hτpos : 0 < τ₁) (hKpos : 0 < K) (hlampos : 0 < lam)
    (hlamK : lam ≤ K) (hper : PerLevelFibrePair256 lam S) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) S τ₁ K := by
  intro r hr1 _hrkf
  have hstep : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
      = Sub44Propagation.tau44 τ₁ K r / K :=
    Erdos787Analytic.Sub215FourierPair.two_mul_tau44_succ215 hKpos hr1
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have ht : Sub44Propagation.tau44 τ₁ K r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr1 hy
    have hτrpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
      Sub44Propagation.tau44_pos hτpos hKpos r
    have hepos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτrpos ht
    have hp : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
        ≤ lam * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
      rw [← pairSet_ext256]
      exact hper r y
    calc 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        = Sub44Propagation.tau44 τ₁ K r / K := hstep
      _ ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / K :=
          (div_le_div_iff_of_pos_right hKpos).mpr ht
      _ ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / lam :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlampos hlamK
      _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
          rw [div_le_div_iff₀ hlampos hepos]
          calc ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
                * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 := (pow_two _).symm
            _ ≤ lam * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := hp
            _ = ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) * lam := mul_comm _ _
  calc (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (2 * Sub44Propagation.tau44 τ₁ K (r + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum hterm

/-! ## §2. Budgets: `C·B237¹² ≤ kf`, `log (Dd^C0) ≤ kf`, `(Dd)^C0 ≤ K`, `hlogJ` -/

/-- `C·B237(kf)¹² ≤ kf` from `hkfBig : C·Λ₁¹² ≤ kf` (`Λ₁ = B237 + C·B237¹² + 2`). -/
theorem CBle256 {C : ℝ} (hCnn : 0 ≤ C) {kf : ℕ} (hkf2 : 2 ≤ kf)
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ)) :
    C * (B237 kf) ^ 12 ≤ (kf : ℝ) := by
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hBΛ : B237 kf ≤ B237 kf + C * (B237 kf) ^ 12 + 2 := by
    have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hCnn (pow_nonneg hBnn 12)
    linarith [hnn]
  calc C * (B237 kf) ^ 12 ≤ C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBΛ 12) hCnn
    _ ≤ (kf : ℝ) := hkfBig

/-- `log ((Dd kf)^C0) ≤ kf` for `C0 ≤ 200`, `1 ≤ C`, `kf ≥ 2^88`, `C·Λ₁¹² ≤ kf`
(chain: `C0·log Dd ≤ 200·(250·log kf + 700) ≤ (1000·log kf)¹² ≤ B237¹² ≤ C·B237¹² ≤ kf`). -/
theorem log_Dd_pow_le256 {C0 : ℕ} (hC0 : C0 ≤ 200) {C : ℝ} (hC1 : 1 ≤ C)
    {kf : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ)) :
    Real.log ((Sub69MdblBound.Dd kf) ^ C0) ≤ (kf : ℝ) := by
  obtain ⟨hlog60, _hlogle, hBdef⟩ := logkf_facts252 hk88
  have hDdlog : Real.log (Sub69MdblBound.Dd kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 := log_Dd_le252 hk2
  have hlogDdnn : (0 : ℝ) ≤ Real.log (Sub69MdblBound.Dd kf) :=
    Real.log_nonneg (Sub69MdblBound.one_le_Dd (by omega))
  have hC0R : (C0 : ℝ) ≤ 200 := by exact_mod_cast hC0
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hlogeq : Real.log ((Sub69MdblBound.Dd kf) ^ C0)
      = (C0 : ℝ) * Real.log (Sub69MdblBound.Dd kf) := by
    rw [Real.log_pow]
  have h2 : (C0 : ℝ) * Real.log (Sub69MdblBound.Dd kf)
      ≤ 200 * (250 * Real.log (kf : ℝ) + 700) :=
    mul_le_mul hC0R hDdlog hlogDdnn (by norm_num)
  have h3 : 200 * (250 * Real.log (kf : ℝ) + 700)
      ≤ (1000 * Real.log (kf : ℝ)) ^ 12 := by
    have h := poly_le_pow252 (L := Real.log (kf : ℝ)) (a := 50000) (b := 140000)
      hlog60 (by norm_num) (by norm_num)
    have e : 200 * (250 * Real.log (kf : ℝ) + 700)
        = 50000 * Real.log (kf : ℝ) + 140000 := by ring
    rw [e]
    exact h
  have h1000B : 1000 * Real.log (kf : ℝ) ≤ B237 kf := by
    rw [hBdef]
    linarith
  have h4 : (1000 * Real.log (kf : ℝ)) ^ 12 ≤ (B237 kf) ^ 12 :=
    pow_le_pow_left₀ (by linarith [hlog60] : (0 : ℝ) ≤ 1000 * Real.log (kf : ℝ)) h1000B 12
  have h5 : (B237 kf) ^ 12 ≤ C * (B237 kf) ^ 12 := by
    calc (B237 kf) ^ 12 = 1 * (B237 kf) ^ 12 := (one_mul _).symm
      _ ≤ C * (B237 kf) ^ 12 :=
          mul_le_mul_of_nonneg_right hC1 (pow_nonneg hBnn 12)
  have h6 : C * (B237 kf) ^ 12 ≤ (kf : ℝ) := CBle256 (by linarith [hC1]) hk2 hkfBig
  calc Real.log ((Sub69MdblBound.Dd kf) ^ C0)
      = (C0 : ℝ) * Real.log (Sub69MdblBound.Dd kf) := hlogeq
    _ ≤ (kf : ℝ) := le_trans h2 (le_trans h3 (le_trans h4 (le_trans h5 h6)))

/-- `(Dd kf)^C0 ≤ 8·exp(363·kf)` at produced tuples (`C0 ≤ 200`, `1 ≤ C`,
`C·Λ₁¹² ≤ kf`), via Sub252 `hbud0`. -/
theorem Dd_pow_le_K256 {C : ℝ} (hC1 : 1 ≤ C) {C0 : ℕ} (hC0 : C0 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (Sub69MdblBound.Dd kf) ^ C0 ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
  obtain ⟨hbud0, -, -⟩ := budgets_produced252 hC1 hC0 hprod
  obtain ⟨_hk88, hk2⟩ :=
    Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hprod.1
  have hα1 : alpha250 (X''.image f) ≤ 1 := (alpha250_le_one252 _).1
  have h1 : (Sub69MdblBound.Dd kf) ^ C0
        * Real.exp (-(C * (B237 kf) ^ 12)) ≤ 1 := le_trans hbud0 hα1
  have h2 : (Sub69MdblBound.Dd kf) ^ C0 ≤ Real.exp (C * (B237 kf) ^ 12) := by
    have h := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (C * (B237 kf) ^ 12)).le
    have e : (Sub69MdblBound.Dd kf) ^ C0 * Real.exp (-(C * (B237 kf) ^ 12))
          * Real.exp (C * (B237 kf) ^ 12)
        = (Sub69MdblBound.Dd kf) ^ C0 := by
      calc (Sub69MdblBound.Dd kf) ^ C0 * Real.exp (-(C * (B237 kf) ^ 12))
              * Real.exp (C * (B237 kf) ^ 12)
          = (Sub69MdblBound.Dd kf) ^ C0
              * (Real.exp (-(C * (B237 kf) ^ 12)) * Real.exp (C * (B237 kf) ^ 12)) := by ring
        _ = (Sub69MdblBound.Dd kf) ^ C0 * Real.exp 0 := by
            rw [← Real.exp_add]
            congr 2
            ring
        _ = (Sub69MdblBound.Dd kf) ^ C0 := by simp
    rw [e] at h
    simpa using h
  have hCB : C * (B237 kf) ^ 12 ≤ (kf : ℝ) := CBle256 (by linarith [hC1]) hk2 hkfBig
  have hkfnn : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  calc (Sub69MdblBound.Dd kf) ^ C0 ≤ Real.exp (C * (B237 kf) ^ 12) := h2
    _ ≤ Real.exp (363 * (kf : ℝ)) :=
        Real.exp_le_exp.mpr (le_trans hCB (by linarith [hkfnn]))
    _ ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
        have hpos := Real.exp_pos (363 * (kf : ℝ))
        linarith [hpos]

/-- **`hlogJ` at `lam = (Dd kf)^C0`** (`C0 ≤ 200`, `1 ≤ C`, `kf ≥ 2^88`,
`C·Λ₁¹² ≤ kf`): Sub250 shape with `K = 8·exp(363·kf)`.  Margin recomputed
in §2 header: `(r−1)·log lam ≤ (r−1)·kf` vs available
`(360r−367)·kf + (2r−5)·log 2`. -/
theorem hlogJ256_of_Dd {C : ℝ} (hC1 : 1 ≤ C) {C0 : ℕ} (hC0 : C0 ≤ 200)
    {kf : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ)) :
    ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2
        + ((r - 1 : ℕ) : ℝ) * Real.log ((Sub69MdblBound.Dd kf) ^ C0)
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ)))) := by
  intro r hr2 _hrkf
  have hr1 : 1 ≤ r := by omega
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hkfR : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith [h]
  have hloglam : Real.log ((Sub69MdblBound.Dd kf) ^ C0) ≤ (kf : ℝ) :=
    log_Dd_pow_le256 hC0 hC1 hk88 hk2 hkfBig
  have hCB : C * (B237 kf) ^ 12 ≤ (kf : ℝ) := CBle256 (by linarith [hC1]) hk2 hkfBig
  have hcast1 : (((r - 1 : ℕ)) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
  have hcast2 : (((2 * r + 2 : ℕ)) : ℝ) = 2 * (r : ℝ) + 2 := by push_cast; ring
  have hcast3 : (((2 * r + 1 : ℕ)) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    ring
  have hlog2K : Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))
      = 363 * (kf : ℝ) + Real.log 16 := by
    have heq : (2 : ℝ) * (8 * Real.exp (363 * (kf : ℝ)))
        = 16 * Real.exp (363 * (kf : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have ht1 : ((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12)
      ≤ ((r : ℝ) + 2) * (kf : ℝ) :=
    mul_le_mul_of_nonneg_left hkfBig (by linarith [hr2R])
  have ht2 : (2 * (r : ℝ) + 2) * (C * (B237 kf) ^ 12)
      ≤ (2 * (r : ℝ) + 2) * (kf : ℝ) :=
    mul_le_mul_of_nonneg_left hCB (by linarith [hr2R])
  have ht3 : ((r : ℝ) - 1) * Real.log ((Sub69MdblBound.Dd kf) ^ C0)
      ≤ ((r : ℝ) - 1) * (kf : ℝ) :=
    mul_le_mul_of_nonneg_left hloglam (by linarith [hr2R])
  rw [hcast1, hcast2, hcast3, hlog2K, hlog16]
  have hnn1 : (0 : ℝ) ≤ ((r : ℝ) - 2) * (kf : ℝ) :=
    mul_nonneg (by linarith [hr2R]) (by linarith [hkfR])
  have hnn2 : (0 : ℝ) ≤ ((r : ℝ) - 2) * Real.log 2 :=
    mul_nonneg (by linarith [hr2R]) hlog2nn
  linarith [ht1, ht2, ht3, hnn1, hnn2, hlog2nn, hlog2le, hr2R, hkfR]

/-- **`hlogJ` at `lamGap253` is false** at every produced tuple (at `r = 2`):
`log lamGap253 ≥ kf¹⁴/1024` (via `log |S| ≥ kf¹³/2048`) exceeds the whole
`hlogJ` RHS `≤ 363·kf + 4`. -/
theorem not_hlogJ256_lamGap253 {C : ℝ} (hCnn : 0 ≤ C) {C1 : ℕ}
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ¬ (∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2
        + ((r - 1 : ℕ) : ℝ)
          * Real.log (lamGap253 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f) kf)
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) := by
  intro hJ
  have hprod0 := hprod
  obtain ⟨hk88, hk2⟩ :=
    Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hprod0.1
  have hk2lt : 2 < kf := by
    have hpow : (2 : ℝ) ^ 1 < (2 : ℝ) ^ 88 :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℕ) < 88)
    have h2kf : (2 : ℝ) < (kf : ℝ) := by
      have e : (2 : ℝ) ^ 1 = 2 := pow_one 2
      rw [e] at hpow
      linarith [hpow, hk88]
    exact_mod_cast h2kf
  have h2 := hJ 2 (le_refl 2) hk2lt
  have e5 : (((2 * 2 + 1 : ℕ)) : ℝ) = 5 := by norm_num
  have e1 : (((2 - 1 : ℕ)) : ℝ) = 1 := by norm_num
  have e6 : (((2 * 2 + 2 : ℕ)) : ℝ) = 6 := by norm_num
  rw [e5, e1, e6] at h2
  have hk1 : 1 ≤ kf := by omega
  have hlamU1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ (C1 + 2) :=
    one_le_pow₀ (Sub69MdblBound.one_le_Dd hk1)
  have hlamUpos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ (C1 + 2) := by linarith [hlamU1]
  have hSpos : 0 < (X''.image f).card := (alpha_ge252 hprod0).2
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by exact_mod_cast hSpos
  have hlogS : (kf : ℝ) ^ 13 / 2048 ≤ Real.log ((X''.image f).card : ℝ) :=
    Erdos787Analytic.Sub227ProducedScale.log_card_ge_produced227 hprod0
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith [h]
  have hloglamGap : (kf : ℝ) ^ 14 / 1024
      ≤ Real.log (lamGap253 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f) kf) := by
    have hlogeq : Real.log (lamGap253 ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
          (X''.image f) kf)
        = Real.log 2 + (kf : ℝ) * Real.log ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
          + ((2 * kf : ℕ) : ℝ) * Real.log ((X''.image f).card : ℝ) := by
      unfold lamGap253
      rw [Real.log_mul (by positivity : (2 * ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) ^ kf) ≠ 0)
        (pow_ne_zero _ hsposR.ne'),
        Real.log_mul (by norm_num) (pow_ne_zero _ hlamUpos.ne'),
        Real.log_pow ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) kf,
        Real.log_pow ((X''.image f).card : ℝ) (2 * kf)]
    have hterm : (kf : ℝ) ^ 14 / 1024
        ≤ ((2 * kf : ℕ) : ℝ) * Real.log ((X''.image f).card : ℝ) := by
      have hcast : (((2 * kf : ℕ)) : ℝ) = 2 * (kf : ℝ) := by push_cast; ring
      rw [hcast]
      have h1 : 2 * (kf : ℝ) * ((kf : ℝ) ^ 13 / 2048)
          ≤ 2 * (kf : ℝ) * Real.log ((X''.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left hlogS (by positivity)
      have e : 2 * (kf : ℝ) * ((kf : ℝ) ^ 13 / 2048) = (kf : ℝ) ^ 14 / 1024 := by ring
      linarith [h1, e]
    have hloglamUnn : (0 : ℝ) ≤ Real.log ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) :=
      Real.log_nonneg hlamU1
    have hknn : (0 : ℝ) ≤ (kf : ℝ) * Real.log ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) :=
      mul_nonneg (Nat.cast_nonneg _) hloglamUnn
    linarith [hlogeq, hterm, hlog2nn, hknn]
  have hRHSle : -(((2 : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
        - (6 : ℝ) * (C * (B237 kf) ^ 12)
        + Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))
      ≤ 363 * (kf : ℝ) + 4 := by
    have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 hk1
    have hCBnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hCnn (pow_nonneg hBnn 12)
    have hΛnn : (0 : ℝ) ≤ B237 kf + C * (B237 kf) ^ 12 + 2 := by linarith [hBnn, hCBnn]
    have hn1 : (0 : ℝ) ≤ ((2 : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12) :=
      mul_nonneg (by norm_num) (mul_nonneg hCnn (pow_nonneg hΛnn 12))
    have hn2 : (0 : ℝ) ≤ (6 : ℝ) * (C * (B237 kf) ^ 12) :=
      mul_nonneg (by norm_num) hCBnn
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16, Real.log_pow]
      push_cast
      ring
    have hlog2K : Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))
        = 363 * (kf : ℝ) + Real.log 16 := by
      have heq : (2 : ℝ) * (8 * Real.exp (363 * (kf : ℝ)))
          = 16 * Real.exp (363 * (kf : ℝ)) := by ring
      rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog2K, hlog16]
    linarith [hn1, hn2, hlog2le]
  have hbig : 363 * (kf : ℝ) + 4 < (kf : ℝ) ^ 14 / 1024 := by
    have hkf12 : (2 : ℝ) ^ 30 ≤ (kf : ℝ) ^ 12 := by
      calc (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 1056 :=
            pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ 88) ^ 12 := by rw [← pow_mul]
        _ ≤ (kf : ℝ) ^ 12 := pow_le_pow_left₀ (by positivity) hk88 12
    have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
    have hkf2ge : (kf : ℝ) ≤ (kf : ℝ) ^ 2 := by
      calc (kf : ℝ) = (kf : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (kf : ℝ) ^ 2 := pow_le_pow_right₀ hk1R (by norm_num)
    have hmul : (2 : ℝ) ^ 30 * (kf : ℝ) ^ 2 ≤ (kf : ℝ) ^ 12 * (kf : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hkf12 (pow_nonneg (Nat.cast_nonneg _) 2)
    have e : (kf : ℝ) ^ 14 = (kf : ℝ) ^ 12 * (kf : ℝ) ^ 2 := by ring
    have h2pow : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
    linarith [hmul, e, hkf2ge, hk1R, h2pow]
  push_cast at h2
  linarith [h2, hloglamGap, hRHSle, hbig, hlog2nn]

/-! ## §3. Minimal `hNum252` loss at level `k`: `2·lamU^{3k}` -/

/-- **Minimal sufficient `hNum` loss**: under the uniform modular lemma at
`lamU ≥ 1` (odd `N`), Sub252's `hNum252` inequality at level `k` holds with
`lamGap(k) = 2·lamU^{3k}` — using `pairSet(T) ≥ |T|²/lamU` where Sub253's
`hNum253` used `pairSet(T) ≥ |T|` and `|T| ≤ |S|` (loss `|S|^{2kf}`).
Proof: `midRep ≤ pairSet`, `(lamU·pairSet)^{2k-1} ≥ (|T|²)^{2k-1}`. -/
theorem hNum256_of_uniform {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) (hNodd : Odd N)
    {lamU : ℝ} (hlamUpos : 0 < lamU) (_hlamU1 : 1 ≤ lamU)
    (hUnif : ∀ V ⊆ S, (V.card : ℝ) ^ 2 ≤ lamU * pairSet241c S V) :
    ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
            * ((S.card : ℝ) * ((Tfin225 S p.1 p.2).card : ℝ) ^ k)
            * (lamU ^ k * ((Tfin225 S p.1 p.2).card : ℝ) ^ (3 * k - 2)) * (2 * lamU)
          ≤ (2 * lamU ^ (3 * k)) * (S.card : ℝ)
            * (pairSet241c S (Tfin225 S p.1 p.2)) ^ (2 * k) := by
  classical
  intro p _hp k hk1 _hkf hgap
  set T : Finset (ZMod N) := Tfin225 S p.1 p.2 with hTdef
  have hTS : T ⊆ S := fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1
  set s : ℝ := (S.card : ℝ) with hsdef
  set t : ℝ := (T.card : ℝ) with htdef
  set M : ℝ := Sub44Propagation.midRepSum44 T with hMdef
  set P : ℝ := pairSet241c S T with hPdef
  have hsposR : (0 : ℝ) < s := by rw [hsdef]; exact_mod_cast hSpos
  have hMleP : M ≤ P := midRep_le_pairSet241b hNodd hTS
  have hPt : t ^ 2 ≤ lamU * P := hUnif T hTS
  have hPnn : (0 : ℝ) ≤ P := pairSet241c_nonneg250 S T
  have htnn : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht1 : (1 : ℝ) ≤ t := by
    by_contra hlt
    have hlt' : t < 1 := lt_of_not_ge hlt
    have ht0 : T.card = 0 := by
      have h2 : T.card < 1 := by
        rw [htdef] at hlt'
        exact_mod_cast hlt'
      omega
    have hTempty : T = ∅ := Finset.card_eq_zero.mp ht0
    have hP0 : P = 0 := by
      rw [hPdef, hTempty]
      unfold pairSet241c
      simp
    rw [hP0] at hMleP
    linarith [hgap, hsposR, hMleP]
  -- `(lamU·P)^{2k-1} ≥ (t²)^{2k-1} = t^{4k-2}`
  have hkeypow : t ^ (4 * k - 2) ≤ lamU ^ (2 * k - 1) * P ^ (2 * k - 1) := by
    have h := pow_le_pow_left₀ (sq_nonneg t) hPt (2 * k - 1)
    rw [mul_pow] at h
    have e1 : (t ^ 2) ^ (2 * k - 1) = t ^ (4 * k - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    rwa [e1] at h
  have htpow : t ^ k * t ^ (3 * k - 2) = t ^ (4 * k - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hPpow : P ^ (2 * k) = P * P ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = 1 + (2 * k - 1) by omega]
    rw [pow_add, pow_one]
  have hlamnn : (0 : ℝ) ≤ lamU := hlamUpos.le
  have hmain : M * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
      ≤ P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU)) := by
    apply mul_le_mul_of_nonneg_right hMleP
    positivity
  have heqL : P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
      = s * (2 * lamU ^ (k + 1) * (t ^ (4 * k - 2) * P)) := by
    have h1 : P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
        = s * P * (2 * lamU) * lamU ^ k * (t ^ k * t ^ (3 * k - 2)) := by ring
    rw [h1, htpow, pow_succ lamU k]
    ring
  have hstep : s * (2 * lamU ^ (k + 1) * (t ^ (4 * k - 2) * P))
      ≤ s * (2 * lamU ^ (k + 1) * (lamU ^ (2 * k - 1) * P ^ (2 * k - 1) * P)) := by
    apply mul_le_mul_of_nonneg_left _ hsposR.le
    have hfactor : (0 : ℝ) ≤ 2 * lamU ^ (k + 1) * P :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlamnn _)) hPnn
    have h := mul_le_mul_of_nonneg_right hkeypow hfactor
    have e2 : (2 * lamU ^ (k + 1)) * (t ^ (4 * k - 2) * P)
        = t ^ (4 * k - 2) * (2 * lamU ^ (k + 1) * P) := by ring
    have e3 : (2 * lamU ^ (k + 1)) * (lamU ^ (2 * k - 1) * P ^ (2 * k - 1) * P)
        = (lamU ^ (2 * k - 1) * P ^ (2 * k - 1)) * (2 * lamU ^ (k + 1) * P) := by ring
    rw [e2, e3]
    exact h
  have hfinal : s * (2 * lamU ^ (k + 1) * (lamU ^ (2 * k - 1) * P ^ (2 * k - 1) * P))
      = (2 * lamU ^ (3 * k)) * s * P ^ (2 * k) := by
    have elam : lamU ^ (k + 1) * lamU ^ (2 * k - 1) = lamU ^ (3 * k) := by
      rw [← pow_add]
      congr 1
      omega
    calc s * (2 * lamU ^ (k + 1) * (lamU ^ (2 * k - 1) * P ^ (2 * k - 1) * P))
        = (2 * (lamU ^ (k + 1) * lamU ^ (2 * k - 1))) * s * (P * P ^ (2 * k - 1)) := by ring
      _ = (2 * lamU ^ (3 * k)) * s * P ^ (2 * k) := by rw [elam, ← hPpow]
  have hgoal_eq1 : M
        * ((S.card : ℝ) * ((Tfin225 S p.1 p.2).card : ℝ) ^ k)
        * (lamU ^ k * ((Tfin225 S p.1 p.2).card : ℝ) ^ (3 * k - 2)) * (2 * lamU)
      = M * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU)) := by
    simp only [hsdef, htdef, hMdef, hTdef]
    ring
  rw [hgoal_eq1]
  calc M * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
      ≤ P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU)) := hmain
    _ = s * (2 * lamU ^ (k + 1) * (t ^ (4 * k - 2) * P)) := heqL
    _ ≤ s * (2 * lamU ^ (k + 1) * (lamU ^ (2 * k - 1) * P ^ (2 * k - 1) * P)) := hstep
    _ = (2 * lamU ^ (3 * k)) * (S.card : ℝ)
          * (pairSet241c S (Tfin225 S p.1 p.2)) ^ (2 * k) := by
        rw [hfinal]

/-! ## §4. Production composition modulo `YTransfer253` + `KMInput230` -/

/-- **`AvgPairWeak231` at produced tuples modulo `YTransfer253` +
`KMInput230 C` (unused) + `hkfBig`**: no `hBad252`, no `lamGap253`,
no `hlogJ` hypothesis (the needed budget `lam ≤ K` and `hlogJ` at the
small loss `(Dd kf)^(C1+2)` are proved in §2). -/
theorem avgPairWeak256_produced_of_yTransfer {C : ℝ} (_hC : 0 < C) (hC1 : 1 ≤ C)
    (_hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {C1 : ℕ} (hC1le : C1 + 2 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1)) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ)))
    ∧ (∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2
        + ((r - 1 : ℕ) : ℝ) * Real.log ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) := by
  have hprod0 := hprod
  obtain ⟨hk88, hk2⟩ :=
    Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hprod0.1
  have hU := UniformInt253_produced_of_yTransfer hprod0 hT
  have hprod1 := hprod0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _⟩ := hprod1
  have hUnif := uniformZMod252 hf hU
  have hper : PerLevelFibrePair256 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f) :=
    perLevel_of_uniform256 hUnif
  have hlamK : (Sub69MdblBound.Dd kf) ^ (C1 + 2)
      ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
    Dd_pow_le_K256 hC1 hC1le hkfBig hprod0
  have hlampos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ (C1 + 2) :=
    pow_pos (lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd (by omega))) _
  have hSpos : 0 < (X''.image f).card := (alpha_ge252 hprod0).2
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  refine ⟨avgPairWeak256_of_perLevel hτpos hKpos hlampos hlamK hper,
    fun r hr hrkf => hlogJ256_of_Dd hC1 hC1le hk88 hk2 hkfBig r hr hrkf⟩

/-- **Bundled produced composition** replacing Sub253's
`produced253_of_yTransfer` (`hBad` + `hlogJ(lamGap253)` hypotheses):
`UniformInt252`, `MainTerm250`, `FibrePair250`, per-level fibre-pair,
budget `lam ≤ K`, `hlogJ` at the small loss, and `AvgPairWeak231`,
modulo `YTransfer253` + `KMInput230 C` (unused) + `hkfBig`. -/
theorem produced256_of_yTransfer {C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C)
    (_hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {C1 : ℕ} (hC1le : C1 + 2 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1)) :
    UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
      ∧ MainTerm250 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f)
      ∧ FibrePair250 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f)
      ∧ PerLevelFibrePair256 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f)
      ∧ (Sub69MdblBound.Dd kf) ^ (C1 + 2) ≤ 8 * Real.exp (363 * (kf : ℝ))
      ∧ (∀ r : ℕ, 2 ≤ r → r < kf →
        ((2 * r + 1 : ℕ) : ℝ) * Real.log 2
          + ((r - 1 : ℕ) : ℝ) * Real.log ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
          ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
            - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
            + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ)))))
      ∧ Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) := by
  have hprod0 := hprod
  have hU := UniformInt253_produced_of_yTransfer hprod0 hT
  obtain ⟨hmain, hequid⟩ := MainTerm_and_FibrePair_produced252 hprod0 hU
  obtain ⟨hAvg, hlogJ⟩ := avgPairWeak256_produced_of_yTransfer hC hC1 _hKM hC1le
    hkfBig hprod0 hT
  have hprod1 := hprod0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _⟩ := hprod1
  have hper : PerLevelFibrePair256 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f) :=
    perLevel_of_uniform256 (uniformZMod252 hf hU)
  exact ⟨hU, hmain, hequid, hper,
    Dd_pow_le_K256 hC1 hC1le hkfBig hprod0, hlogJ, hAvg⟩

/-! ## §5. Corrected per-level GapFibre bookkeeping (product loss) -/

/-- **Per-level GapFibre with loss sequence `lamOfK`** (D2 at level `k`
with loss `lamOfK k`); Sub250 `GapFibre250loss lam` is the case
`lamOfK ≡ lam`. -/
def PerLevelGapFibre256 {kf N : ℕ} [NeZero N] (lamOfK : ℕ → ℝ) (S : Finset (ZMod N)) : Prop :=
  ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
    ∀ k : ℕ, 1 ≤ k → k < kf →
      (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ lamOfK k * (S.card : ℝ)
          * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2),
              pairSet241c S
                (Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2)

/-- **PairStep with per-level loss** from `PerLevelGapFibre256`
(non-gap pairs by Sub241b monotonicity, `1 ≤ lamOfK k`). -/
theorem PairStepProd256_of_perLevel {kf N : ℕ} [NeZero N] {lamOfK : ℕ → ℝ}
    (hlamOfK : ∀ k, 1 ≤ k → 1 ≤ lamOfK k)
    {S : Finset (ZMod N)} (hGap : PerLevelGapFibre256 (kf := kf) lamOfK S) :
    ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
            * Fmass231 S k (Tfin225 S p.1 p.2)
          ≤ lamOfK k * (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) := by
  intro p hp k hk hkf
  by_cases hle : Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ (S.card : ℝ)
  · calc Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) :=
          PairStep_of_midRep_le_card241b S (Tfin225 S p.1 p.2) hle hk
      _ ≤ lamOfK k * (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) := by
          have h1 : (1 : ℝ) ≤ lamOfK k := hlamOfK k hk
          have hnn : (0 : ℝ) ≤ (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) :=
            mul_nonneg (Nat.cast_nonneg _) (Fmass231_nonneg241b S _ _)
          calc (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2)
              = 1 * ((S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2)) := (one_mul _).symm
            _ ≤ lamOfK k * ((S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2)) :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = lamOfK k * (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) := by ring
  · calc Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ lamOfK k * (S.card : ℝ)
          * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2),
              pairSet241c S
                (Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2) :=
          hGap p hp k hk hkf (lt_of_not_ge hle)
      _ ≤ lamOfK k * (S.card : ℝ) * Fmass231 S (k + 1) (Tfin225 S p.1 p.2) := by
          apply mul_le_mul_of_nonneg_left (sum_pairSet_le_Fmass_succ247 S (Tfin225 S p.1 p.2) k)
          exact mul_nonneg (le_trans zero_le_one (hlamOfK k hk)) (Nat.cast_nonneg _)

/-- **Product-loss cumulative form**: `midRep(T_p)^r ≤ (∏_{k=1}^{r-1} lamOfK k)
·|S|^{r-1}·F_r(T_p)` (the honest generalisation of Sub250
`PairCumLoss250`, whose product is `lam^{r-1}` for constant loss). -/
theorem PairCumProd256 {kf N : ℕ} [NeZero N] (hNodd : Odd N) {lamOfK : ℕ → ℝ}
    (hlamOfKnn : ∀ k, 0 ≤ lamOfK k) (hlamOfK : ∀ k, 1 ≤ k → 1 ≤ lamOfK k)
    (S : Finset (ZMod N)) (hGap : PerLevelGapFibre256 (kf := kf) lamOfK S)
    (p : ZMod N × ZMod N)
    (hp : p ∈ (S ×ˢ S).filter
      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S))
    (r : ℕ) (hr : 1 ≤ r) (hrkf : r ≤ kf) :
    (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ r
      ≤ (∏ k ∈ Finset.Ico 1 r, lamOfK k) * (S.card : ℝ) ^ (r - 1)
          * Fmass231 S r (Tfin225 S p.1 p.2) := by
  classical
  have hPair := PairStepProd256_of_perLevel hlamOfK hGap
  have hmnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) :=
    midRepSum44_nonneg235 _
  have hTS : Tfin225 S p.1 p.2 ⊆ S :=
    fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hmain : ∀ n : ℕ, n + 1 ≤ kf →
      (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1)
        ≤ (∏ k ∈ Finset.Ico 1 (n + 1), lamOfK k) * (S.card : ℝ) ^ n
          * Fmass231 S (n + 1) (Tfin225 S p.1 p.2) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.zero_add, Finset.Ico_self, Finset.prod_empty, pow_one, pow_zero,
        one_mul, mul_one]
      exact Fmass_one_ge235 hNodd hTS
    | succ n ih =>
      intro hn1
      have ih' := ih (by omega)
      have hstep := hPair p hp (n + 1) (by omega) (by omega)
      have hprodnn : (0 : ℝ) ≤ ∏ k ∈ Finset.Ico 1 (n + 1), lamOfK k :=
        Finset.prod_nonneg (fun k _ => hlamOfKnn k)
      have hprod_eq : ∏ k ∈ Finset.Ico 1 (n + 1 + 1), lamOfK k
          = (∏ k ∈ Finset.Ico 1 (n + 1), lamOfK k) * lamOfK (n + 1) :=
        Finset.prod_Ico_succ_top (by omega) lamOfK
      calc (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1 + 1)
          = (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1)
            * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := by rw [pow_succ]
        _ ≤ ((∏ k ∈ Finset.Ico 1 (n + 1), lamOfK k) * (S.card : ℝ) ^ n
              * Fmass231 S (n + 1) (Tfin225 S p.1 p.2))
            * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) :=
            mul_le_mul_of_nonneg_right ih' hmnn
        _ = (∏ k ∈ Finset.Ico 1 (n + 1), lamOfK k) * (S.card : ℝ) ^ n
            * (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
              * Fmass231 S (n + 1) (Tfin225 S p.1 p.2)) := by ring
        _ ≤ (∏ k ∈ Finset.Ico 1 (n + 1), lamOfK k) * (S.card : ℝ) ^ n
            * (lamOfK (n + 1) * (S.card : ℝ)
              * Fmass231 S (n + 1 + 1) (Tfin225 S p.1 p.2)) :=
            mul_le_mul_of_nonneg_left hstep
              (mul_nonneg hprodnn (pow_nonneg (Nat.cast_nonneg _) n))
        _ = (∏ k ∈ Finset.Ico 1 (n + 1 + 1), lamOfK k) * (S.card : ℝ) ^ (n + 1)
            * Fmass231 S (n + 1 + 1) (Tfin225 S p.1 p.2) := by
            rw [hprod_eq, pow_succ]
            ring
  have h := hmain n (by omega)
  have e : n + 1 - 1 = n := by omega
  rw [e]
  exact h

end Erdos787Analytic.Sub261GapFibreFix

#print axioms Erdos787Analytic.Sub261GapFibreFix.pairSet_ext256
#print axioms Erdos787Analytic.Sub261GapFibreFix.perLevel_of_uniform256
#print axioms Erdos787Analytic.Sub261GapFibreFix.avgPairWeak256_of_perLevel
#print axioms Erdos787Analytic.Sub261GapFibreFix.CBle256
#print axioms Erdos787Analytic.Sub261GapFibreFix.log_Dd_pow_le256
#print axioms Erdos787Analytic.Sub261GapFibreFix.Dd_pow_le_K256
#print axioms Erdos787Analytic.Sub261GapFibreFix.hlogJ256_of_Dd
#print axioms Erdos787Analytic.Sub261GapFibreFix.not_hlogJ256_lamGap253
#print axioms Erdos787Analytic.Sub261GapFibreFix.hNum256_of_uniform
#print axioms Erdos787Analytic.Sub261GapFibreFix.avgPairWeak256_produced_of_yTransfer
#print axioms Erdos787Analytic.Sub261GapFibreFix.produced256_of_yTransfer
#print axioms Erdos787Analytic.Sub261GapFibreFix.PairStepProd256_of_perLevel
#print axioms Erdos787Analytic.Sub261GapFibreFix.PairCumProd256
