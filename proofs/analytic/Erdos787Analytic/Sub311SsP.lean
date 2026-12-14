import Erdos787Analytic.Sub299Ss51
import Erdos787Analytic.Sub305L2Sampling

/-!
# Sub267: general-`p` Schoen--Sisask sampling (SS Thm 2.1), tree-normalised

Scratch only: `C:\Temp\opencode\sub267_ssp.lean`. No edits to `proofs/`.
Verify with `lake env lean C:\Temp\opencode\sub267_ssp.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim SS source (ss1408.tex, `thm:Lp-ap`, lines 249-252)

> Let `p ≥ 2`, `ε ∈ (0,1)` and `k ∈ ℕ` be parameters. Let `A, L, S` be
> finite subsets of an abelian group. Suppose `|A+S| ≤ K|A|`. Then there
> is a set `T ⊂ S` with `|T| ≥ 0.99 K^{-Cpk²/ε²} |S|` such that
> `‖1_A*1_L(·+t) - 1_A*1_L‖_p ≤ ε|A||L|^{1/p}` for all `t ∈ kT-kT`.

with SS normalisations (lines 240-242): `‖f‖_p^p := Σ_{x∈G}|f(x)|^p`
(counting measure, real `p ≥ 1`) and `f*g(x) := Σ_y f(y)g(x-y)`
(unnormalised convolution). SS gives **no proof** of Thm 2.1 there: it is
"a version of the main theorem of [CS]" (line 247). What SS *does* prove
from it is Thm 5.1 (`thm:Linfty-ap`, lines 512-523): apply Thm 2.1 at
`ε/2`, `p = 3log(2|L|/|M|)`, then Hölder with conjugate `q`
(`1/p+1/q=1`), using `(|L|/|M|)^{1/p} ≤ e^{1/3} < 2`.

## What is proved here

* §1-§2: tree `L^p` definitions for real `p` (`lpAvgPow267`, the average
  `𝔼‖·‖^p`), the `p=2` identification with in-tree `l2sq262`, and the
  real-`p` interpolation `𝔼‖h‖^p ≤ B^{p-2} 𝔼‖h‖²` for `‖h‖∞ ≤ B`
  (the Sub305 §1 nat-exponent lemma, now for real `p ≥ 2`).
* §3: the general-`p` Hölder pointwise step (SS Thm 5.1 proof):
  an `L^p` pair bound `𝔼‖τ_t(1_A*1_L)-1_A*1_L‖^p ≤ (epsp·a·l^{1/p})^p`
  gives `‖(1_A*1_L*1_M)(·+t)-(1_A*1_L*1_M)‖∞ ≤ epsp·a·m·(l/m)^{1/p}`.
* §4-§5: `LpSampling267`, the tree-normalised SS Thm 2.1 **statement**
  (tuple form `t = Σⱼ(bⱼ-aⱼ)`, single ambient Bohr set
  `S = bohrSet Γ₀ ρ`, doubling `|A+S| ≤ K|A|`, density budget
  `C0·p·k²·log(2K)/epsp² + 1 ≤ Dexp`, the `+1` absorbing `0.99`), and
  `ssSampling267`: **modulo `LpSampling267` exactly**, the SS Thm 5.1
  output `Ss51Output264` at `p = 3log(2/η)`, `η = |M|/|L|`, with the
  explicit density exponent
  `Dexp267 = C0·p·k²·log(2K)/(ε/2)² + 1`, plus `km85_of_ssSampling267`
  feeding Sub298's `exists_km85_of_ss51_output264` under its exact
  hypothesis `2·Dexp + 4log2 ≤ D263` (Sub292 consumption, via Sub298 §4:
  density `|T| ≥ e^{-Dexp}|B|` ⟹ `2log(2|B|/|T|)+2log2 ≤ 2Dexp+4log2`).
* §6: the **unconditional corrected** general-`p` sampling
  (`exists_good_corrected_Lp267`): Sub305's spectrum-Bohr `L²` core +
  §2 interpolation, at the explicit crude budget
  `(|Γ₀| + 16/(a·eps2²))·log(10/min(ρ,eps2/2)) ≤ Dexp` under the key
  relation `eps2²·2^{p-2} ≤ epsp^p`.
* §7: quantified budget obstructions: (i) for the subgroup family
  `A=L` a subgroup, every valid general-`p` exponent satisfies
  `Dexp ≥ log K` whenever `epsp ≤ 1` (so `C0·p ≳ 1`; at `p=2` this is
  Sub305's `2C0 ≥ 1`); (ii) at the explicit KM-scale family
  `a=2^{-r}, K=2^r, p=2, epsp=eps2=1/2, Γ₀=0, ρ=2, C0=1/2, k=1`,
  `r ≥ 5`, the crude corrected budget of §6 **strictly exceeds** the
  whole Sub292 allowance `2·Dexp267 + 4log2` — the exact inequality
  `DcorrCrude ≤ 2·Dexp267 + 4log2` that §6 would need to feed Sub292
  fails there. Hence the unconditional spectrum+interpolation route
  does **not** discharge the KM budget; the remaining input is exactly
  SS Thm 2.1 (`LpSampling267`), i.e. the Croot--Sisask probabilistic
  argument quoted but not proved in ss1408.

Tree conversion (report §2): SS `1_A*1_L^{SS} = |G|·P` for tree
`P = convExp (indFun263 A) (indFun263 L)`, and SS
`‖τ_tP^{SS}-P^{SS}‖_p^p = |G|^{p+1}·lpAvgPow267(τ_tP-P) p`, so SS's
bound `≤ epsp|A||L|^{1/p}` is exactly
`lpAvgPow267(τ_tP-P) p ≤ epsp^p·a^p·l`, `a=|A|/|G|`, `l=|L|/|G|`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub305L2Sampling

namespace Erdos787Analytic.Sub311SsP

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Tree `L^p` averages for real `p` -/

/-- Tree `L^p` power average `𝔼_x‖f x‖^p` for real `p` (rpow), the
tree analogue of SS's counting `‖f‖_p^p = Σ|f|^p` (see header). -/
noncomputable def lpAvgPow267 (f : G → ℂ) (p : ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ p

/-- Tree `L^p` average norm `(𝔼‖f‖^p)^{1/p}`. -/
noncomputable def lpAvg267 (f : G → ℂ) (p : ℝ) : ℝ :=
  (lpAvgPow267 f p) ^ (1 / p)

theorem lpAvgPow267_nonneg267 (f : G → ℂ) (p : ℝ) : 0 ≤ lpAvgPow267 f p := by
  unfold lpAvgPow267
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- At `p = 2` the tree `L^p` power average is `l2sq262`. -/
theorem lpAvgPow267_two267 (f : G → ℂ) :
    lpAvgPow267 f (2 : ℝ) = l2sq262 f := by
  unfold lpAvgPow267 l2sq262
  congr 1
  exact Finset.sum_congr rfl fun x _ => Real.rpow_two _

/-! ## §2. Real-`p` interpolation from `L²` -/

/-- **Interpolation (real `p ≥ 2`)**: if `‖h‖∞ ≤ B` then
`𝔼‖h‖^p ≤ B^{p-2}·𝔼‖h‖²` (rpow). Termwise `‖h‖^p = ‖h‖^{p-2}‖h‖²`
and `‖h‖^{p-2} ≤ B^{p-2}`. This is the bound
`‖τ_tf-f‖_p^p ≤ (2‖f‖∞)^{p-2}‖τ_tf-f‖₂²` of Sub305 §1, for real `p`. -/
theorem lpAvgPow267_le_of_bound267 {h : G → ℂ} {B p : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x, ‖h x‖ ≤ B) (hp : (2 : ℝ) ≤ p) :
    lpAvgPow267 h p ≤ B ^ (p - 2) * l2sq262 h := by
  classical
  have hp0 : (0 : ℝ) < p := by linarith
  have hterm : ∀ x : G, ‖h x‖ ^ p ≤ B ^ (p - 2) * ‖h x‖ ^ 2 := by
    intro x
    by_cases hu0 : ‖h x‖ = 0
    · rw [hu0]
      simp [Real.zero_rpow hp0.ne']
    · have hu : 0 < ‖h x‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      have hsplit : ‖h x‖ ^ p = ‖h x‖ ^ (p - 2) * ‖h x‖ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hu]
        congr 1
        ring
      have hle : ‖h x‖ ^ (p - 2) ≤ B ^ (p - 2) :=
        Real.rpow_le_rpow hu.le (hbound x) (by linarith)
      calc ‖h x‖ ^ p = ‖h x‖ ^ (p - 2) * ‖h x‖ ^ (2 : ℝ) := hsplit
        _ ≤ B ^ (p - 2) * ‖h x‖ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hu.le _)
        _ = B ^ (p - 2) * ‖h x‖ ^ 2 := by rw [Real.rpow_two]
  have hGnn : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ :=
    inv_nonneg.mpr (by positivity)
  calc lpAvgPow267 h p
      = (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖h x‖ ^ p := rfl
    _ ≤ (Fintype.card G : ℝ)⁻¹ *
          (∑ x, B ^ (p - 2) * ‖h x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) hGnn
    _ = B ^ (p - 2) * l2sq262 h := by
        unfold l2sq262
        rw [← Finset.mul_sum]
        ring

/-! ## §3. Pair sup bound and the general-`p` Hölder step -/

theorem norm_indFun263_le_one267 (S : Finset G) (x : G) :
    ‖indFun263 S x‖ ≤ 1 := by
  unfold indFun263
  split_ifs <;> simp

theorem sum_norm_indFun263267 (A : Finset G) :
    (∑ x, ‖indFun263 A x‖) = (A.card : ℝ) := by
  have hterm : ∀ x : G, ‖indFun263 A x‖ = if x ∈ A then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [indFun263, hx]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
    Finset.univ_inter]
  simp

/-- Tree pair convolution sup bound: `‖1_A*1_L‖∞ ≤ |A|/|G|`
(triangle inequality; `‖1_L‖ ≤ 1`, `Σ_y‖1_A y‖ = |A|`). -/
theorem norm_convExp_ind_le267 (A L : Finset G) (x : G) :
    ‖convExp (indFun263 A) (indFun263 L) x‖ ≤
      (A.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  have hGnn : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ :=
    inv_nonneg.mpr (by positivity)
  have hnormInv : ‖((Fintype.card G : ℂ))⁻¹‖ = (Fintype.card G : ℝ)⁻¹ := by simp
  have htri : ‖convExp (indFun263 A) (indFun263 L) x‖ ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ y, ‖indFun263 A y‖ * ‖indFun263 L (x - y)‖ := by
    unfold convExp
    rw [norm_mul, hnormInv]
    refine mul_le_mul_of_nonneg_left ?_ hGnn
    refine le_trans (norm_sum_le _ _) ?_
    exact Finset.sum_le_sum fun y _ => by rw [norm_mul]
  refine le_trans htri ?_
  have hsumle : (∑ y, ‖indFun263 A y‖ * ‖indFun263 L (x - y)‖) ≤
      ∑ y, ‖indFun263 A y‖ := by
    refine Finset.sum_le_sum fun y _ => ?_
    calc ‖indFun263 A y‖ * ‖indFun263 L (x - y)‖
        ≤ ‖indFun263 A y‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_indFun263_le_one267 L (x - y))
            (norm_nonneg _)
      _ = ‖indFun263 A y‖ := mul_one _
  rw [sum_norm_indFun263267] at hsumle
  refine le_trans (mul_le_mul_of_nonneg_left hsumle hGnn) ?_
  rw [div_eq_mul_inv, mul_comm]

/-- Difference sup bound for the pair: `‖τ_tP - P‖∞ ≤ 2a`. -/
theorem norm_pair_diff_le267 (A L : Finset G) (t x : G) :
    ‖convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x‖ ≤
      2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) := by
  calc ‖convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x‖
      ≤ ‖convExp (indFun263 A) (indFun263 L) (x + t)‖ +
          ‖convExp (indFun263 A) (indFun263 L) x‖ := norm_sub_le _ _
    _ ≤ ((A.card : ℝ) / (Fintype.card G : ℝ)) +
          ((A.card : ℝ) / (Fintype.card G : ℝ)) :=
        add_le_add (norm_convExp_ind_le267 A L (x + t))
          (norm_convExp_ind_le267 A L x)
    _ = 2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) := by ring

/-- Normalisation algebra for Hölder: with `p,q` conjugate,
`|G|⁻¹·(|G|·A)^{1/p}·|M|^{1/q} = A^{1/p}·(|M|/|G|)^{1/q}`. -/
theorem rpow_holder_normalize267 {Gn Mm A p q : ℝ} (hGn : 0 < Gn)
    (hMm : 0 ≤ Mm) (hA : 0 ≤ A) (hpq : p.HolderConjugate q) :
    Gn⁻¹ * (Gn * A) ^ (1 / p) * Mm ^ (1 / q) =
      A ^ (1 / p) * (Mm / Gn) ^ (1 / q) := by
  have hconj : (1 : ℝ) / p + 1 / q = 1 := by
    have h := hpq.one_div_add_one_div
    simpa using h
  have hGn_eq : Gn⁻¹ * Gn ^ (1 / p) = (Gn ^ (1 / q))⁻¹ := by
    calc Gn⁻¹ * Gn ^ (1 / p)
        = Gn ^ (-1 : ℝ) * Gn ^ (1 / p) := by rw [Real.rpow_neg_one]
      _ = Gn ^ (-1 + 1 / p) := by rw [← Real.rpow_add hGn]
      _ = Gn ^ (-(1 / q)) := by
          congr 1
          linarith [hconj]
      _ = (Gn ^ (1 / q))⁻¹ := Real.rpow_neg hGn.le _
  calc Gn⁻¹ * (Gn * A) ^ (1 / p) * Mm ^ (1 / q)
      = (Gn⁻¹ * Gn ^ (1 / p)) * (A ^ (1 / p) * Mm ^ (1 / q)) := by
        rw [Real.mul_rpow hGn.le hA]
        ring
    _ = A ^ (1 / p) * (Mm / Gn) ^ (1 / q) := by
        rw [hGn_eq, Real.div_rpow hMm hGn.le, div_eq_mul_inv]
        ring

/-- **General-`p` Hölder step** (SS Thm 5.1 proof, lines 517-520):
for conjugate `p,q`, the pointwise difference of `P*1_{Mset}` is at
most `lpAvg267(τ_tP-P) p · (|Mset|/|G|)^{1/q}`. Proof: the difference
is `convExp (τ_tP-P) 1_{Mset}` at `x` (reindex `y ↦ y+t`, as in
Sub299 §2), triangle inequality, finite Hölder
(`Real.inner_le_Lp_mul_Lq_of_nonneg`), `Σ_y‖1_{Mset}(x-y)‖^q = |Mset|`,
and `rpow_holder_normalize267`. -/
theorem norm_convExp_pair_diff_le267 {P : G → ℂ} {Mset : Finset G}
    {p q : ℝ} (hpq : p.HolderConjugate q) {t x : G} :
    ‖convExp P (indFun263 Mset) (x + t) - convExp P (indFun263 Mset) x‖ ≤
      lpAvg267 (fun y => P (y + t) - P y) p *
        (((Mset.card : ℝ) / (Fintype.card G : ℝ)) ^ (1 / q)) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hNnn : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
  have heq : convExp P (indFun263 Mset) (x + t) - convExp P (indFun263 Mset) x =
      convExp (fun y => P (y + t) - P y) (indFun263 Mset) x := by
    have hre : (∑ y, P y * indFun263 Mset (x + t - y)) =
        ∑ y, P (y + t) * indFun263 Mset (x - y) := by
      rw [← Equiv.sum_comp (Equiv.addRight t)
        (fun y => P y * indFun263 Mset (x + t - y))]
      refine Finset.sum_congr rfl fun y _ => ?_
      show P (y + t) * indFun263 Mset (x + t - (y + t)) =
        P (y + t) * indFun263 Mset (x - y)
      rw [show x + t - (y + t) = x - y by abel]
    calc convExp P (indFun263 Mset) (x + t) - convExp P (indFun263 Mset) x
        = (Fintype.card G : ℂ)⁻¹ *
            ∑ y, (P (y + t) - P y) * indFun263 Mset (x - y) := by
          unfold convExp
          rw [hre, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sub_mul]
      _ = convExp (fun y => P (y + t) - P y) (indFun263 Mset) x := rfl
  rw [heq]
  have hnormInv : ‖((Fintype.card G : ℂ))⁻¹‖ = (Fintype.card G : ℝ)⁻¹ := by simp
  have htri : ‖convExp (fun y => P (y + t) - P y) (indFun263 Mset) x‖ ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ y, ‖P (y + t) - P y‖ * ‖indFun263 Mset (x - y)‖ := by
    unfold convExp
    rw [norm_mul, hnormInv]
    refine mul_le_mul_of_nonneg_left ?_ hNnn
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun y _ => ?_
    rw [norm_mul]
  have hqpos : 0 < q := hpq.symm.pos
  have hsumInd : (∑ y, ‖indFun263 Mset (x - y)‖ ^ q) = (Mset.card : ℝ) := by
    have hterm : ∀ y : G, ‖indFun263 Mset (x - y)‖ ^ q =
        if x - y ∈ Mset then (1 : ℝ) else 0 := by
      intro y
      by_cases hy : x - y ∈ Mset <;> simp [indFun263, hy, Real.zero_rpow hqpos.ne']
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    have hreindex : (∑ y, if x - y ∈ Mset then (1 : ℝ) else 0) =
        ∑ z, if z ∈ Mset then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun y => rfl)
    rw [hreindex, Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun y => ‖P (y + t) - P y‖)
    (g := fun y => ‖indFun263 Mset (x - y)‖)
    (fun y _ => norm_nonneg _) (fun y _ => norm_nonneg _)
  rw [hsumInd] at hholder
  have hsumDiff : (∑ y, ‖P (y + t) - P y‖ ^ p) =
      (Fintype.card G : ℝ) * lpAvgPow267 (fun y => P (y + t) - P y) p := by
    unfold lpAvgPow267
    rw [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]
  refine le_trans htri ?_
  calc (Fintype.card G : ℝ)⁻¹ *
        ∑ y, ‖P (y + t) - P y‖ * ‖indFun263 Mset (x - y)‖
      ≤ (Fintype.card G : ℝ)⁻¹ *
          ((∑ y, ‖P (y + t) - P y‖ ^ p) ^ (1 / p) *
            ((Mset.card : ℝ) ^ (1 / q))) :=
        mul_le_mul_of_nonneg_left hholder hNnn
    _ = lpAvg267 (fun y => P (y + t) - P y) p *
          (((Mset.card : ℝ) / (Fintype.card G : ℝ)) ^ (1 / q)) := by
        rw [hsumDiff]
        unfold lpAvg267
        have hnorm := rpow_holder_normalize267
          (Gn := (Fintype.card G : ℝ)) (Mm := (Mset.card : ℝ))
          (A := lpAvgPow267 (fun y => P (y + t) - P y) p)
          hG (by positivity) (lpAvgPow267_nonneg267 _ _) hpq
        calc (Fintype.card G : ℝ)⁻¹ *
              (((Fintype.card G : ℝ) *
                  lpAvgPow267 (fun y => P (y + t) - P y) p) ^ (1 / p) *
                (Mset.card : ℝ) ^ (1 / q))
            = (Fintype.card G : ℝ)⁻¹ *
                ((Fintype.card G : ℝ) *
                  lpAvgPow267 (fun y => P (y + t) - P y) p) ^ (1 / p) *
                (Mset.card : ℝ) ^ (1 / q) := by ring
          _ = lpAvgPow267 (fun y => P (y + t) - P y) p ^ (1 / p) *
                (((Mset.card : ℝ) / (Fintype.card G : ℝ)) ^ (1 / q)) :=
              hnorm

/-! ## §4. Root conversion and the `η^{-1/p}` factor -/

/-- Root form of the powered `L^p` bound: `lpAvgPow ≤ epsp^p·a^p·l`
implies `lpAvg267 ≤ epsp·a·l^{1/p}`. -/
theorem lpAvg267_le_of_pow_le267 {h : G → ℂ} {p epsp a l : ℝ}
    (hp : 0 < p) (he : 0 ≤ epsp) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hbound : lpAvgPow267 h p ≤ epsp ^ p * a ^ p * l) :
    lpAvg267 h p ≤ epsp * a * l ^ (1 / p) := by
  have e1 : (epsp ^ p) ^ (1 / p) = epsp := by
    rw [one_div]
    exact Real.rpow_rpow_inv he hp.ne'
  have e2 : (a ^ p) ^ (1 / p) = a := by
    rw [one_div]
    exact Real.rpow_rpow_inv ha hp.ne'
  unfold lpAvg267
  calc (lpAvgPow267 h p) ^ (1 / p)
      ≤ (epsp ^ p * a ^ p * l) ^ (1 / p) :=
        Real.rpow_le_rpow (lpAvgPow267_nonneg267 h p) hbound
          (div_nonneg zero_le_one hp.le)
    _ = epsp * a * l ^ (1 / p) := by
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg he _)
              (Real.rpow_nonneg ha _)) hl,
          Real.mul_rpow (Real.rpow_nonneg he _) (Real.rpow_nonneg ha _),
          e1, e2]

/-- Factor algebra: `l^{1/p}·m^{1/q} = m·(l/m)^{1/p}` for conjugate
`p,q`, `m > 0` (since `1 - 1/p = 1/q`). -/
theorem rpow_one_div_mul267 {l m p q : ℝ} (hm : 0 < m) (hl : 0 ≤ l)
    (hpq : p.HolderConjugate q) :
    l ^ (1 / p) * m ^ (1 / q) = m * (l / m) ^ (1 / p) := by
  have hconj : (1 : ℝ) / p + 1 / q = 1 := by
    have h := hpq.one_div_add_one_div
    simpa using h
  have hm_eq : m ^ (1 / q) = m / m ^ (1 / p) := by
    have hexp : (1 : ℝ) / q = 1 - 1 / p := by linarith [hconj]
    calc m ^ (1 / q) = m ^ (1 - 1 / p) := by rw [hexp]
      _ = m ^ (1 : ℝ) / m ^ (1 / p) := Real.rpow_sub hm 1 (1 / p)
      _ = m / m ^ (1 / p) := by rw [Real.rpow_one]
  rw [hm_eq, Real.div_rpow hl hm.le, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-! ## §5. `LpSampling267`: tree SS Thm 2.1 (statement), and `ssSampling267` -/

/-- **Tree-normalised SS Thm 2.1** (`thm:Lp-ap`, ss1408.tex:249-252;
statement only — ss1408 quotes it from CS and gives no proof there).
Single ambient set `S = bohrSet Γ₀ ρ`, tuple conclusion for
`t = ∑ⱼ(bⱼ-aⱼ)`, powered tree bound
`lpAvgPow267(τ_t(1_A*1_L)-1_A*1_L) p ≤ epsp^p·a^p·l`
(SS conversion in header), density budget
`C0·p·k²·log(2K)/epsp² + 1 ≤ Dexp` (SS `0.99·K^{-Cpk²/ε²}` at
`C=C0`, the `+1` absorbing `0.99` and `log K ≤ log(2K)`). -/
def LpSampling267 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A L : Finset G}
    (p epsp K C0 Dexp : ℝ) (kk : ℕ) : Prop :=
  (0 : ℝ) < C0 → 1 ≤ K → 2 ≤ p → 0 < epsp → epsp ≤ 1 →
  (bohrSet Γ₀ ρ).Nonempty →
  ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ) →
  C0 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1 ≤ Dexp →
  ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
    Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
    ∀ a b : Fin kk → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
      lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L)
          (x + ∑ j, (b j - a j)) -
        convExp (indFun263 A) (indFun263 L) x) p ≤
        epsp ^ p * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ p) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))

set_option maxHeartbeats 800000 in
/-- **`ssSampling267`: SS Thm 5.1 output modulo `LpSampling267`.**
At `p = 3log(2/η)`, `η = |M|/|L| ≤ 1`, `epsp = ε/2`, the general-`p`
Hölder step (§3) with the root conversion (§4) and Sub305's factor
`(η⁻¹)^{1/p} < 2` gives `Ss51Output264` with the explicit density
exponent `Dexp267 = C0·p·k²·log(2K)/(ε/2)² + 1`. This is exactly the
input consumed by Sub298/Sub292 with allowance
`2·Dexp267 + 4log2 ≤ D263` (see `km85_of_ssSampling267`). -/
theorem ssSampling267 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A M L : Finset G} (hρ : 0 ≤ ρ)
    {ε K C0 η p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC0 : 0 < C0)
    (hM : M.Nonempty) (hL : L.Nonempty)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hpdef : p = 3 * Real.log (2 / η))
    (hηle : (M.card : ℝ) ≤ (L.card : ℝ)) (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    {kk : ℕ}
    (hSS : LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      p (ε / 2) K C0
      (C0 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / (ε / 2) ^ 2 + 1) kk) :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L) kk ε
      (C0 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / (ε / 2) ^ 2 + 1) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL0 : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hL
  have hM0 : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hM
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef, div_le_one hL0]
    exact hηle
  have h2η : (2 : ℝ) ≤ 2 / η := by
    rw [le_div_iff₀ hηpos]
    linarith [hη1]
  have hlogη : Real.log 2 ≤ Real.log (2 / η) :=
    Real.log_le_log (by norm_num) h2η
  have hlog2gt : (2 : ℝ) / 3 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hp2 : (2 : ℝ) ≤ p := by
    rw [hpdef]
    linarith [hlogη, hlog2gt]
  have hppos : 0 < p := by linarith
  have hp1 : (1 : ℝ) < p := by linarith
  set q : ℝ := Real.conjExponent p with hqdef
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  set l0 : ℝ := (L.card : ℝ) / (Fintype.card G : ℝ) with hl0def
  set m0 : ℝ := (M.card : ℝ) / (Fintype.card G : ℝ) with hm0def
  have ha0nn : 0 ≤ a0 := by rw [ha0def]; positivity
  have hl0nn : 0 ≤ l0 := by rw [hl0def]; positivity
  have hm0pos : 0 < m0 := by rw [hm0def]; positivity
  have hepsppos : 0 < ε / 2 := by linarith
  have hepsple1 : ε / 2 ≤ 1 := by linarith
  obtain ⟨T, hTsub, hTne, hdens, hpair⟩ :=
    hSS hC0 hK1 hp2 hepsppos hepsple1 ⟨0, zero_mem_bohrSet hρ⟩ hdbl le_rfl
  -- The SS factor `(l/m)^{1/p} = (η⁻¹)^{1/p} < 2` at `p = 3log(2/η)`.
  have hlm : l0 / m0 = η⁻¹ := by
    rw [hl0def, hm0def, hηdef]
    field_simp [hM0.ne', hL0.ne', hG.ne']
  have hfac : (l0 / m0) ^ (1 / p) ≤ 2 := by
    rw [hlm, hpdef, one_div]
    exact (rpow_inv_lt_two266 hηpos hη1).le
  refine ⟨T, hTsub, hTne, hdens, fun a b ha hb x => ?_⟩
  set s : G := ∑ j, (b j - a j) with hsdef
  have hpairpow := hpair a b ha hb
  have hroot : lpAvg267 (fun y => convExp (indFun263 A) (indFun263 L) (y + s) -
        convExp (indFun263 A) (indFun263 L) y) p ≤
      (ε / 2) * a0 * l0 ^ (1 / p) :=
    lpAvg267_le_of_pow_le267 hppos hepsppos.le ha0nn hl0nn hpairpow
  have hholder := norm_convExp_pair_diff_le267
    (P := convExp (indFun263 A) (indFun263 L)) (Mset := M) hpq (t := s) (x := x)
  rw [triple_eq_pair265 A M L (x + s), triple_eq_pair265 A M L x]
  refine le_trans hholder ?_
  have hstep1 : lpAvg267 (fun y => convExp (indFun263 A) (indFun263 L) (y + s) -
        convExp (indFun263 A) (indFun263 L) y) p * m0 ^ (1 / q) ≤
      ((ε / 2) * a0 * l0 ^ (1 / p)) * m0 ^ (1 / q) :=
    mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hm0pos.le _)
  refine le_trans hstep1 ?_
  have hfacEq : ((ε / 2) * a0 * l0 ^ (1 / p)) * m0 ^ (1 / q) =
      (ε / 2) * a0 * (m0 * (l0 / m0) ^ (1 / p)) := by
    have h := rpow_one_div_mul267 hm0pos hl0nn hpq
    calc ((ε / 2) * a0 * l0 ^ (1 / p)) * m0 ^ (1 / q)
        = (ε / 2) * a0 * (l0 ^ (1 / p) * m0 ^ (1 / q)) := by ring
      _ = (ε / 2) * a0 * (m0 * (l0 / m0) ^ (1 / p)) := by rw [h]
  rw [hfacEq]
  calc (ε / 2) * a0 * (m0 * (l0 / m0) ^ (1 / p))
      ≤ (ε / 2) * a0 * (m0 * 2) := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hepsppos.le ha0nn)
        exact mul_le_mul_of_nonneg_left hfac hm0pos.le
    _ = ε * (a0 * m0) := by ring

set_option maxHeartbeats 800000 in
/-- **KM Lemma 8.5 form modulo `LpSampling267`**: `ssSampling267`
feeds Sub298's `exists_km85_of_ss51_output264` verbatim, under its
exact allowance `2·Dexp267 + 4log2 ≤ D263` (the Sub292 `hD263`
consumption via Sub298 §4 density ⟹ log algebra). -/
theorem km85_of_ssSampling267 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    {A M L : Finset G} (hM : M.Nonempty) (hL : L.Nonempty)
    {ε ν η D263 : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hMleL : (M.card : ℝ) ≤ (L.card : ℝ))
    (hνle : ν ≤ ε * Real.sqrt η)
    {kk : ℕ} (hdecay2 : 2 * (1 / 2 : ℝ) ^ kk ≤ ε * Real.sqrt η)
    {K C0 : ℝ} (hC0 : 0 < C0) (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    (hSS : LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      (3 * Real.log (2 / η)) (ε / 2) K C0
      (C0 * (3 * Real.log (2 / η)) * (kk : ℝ) ^ 2 * Real.log (2 * K) /
        (ε / 2) ^ 2 + 1) kk)
    (hD263bd : 2 * (C0 * (3 * Real.log (2 / η)) * (kk : ℝ) ^ 2 *
        Real.log (2 * K) / (ε / 2) ^ 2 + 1) + 4 * Real.log 2 ≤ D263) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ) (T X : Finset G) (z : G),
      T ⊆ bohrSet Γ₀ ρ ∧ X = T.image (· - z) ∧ z ∈ T ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + 4 * D263 ∧
      (((ρ * ν * (1 / 2 : ℝ) ^ 2) /
          (1000000 * (Γ₀.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
      (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
      (∀ γ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
            ‖fourierCoeff (densityOfSubset X) ψ‖),
        ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          4 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      (∀ x : G,
        ‖convExp (iterConv (densityOfSubset X) kk)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (T.card : ℝ)) +
        2 * Real.log 2 ≤ D263) := by
  have hεpos : 0 < ε := by
    by_contra hc
    have hεeq : ε = 0 := le_antisymm (le_of_not_gt hc) hε0
    rw [hεeq, zero_mul] at hdecay2
    have hkkpos : (0 : ℝ) < (1 / 2 : ℝ) ^ kk := by positivity
    linarith [hdecay2, hkkpos]
  have h51 := ssSampling267 hρ0.le hεpos hε1 hC0 hM hL hηdef rfl hMleL hK1
    hdbl hSS
  exact exists_km85_of_ss51_output264 hρ0 hρ2 hreg hdpos hM hL hε0 hν0 hν1
    hηdef hνle hdecay2 h51 hD263bd

/-! ## §6. Unconditional corrected general-`p` sampling (spectrum + interpolation) -/

set_option maxHeartbeats 1600000 in
/-- **Corrected unconditional general-`p` sampling** (single-shift):
Sub305's corrected `L²` core (`l2Sampling266_crude_budget266`) at
`eps2`, lifted to `L^p` by §2 interpolation with `B = 2a` (§3), under
the key relation `eps2²·2^{p-2} ≤ epsp^p`. Density budget is the
explicit crude `(|Γ₀| + 16/(a·eps2²))·log(10/min(ρ,eps2/2)) ≤ Dexp`.
At the SS choice `epsp = ε/2`, `p = 3log(2/η)` one may take
`eps2² = epsp^p/2^{p-2}`, making the crude budget
`≍ (2^{p+2}/(a·epsp^p))·log(1/eps2)` — see §7(ii) for the quantified
failure against Sub292's allowance. -/
theorem exists_good_corrected_Lp267 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {p epsp eps2 Dexp : ℝ} (hp : (2 : ℝ) ≤ p) (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    (he20 : 0 < eps2) (he21 : eps2 ≤ 1)
    (hkey : eps2 ^ 2 * (2 : ℝ) ^ (p - 2) ≤ epsp ^ p)
    (hDexp : (((Γ₀.card : ℝ) +
        16 / (((A.card : ℝ) / (Fintype.card G : ℝ)) * eps2 ^ 2)) *
        Real.log (10 / min ρ (eps2 / 2))) ≤ Dexp) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ t ∈ T, lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) p ≤
        epsp ^ p * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ p) *
          ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  set l0 : ℝ := (L.card : ℝ) / (Fintype.card G : ℝ) with hl0def
  have ha0pos : 0 < a0 := by rw [ha0def]; positivity
  have hl0nn : 0 ≤ l0 := by rw [hl0def]; positivity
  obtain ⟨T, hTsub, hTne, hdens, hbound2⟩ :=
    l2Sampling266_crude_budget266 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      hA hρ0 hρ2 he20 he21 hDexp
  refine ⟨T, hTsub, hTne, hdens, fun t ht => ?_⟩
  have hdiffbound : ∀ x : G,
      ‖convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x‖ ≤ 2 * a0 :=
    fun x => norm_pair_diff_le267 A L t x
  have hinterp := lpAvgPow267_le_of_bound267 (B := 2 * a0) (p := p)
    (by positivity) hdiffbound hp
  refine le_trans hinterp ?_
  have htarget : (eps2 * a0 * Real.sqrt l0) ^ 2 = eps2 ^ 2 * a0 ^ 2 * l0 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hl0nn]
  have hle2 : l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) ≤ eps2 ^ 2 * a0 ^ 2 * l0 := by
    exact le_trans (hbound2 t ht) (le_of_eq htarget)
  have hpow_eq : (2 * a0) ^ (p - 2) * (eps2 ^ 2 * a0 ^ 2 * l0) =
      (eps2 ^ 2 * (2 : ℝ) ^ (p - 2)) * (a0 ^ p * l0) := by
    have ha2 : a0 ^ (p - 2) * a0 ^ 2 = a0 ^ p := by
      have h1 : a0 ^ (2 : ℕ) = a0 ^ (2 : ℝ) := by
        rw [Real.rpow_two]
      calc a0 ^ (p - 2) * a0 ^ 2 = a0 ^ (p - 2) * a0 ^ (2 : ℝ) := by rw [h1]
        _ = a0 ^ ((p - 2) + 2) := by rw [← Real.rpow_add ha0pos]
        _ = a0 ^ p := by congr 1; ring
    calc (2 * a0) ^ (p - 2) * (eps2 ^ 2 * a0 ^ 2 * l0)
        = (eps2 ^ 2 * (2 : ℝ) ^ (p - 2)) * ((a0 ^ (p - 2) * a0 ^ 2) * l0) := by
          rw [Real.mul_rpow (by norm_num) ha0pos.le]
          ring
      _ = (eps2 ^ 2 * (2 : ℝ) ^ (p - 2)) * (a0 ^ p * l0) := by rw [ha2]
  calc (2 * a0) ^ (p - 2) * l2sq262
        (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x)
      ≤ (2 * a0) ^ (p - 2) * (eps2 ^ 2 * a0 ^ 2 * l0) :=
        mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg (by positivity) _)
    _ = (eps2 ^ 2 * (2 : ℝ) ^ (p - 2)) * (a0 ^ p * l0) := hpow_eq
    _ ≤ epsp ^ p * (a0 ^ p * l0) :=
        mul_le_mul_of_nonneg_right hkey
          (mul_nonneg (Real.rpow_nonneg ha0pos.le _) hl0nn)
    _ = epsp ^ p * a0 ^ p * l0 := by ring

/-! ## §7. Budget obstructions -/

/-- Pair convolution for a subgroup `A` (closed under subtraction),
`L = A`: `1_A*1_A` (tree) is `a·1_A`. (Extracted from Sub305 §3.) -/
theorem convExp_ind_self_of_subgroup267 {A : Finset G} (hAne : A.Nonempty)
    (hAsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A) (z : G) :
    convExp (indFun263 A) (indFun263 A) z =
      if z ∈ A then (((A.card : ℝ) / (Fintype.card G : ℝ)) : ℂ) else 0 := by
  classical
  have h0A : (0 : G) ∈ A := by
    obtain ⟨a, ha⟩ := hAne
    simpa using hAsub a ha a ha
  have hAneg : ∀ x ∈ A, -x ∈ A := by
    intro x hx
    simpa using hAsub 0 h0A x hx
  have hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A := by
    intro x hx y hy
    have h := hAsub x hx (-y) (hAneg y hy)
    rwa [sub_neg_eq_add] at h
  have hterm : ∀ y : G, indFun263 A y * indFun263 A (z - y) =
      if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0 := by
    intro y
    by_cases hy : y ∈ A
    · by_cases hz : z ∈ A
      · have hzy : z - y ∈ A := hAsub z hz y hy
        simp [indFun263, hy, hz, hzy]
      · have hzy : z - y ∉ A := by
          intro hzy
          apply hz
          have hmem : y + (z - y) ∈ A := hAadd y hy (z - y) hzy
          rwa [show y + (z - y) = z by abel] at hmem
        simp [indFun263, hy, hz, hzy]
    · simp [indFun263, hy]
  have hsum_eq : (∑ y, indFun263 A y * indFun263 A (z - y)) =
      ∑ y, if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun y _ => hterm y
  have ha0def : ((A.card : ℝ) / (Fintype.card G : ℝ)) =
      (A.card : ℂ) / (Fintype.card G : ℂ) := by push_cast; ring
  calc convExp (indFun263 A) (indFun263 A) z
      = ((Fintype.card G : ℂ))⁻¹ *
          (∑ y, indFun263 A y * indFun263 A (z - y)) := rfl
    _ = ((Fintype.card G : ℂ))⁻¹ *
          (∑ y, if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0) := by rw [hsum_eq]
    _ = if z ∈ A then (((A.card : ℝ) / (Fintype.card G : ℝ)) : ℂ) else 0 := by
        by_cases hz : z ∈ A
        · rw [if_pos hz]
          have hsum : (∑ y, if (z ∈ A ∧ y ∈ A) then (1 : ℂ) else 0) =
              (A.card : ℂ) := by
            simp [hz, Finset.sum_ite_mem, Finset.univ_inter]
          rw [hsum, ha0def]
          rw [div_eq_mul_inv, mul_comm]
        · rw [if_neg hz]
          simp [hz]

/-- For `s ∉ A`, the `L^p` translation defect of the subgroup pair is
exactly `2·a^{p}·a` (`a = |A|/|G|`): the difference is `±a` on the
disjoint supports `A ⊎ (A - s)`-preimages. -/
theorem lpAvgPow267_pair_diff_of_notMem267 {A : Finset G} (hAne : A.Nonempty)
    (hAsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A) {p : ℝ} (hp : 0 < p)
    {s : G} (hs : s ∉ A) :
    lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 A) (x + s) -
        convExp (indFun263 A) (indFun263 A) x) p =
      2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ p) *
        ((A.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  have ha0pos : 0 < a0 := by rw [ha0def]; positivity
  have hPval : ∀ z : G, convExp (indFun263 A) (indFun263 A) z =
      if z ∈ A then ((a0 : ℝ) : ℂ) else 0 := by
    intro z
    rw [convExp_ind_self_of_subgroup267 hAne hAsub z]
    by_cases hz : z ∈ A <;> simp [hz, ha0def]
  have hterm : ∀ x : G,
      ‖convExp (indFun263 A) (indFun263 A) (x + s) -
          convExp (indFun263 A) (indFun263 A) x‖ ^ p =
        (if x ∈ A then a0 ^ p else 0) + (if x + s ∈ A then a0 ^ p else 0) := by
    intro x
    have hnotboth : ¬ (x ∈ A ∧ x + s ∈ A) := by
      rintro ⟨hx, hxs⟩
      apply hs
      have hmem : (x + s) - x ∈ A := hAsub (x + s) hxs x hx
      rwa [show (x + s) - x = s by abel] at hmem
    by_cases hx : x ∈ A <;> by_cases hxs : x + s ∈ A
    · exact (hnotboth ⟨hx, hxs⟩).elim
    · rw [hPval, hPval, if_neg hxs, if_pos hx]
      have hnorm : ‖(0 : ℂ) - ((a0 : ℝ) : ℂ)‖ = a0 := by
        simp [Complex.norm_real, abs_of_nonneg ha0pos.le]
      rw [hnorm]
      simp [hx, hxs, Real.zero_rpow hp.ne']
    · rw [hPval, hPval, if_pos hxs, if_neg hx]
      have hnorm : ‖((a0 : ℝ) : ℂ) - 0‖ = a0 := by
        simp [Complex.norm_real, abs_of_nonneg ha0pos.le]
      rw [hnorm]
      simp [hx, hxs, Real.zero_rpow hp.ne']
    · rw [hPval, hPval, if_neg hxs, if_neg hx]
      simp [hx, hxs, Real.zero_rpow hp.ne']
  have hsum1 : (∑ x, (if x ∈ A then a0 ^ p else (0 : ℝ))) =
      (A.card : ℝ) * a0 ^ p := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : (∑ x, (if x + s ∈ A then a0 ^ p else (0 : ℝ))) =
      (A.card : ℝ) * a0 ^ p := by
    have h := Fintype.sum_equiv (Equiv.addRight s)
      (fun x => if x + s ∈ A then a0 ^ p else (0 : ℝ))
      (fun z => if z ∈ A then a0 ^ p else (0 : ℝ)) (fun x => rfl)
    rw [h, hsum1]
  calc lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 A) (x + s) -
          convExp (indFun263 A) (indFun263 A) x) p
      = (Fintype.card G : ℝ)⁻¹ *
          (∑ x, ((if x ∈ A then a0 ^ p else 0) + (if x + s ∈ A then a0 ^ p else 0))) := by
        unfold lpAvgPow267
        congr 1
        exact Finset.sum_congr rfl fun x _ => hterm x
    _ = (Fintype.card G : ℝ)⁻¹ * (2 * (A.card : ℝ) * a0 ^ p) := by
        rw [Finset.sum_add_distrib, hsum1, hsum2]
        ring
    _ = 2 * a0 ^ p * a0 := by
        calc (Fintype.card G : ℝ)⁻¹ * (2 * (A.card : ℝ) * a0 ^ p)
            = 2 * a0 ^ p * ((A.card : ℝ) / (Fintype.card G : ℝ)) := by
              rw [div_eq_mul_inv]
              ring
          _ = 2 * a0 ^ p * a0 := by rw [← ha0def]

/-- **Subgroup lower bound, general `p`**: for `A = L` a subgroup,
`Γ₀ = ∅`, `ρ = 0`, `K = |G|/|A|`, `epsp ≤ 1`, every valid exponent
obeys `Dexp ≥ log K` (good 1-tuples `b-a₀` lie in `A` since
`epsp^p ≤ 1 < 2`). Hence `LpSampling267` at `kk=1` is false whenever
its budget `C0·p·log(2K)/epsp² + 1 < log K` — in particular the SS
absolute constant must satisfy `C0·p ≳ 1` (at `p=2`: Sub305's
`2C0 ≥ 1`). -/
theorem not_lpSampling267_of_subgroup267 {A : Finset G} (hAne : A.Nonempty)
    (hAsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A)
    {p epsp K C0 Dexp : ℝ} (hp : (2 : ℝ) ≤ p) (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    (hKdef : K = (Fintype.card G : ℝ) / (A.card : ℝ))
    (hC0 : 0 < C0)
    (hDexpdef : Dexp = C0 * p * (1 : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1)
    (hlt : Dexp < Real.log K) :
    ¬ LpSampling267 (Γ₀ := (∅ : Finset (AddChar G ℂ))) (ρ := 0)
        (A := A) (L := A) p epsp K C0 Dexp 1 := by
  classical
  intro hsub
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  have ha0pos : 0 < a0 := by rw [ha0def]; positivity
  have hKpos : 0 < K := by rw [hKdef]; positivity
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef, one_le_div hA0]
    exact_mod_cast Finset.card_le_card (Finset.subset_univ A)
  have hB : bohrSet (∅ : Finset (AddChar G ℂ)) 0 = Finset.univ := by
    ext x
    simp [mem_bohrSet]
  have hBne : (bohrSet (∅ : Finset (AddChar G ℂ)) 0).Nonempty := by
    rw [hB]; exact ⟨0, Finset.mem_univ 0⟩
  have hsumset : sumset265 A (bohrSet (∅ : Finset (AddChar G ℂ)) 0) =
      Finset.univ := by
    rw [hB]
    ext z
    simp only [sumset265, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, iff_true]
    obtain ⟨a, ha⟩ := hAne
    exact ⟨(a, z - a), ha, by simp⟩
  have hdbl : ((sumset265 A (bohrSet (∅ : Finset (AddChar G ℂ)) 0)).card : ℝ) ≤
      K * (A.card : ℝ) := by
    rw [hsumset, Finset.card_univ, hKdef, div_mul_cancel₀ _ hA0.ne']
  have hbud : C0 * p * ((1 : ℕ) : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1 ≤
      Dexp := by
    rw [hDexpdef]
    simp
  obtain ⟨T, _hTsub, hTne, hdens, hpair⟩ :=
    hsub hC0 hK1 hp he0 he1 hBne hdbl hbud
  obtain ⟨a0T, ha0T⟩ := hTne
  have hppos : (0 : ℝ) < p := by linarith
  have hepsp_pow_le : epsp ^ p ≤ 1 :=
    Real.rpow_le_one he0.le he1 hppos.le
  have hTdiff : ∀ b ∈ T, b - a0T ∈ A := by
    intro b hb
    by_contra hs
    have hbnd := hpair (fun _ => a0T) (fun _ => b) (fun _ => ha0T) (fun _ => hb)
    have hbnd' : lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 A)
          (x + (b - a0T)) - convExp (indFun263 A) (indFun263 A) x) p ≤
        epsp ^ p * a0 ^ p * a0 := by
      simpa [Fin.sum_univ_one, ha0def] using hbnd
    rw [lpAvgPow267_pair_diff_of_notMem267 hAne hAsub hppos hs] at hbnd'
    have hXpos : (0 : ℝ) < a0 ^ p * a0 :=
      mul_pos (Real.rpow_pos_of_pos ha0pos _) ha0pos
    have hbnd2 : (2 : ℝ) * (a0 ^ p * a0) ≤ epsp ^ p * (a0 ^ p * a0) := by
      have h := hbnd'
      ring_nf at h ⊢
      linarith [h]
    have hXle : epsp ^ p * (a0 ^ p * a0) ≤ a0 ^ p * a0 := by
      calc epsp ^ p * (a0 ^ p * a0) ≤ 1 * (a0 ^ p * a0) :=
            mul_le_mul_of_nonneg_right hepsp_pow_le hXpos.le
        _ = a0 ^ p * a0 := one_mul _
    linarith [hbnd2, hXle, hXpos]
  have hTcardle : (T.card : ℝ) ≤ (A.card : ℝ) := by
    have himage : T.image (· - a0T) ⊆ A := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hTdiff b hb
    have hcardimage : (T.image (· - a0T)).card = T.card :=
      Finset.card_image_of_injective _
        (fun a b hab => by
          have h2 := congrArg (· + a0T) hab
          simpa using h2)
    calc (T.card : ℝ) = ((T.image (· - a0T)).card : ℝ) := by rw [hcardimage]
      _ ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card himage
  have hBcard : ((bohrSet (∅ : Finset (AddChar G ℂ)) 0).card : ℝ) =
      (Fintype.card G : ℝ) := by
    rw [hB, Finset.card_univ]
  rw [hBcard] at hdens
  have hexple : Real.exp (-Dexp) ≤ Real.exp (-Real.log K) := by
    have hle1 : Real.exp (-Dexp) ≤ (A.card : ℝ) / (Fintype.card G : ℝ) := by
      rw [le_div_iff₀ hG]
      exact le_trans hdens hTcardle
    refine le_trans hle1 (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log hKpos, hKdef, inv_div]
  have hle2 := Real.exp_le_exp.mp hexple
  linarith [hlt, hle2]

theorem nat_lt_two_pow267 (n : ℕ) : (n : ℝ) < (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      rw [pow_succ]
      push_cast
      nlinarith [ih, h1, hpos]

/-- **Concrete budget gap** (pure reals): at
`a = 2^{-r}`, `K = 2^r`, `p = 2`, `epsp = eps2 = 1/2`, `Γ₀ = ∅`
(card `0`), `ρ = 2`, `C0 = 1/2`, `k = 1`, `r ≥ 5`, the crude corrected
budget `(|Γ₀| + 16/(a·eps2²))·log(10/min(ρ,eps2/2))` of §6 strictly
exceeds the entire Sub292 allowance `2·Dexp267 + 4log2` with
`Dexp267 = C0·p·log(2K)/epsp² + 1`. So the inequality
`DcorrCrude ≤ 2·Dexp267 + 4log2` needed for §6 to feed Sub292 fails
on this family (LHS `= 64·2^r·log40`, RHS `≤ 8r + 14`). -/
theorem dcorrCrude267_gt_allowed267 {r : ℕ} (hr : 5 ≤ r) :
    2 * ((1 / 2 : ℝ) * 2 * Real.log (2 * (2 : ℝ) ^ r) / (1 / 2 : ℝ) ^ 2 + 1) +
        4 * Real.log 2 <
      ((0 : ℝ) + 16 / ((1 / (2 : ℝ) ^ r) * (1 / 2 : ℝ) ^ 2)) *
        Real.log (10 / min (2 : ℝ) ((1 / 2 : ℝ) / 2)) := by
  have hlog40 : Real.log (10 / min (2 : ℝ) ((1 / 2 : ℝ) / 2)) =
      Real.log 40 := by
    norm_num
  have hlog40ge1 : (1 : ℝ) ≤ Real.log 40 := by
    have hexp1 : Real.exp 1 ≤ 40 :=
      le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  have hlog2le : Real.log 2 ≤ 1 :=
    le_trans Real.log_two_lt_d9.le (by norm_num)
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogK : Real.log (2 * (2 : ℝ) ^ r) = ((r : ℝ) + 1) * Real.log 2 := by
    have heq : (2 : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + 1) := by
      rw [pow_succ]
      ring
    rw [heq, Real.log_pow]
    push_cast
    ring
  have hcrude_eq : ((0 : ℝ) + 16 / ((1 / (2 : ℝ) ^ r) * (1 / 2 : ℝ) ^ 2)) *
        Real.log (10 / min (2 : ℝ) ((1 / 2 : ℝ) / 2)) =
      64 * (2 : ℝ) ^ r * Real.log 40 := by
    rw [hlog40]
    field_simp [pow_ne_zero r (show (2 : ℝ) ≠ 0 by norm_num)]
    ring
  rw [hcrude_eq]
  have hmul : ((r : ℝ) + 1) * Real.log 2 ≤ (r : ℝ) + 1 := by
    calc ((r : ℝ) + 1) * Real.log 2 ≤ ((r : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left hlog2le (by positivity)
      _ = (r : ℝ) + 1 := mul_one _
  have hallowed_le : 2 * ((1 / 2 : ℝ) * 2 * Real.log (2 * (2 : ℝ) ^ r) /
        (1 / 2 : ℝ) ^ 2 + 1) + 4 * Real.log 2 ≤ 8 * (r : ℝ) + 14 := by
    have heq : (1 / 2 : ℝ) * 2 * (((r : ℝ) + 1) * Real.log 2) /
        (1 / 2 : ℝ) ^ 2 = 4 * (((r : ℝ) + 1) * Real.log 2) := by ring
    rw [hlogK, heq]
    linarith [hmul, hlog2le]
  have hpow32 : (32 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hpowr : (r : ℝ) < (2 : ℝ) ^ r := nat_lt_two_pow267 r
  have hL : 64 * (2 : ℝ) ^ r ≤ 64 * (2 : ℝ) ^ r * Real.log 40 :=
    le_mul_of_one_le_right (by positivity) hlog40ge1
  refine lt_of_le_of_lt hallowed_le ?_
  linarith [hpowr, hpow32, hL]

end Erdos787Analytic.Sub311SsP

#print axioms Erdos787Analytic.Sub311SsP.norm_convExp_pair_diff_le267
#print axioms Erdos787Analytic.Sub311SsP.ssSampling267
#print axioms Erdos787Analytic.Sub311SsP.km85_of_ssSampling267
#print axioms Erdos787Analytic.Sub311SsP.exists_good_corrected_Lp267
#print axioms Erdos787Analytic.Sub311SsP.not_lpSampling267_of_subgroup267
#print axioms Erdos787Analytic.Sub311SsP.dcorrCrude267_gt_allowed267
