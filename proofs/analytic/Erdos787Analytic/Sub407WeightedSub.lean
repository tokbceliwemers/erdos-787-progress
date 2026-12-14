import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub402WeightedAt
import Erdos787Analytic.Sub227ProducedScale
import Erdos787Analytic.Sub317Sampling

/-!
# Sub407 (scratch): subfamily reduction for `WeightedAt`, dichotomy, and
the pair-energy estimate attempt

Scratch only: `C:\Temp\opencode\sub407_weightedsub.lean`. No edits to
`proofs/`, `verify_all.py`, `README`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub407_weightedsub.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict (read the defs first!)

* `pairEnergy38 S r y` (TuranConflict:12122-12124) is **not**
  `Σ_w r_{E_y}(w)²`.  Verbatim:
  `(((extSet38 S r y) ×ˢ (extSet38 S r y)).filter
    (fun p => ∃ z ∈ S, p.1 + p.2 = z + z)).card`,
  i.e. `e_y = Σ_{t ∈ 2S} r_{E_y}(t)` (`pairEnergy38_eq_sum_rep_twoS`),
  a **first-power** partial representation sum over `2S38 S`.
  Hence the assignment's suggested Cauchy step
  `e_y·|E_y+E_y| ≥ |E_y|⁴` is **false** in general: for
  `S = {0,1,3}` in `ZMod 7`, `r = 0`, one has `|E| = 3`, `e = 3`,
  `|E+E| = 6`, and `3·6 = 18 < 81 = 3⁴`
  (`not_card_pow_four407` below, from the in-tree values at
  TuranConflict:12396-12425).  The in-tree CS that does exist
  (`addEnergy_ge_of_small_doubling`, TuranConflict:12329) bounds the
  **total** additive energy `Σ_t r_E(t)²`, and the partial-energy
  comparison `Σ_{t∈2S} r_E(t)² ≤ |E|·e_y`
  (`sum_sq_rep_twoS_le_card_mul_pairEnergy38`, :12352) goes the
  wrong way for lower-bounding `e_y` (its own docstring says so).

* `tau44 τ₁ K r = τ₁/(2K)^(r-1)` (TuranConflict:14059), so `τ(r) ≥ 1`
  is false in general (`not_one_le_tau44_407`: `τ₁=1, K=8, r=2`
  gives `1/16`).  What is true and used: for `1 ≤ r`,
  `2·tau44 τ₁ K (r+1) = tau44 τ₁ K r / K`
  (`two_mul_tau44_succ407`), which is exactly the identification of
  the `WeightedAt` left side `(2 * tau44 … (r+1))·|G|` with
  `τ(r)|G|/F` in Handoff403 §4.

* The produced `N` bound goes the **opposite** way from the
  assignment's guess: Sub227 `log_card_ge_produced227` gives
  `log|S| ≥ kf^13/2048` at produced tuples, and `|S| ≤ N`, hence
  `exp(kf^13/2048) ≤ N` (`exp_le_N407_of_produced` below).  Since
  `F = 8·exp(363·kf)` and `kf^13/2048 ≫ 363·kf` at produced scale
  (`2^88 ≤ kf` from `ThresholdData`), `2N ≤ F/4`-type bounds are
  false; `τ(r)²·F ≥ 2N` is not available either.

* What **is** true unconditionally for every `y` is the diagonal
  bound `|E_y| ≤ e_y` (`card_extSet38_le_pairEnergy38`,
  TuranConflict:12209; pairs `(a,a)`, `a∈E_y⊆S`, land in `2S`).
  Consequently `e_y ≥ 2|E_y|²/F` holds at every `y` with
  `|E_y| ≤ F/2` (`pairEnergy407_ge_of_card_le_half`), with **no**
  produced hypotheses.  This is sharp in general (the `ZMod 7`
  example has `e = |E|`, all off-diagonal sums outside `2S`).

## Proved here

1. `weighted_bound407_of_subfamily` (core estimate) and
   `weightedAt407_of_subfamily`: if at every produced tuple and
   every `1 ≤ r < kf` there is `H ⊆ G = goodPrefixes S τ r` with
   `Σ_{y∈H}|E_y| ≥ τ(r)|G|/2` and `e_y ≥ 2|E_y|²/F` on `H`, then
   `WeightedAt kf` (antecedents verbatim from
   Sub366Bridge.WeightedAt:122-157, packaged as
   `Sub209Hp1Prod.ProducedTuple209` exactly as in Sub402 §2).
2. `subfamily_or_violation407` (pure dichotomy, generic `m, e`),
   `subfamily_or_violation407_tau` (specialised: `|E_y| ≥ τ(r)` on
   `G` via `Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes`,
   TuranConflict:14173; failure branch: violating fibre mass
   `> τ(r)|G|/2`), and `not_violation407_of_...` consequences.
3. Estimate attempt: diagonal bound + small-fibre pointwise bound
   (above), CS counterexample, `τ(r) ≥ 1` counterexample, and
   `exp(kf^13/2048) ≤ N` at produced tuples.
4. `weightedAt407_uncond`: `WeightedAt kf` modulo **exactly** the
   named small-fibre mass hypothesis `hsmall` (stated verbatim in
   the theorem): the fibres with `|E_y| ≤ F/2` carry
   `≥ τ(r)|G|/2` of the `Σ|E_y|` mass at every produced tuple,
   `1 ≤ r < kf`.  Equivalently (`weightedAt407_of_not_violation407`)
   modulo the violating-mass bound.  Neither follows from the
   produced hypotheses, `LpSampling267` (Sub317, proved at
   `C0 = 4096001`), or `Ss51Output264` by any in-tree theorem
   (cf. Sub402 §4: sampling gives convolution invariance, not a
   pointwise-in-`A` pair-count transfer; here not even that —
   the needed input is about the `ZMod N` fibres `E_y`).

So `WeightedAt` is reduced to a single explicit fibre-mass
statement; it is **not** proved unconditionally.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub407WeightedSub

set_option maxRecDepth 8192

/-! ## §0. The `tau44` identification in `WeightedAt` -/

/-- For `1 ≤ r`: `2 * tau44 τ₁ K (r+1) = tau44 τ₁ K r / K`.
This is the algebra identifying the `WeightedAt` left side
`(2 * tau44 (tau1Canon S) F (r+1)) * |G|` (Sub366Bridge:145-151)
with `τ(r)|G|/F` (Handoff403 §4).  Uses `two_mul_K_mul_tau44_succ_succ`
form (TuranConflict:14078) in the `r = s+1` case. -/
theorem two_mul_tau44_succ407 {tau1 K : ℝ} (hK : K ≠ 0) {r : ℕ} (hr : 1 ≤ r) :
    2 * Sub44Propagation.tau44 tau1 K (r + 1)
      = Sub44Propagation.tau44 tau1 K r / K := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h2K : (2 : ℝ) * K ≠ 0 := mul_ne_zero (by norm_num) hK
  have hpow : ∀ n : ℕ, ((2 : ℝ) * K) ^ n ≠ 0 := fun n => pow_ne_zero n h2K
  unfold Sub44Propagation.tau44
  simp only [show s + 1 + 1 - 1 = s + 1 from rfl, show s + 1 - 1 = s from rfl]
  rw [pow_succ]
  field_simp [hpow s]

/-! ## §1. Core subfamily estimate -/

/-- **Core estimate**: a subfamily `H ⊆ G` with
`Σ_{y∈H}|E_y| ≥ τ(r)|G|/2` and `e_y ≥ 2|E_y|²/K` on `H` gives the
`WeightedAt` bound `(2·τ(r+1))|G| ≤ Σ_{y∈G} e_y/|E_y|`
(the rest of `G` is dropped by nonnegativity).  `K` is `F` in the
application.  No hypothesis on `τ₁` is needed beyond `0 < K`
(the `|E_y| = 0` terms are `0/0 = 0` in `ℝ` and satisfy the
per-term bound trivially). -/
theorem weighted_bound407_of_subfamily {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {tau1 K : ℝ} (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    {H : Finset (Fin r → ZMod N)}
    (hHsub : H ⊆ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r)
    (hmass : Sub44Propagation.tau44 tau1 K r
        * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) / 2
      ≤ ∑ y ∈ H, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
    (hpt : ∀ y ∈ H, 2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)) :
    (2 * Sub44Propagation.tau44 tau1 K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  set G : Finset (Fin r → ZMod N) :=
    goodPrefixes S (Sub44Propagation.tau44 tau1 K) r with hGdef
  have hid : 2 * Sub44Propagation.tau44 tau1 K (r + 1)
      = Sub44Propagation.tau44 tau1 K r / K :=
    two_mul_tau44_succ407 hK.ne' hr
  have hterm_nonneg : ∀ y ∈ G, (0 : ℝ)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    fun y _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsumHle : (∑ y ∈ H, ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ G, ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hHsub
      (fun y hyG _ => hterm_nonneg y hyG)
  have hptterm : ∀ y ∈ H,
      2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / K
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    by_cases hc : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) = 0
    · rw [hc]
      simp
    · have hcpos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc)
      have heq : 2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / K
          = (2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
        field_simp [hc]
      rw [heq]
      exact (div_le_div_iff_of_pos_right hcpos).mpr (hpt y hy)
  have heqsum : (∑ y ∈ H, 2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / K)
      = (2 / K) * ∑ y ∈ H, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  have hsumHge : (2 / K)
        * (∑ y ∈ H, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ H, ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    rw [← heqsum]
    exact Finset.sum_le_sum hptterm
  have hmass2 : Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / K
      ≤ (2 / K) * ∑ y ∈ H, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hmass
      (show (0 : ℝ) ≤ 2 / K by positivity)
    have heq : (2 / K)
          * (Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / 2)
        = Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / K := by
      field_simp [hK.ne']
    rwa [heq] at hmul
  have htarget : (2 * Sub44Propagation.tau44 tau1 K (r + 1)) * (G.card : ℝ)
      = Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / K := by
    rw [hid]
    ring
  rw [htarget]
  -- `hmass` was stated with `G` unfolded; `set` already folded it.
  exact le_trans hmass2 (le_trans hsumHge hsumHle)

/-- **`WeightedAt` from the subfamily hypothesis at every produced
tuple.**  The subfamily hypothesis is stated with
`Sub209Hp1Prod.ProducedTuple209` (Sub209:598-617), which is verbatim
the antecedent list of `Sub366Bridge.WeightedAt` (Sub366:122-144);
the proof constructs the tuple from the `WeightedAt` intros
exactly as in Sub366 `counting_restricted` (Sub366:168-171) and
Sub402 `weightedAt287_of_counting287`. -/
theorem weightedAt407_of_subfamily {kf : ℕ}
    (hsub : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        ∃ H : Finset (Fin r → ZMod N),
          H ⊆ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r ∧
          Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) r
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) / 2
            ≤ ∑ y ∈ H,
                ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) ∧
          ∀ y ∈ H,
            2 * ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) ^ 2
                / (8 * Real.exp (363 * (kf : ℝ)))
              ≤ ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)) :
    Sub366Bridge.WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  obtain ⟨H, hHsub, hmass, hpt⟩ := hsub hprod r hr1 hrkf
  exact weighted_bound407_of_subfamily (by positivity) hr1 hHsub hmass hpt

/-! ## §2. The dichotomy -/

/-- **Pure dichotomy** (generic): for `G` a finset, masses `m` and
energies `e`, either the "good" subfamily
`H = {y ∈ G : e_y ≥ 2·m_y²/K}` carries `≥ τ|G|/2` mass, or the
violating fibres carry `> τ|G|/2` mass — provided the total mass
`Σ_G m ≥ τ|G|` (on good prefixes this is `|E_y| ≥ τ(r)`, see
`subfamily_or_violation407_tau`).  No nonnegativity of `m` is
needed: the filter partition identity
`Finset.sum_filter_add_sum_filter_not` is unconditional. -/
theorem subfamily_or_violation407 {α : Type*} {G : Finset α} {m e : α → ℝ}
    {K tau : ℝ}
    (htotal : tau * (G.card : ℝ) ≤ ∑ y ∈ G, m y) :
    (∃ H : Finset α, H ⊆ G ∧ tau * (G.card : ℝ) / 2 ≤ ∑ y ∈ H, m y
      ∧ ∀ y ∈ H, 2 * (m y) ^ 2 / K ≤ e y)
    ∨ (tau * (G.card : ℝ) / 2
      < ∑ y ∈ G.filter (fun y => ¬ (2 * (m y) ^ 2 / K ≤ e y)), m y) := by
  classical
  set Hgood : Finset α := G.filter (fun y => 2 * (m y) ^ 2 / K ≤ e y) with hHgood
  by_cases hmass : tau * (G.card : ℝ) / 2 ≤ ∑ y ∈ Hgood, m y
  · exact Or.inl ⟨Hgood, Finset.filter_subset _ _, hmass,
      fun y hy => (Finset.mem_filter.mp hy).2⟩
  · right
    push Not at hmass
    have hpart := Finset.sum_filter_add_sum_filter_not G
      (fun y => 2 * (m y) ^ 2 / K ≤ e y) m
    -- Bad filter in the goal is `G.filter (fun y => ¬ P y)`; the
    -- lemma's is `G.filter (fun a => ¬ P a)` — defeq/same term.
    linarith [hpart, htotal, hmass]

/-- **Specialised dichotomy** at a good-prefix level: with
`τ = tau44 tau1 K`, `G = goodPrefixes S τ r`, `m_y = |E_y|`,
`e_y = pairEnergy38 S r y`, either a subfamily as in
`weighted_bound407_of_subfamily` exists, or the fibres violating
`e_y ≥ 2|E_y|²/K` carry `> τ(r)|G|/2` mass.  Total mass uses
`|E_y| ≥ τ(r)` on `G`
(`Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes`). -/
theorem subfamily_or_violation407_tau {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {tau1 K : ℝ} {r : ℕ} (hr : 1 ≤ r) :
    (∃ H : Finset (Fin r → ZMod N),
      H ⊆ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r ∧
      Sub44Propagation.tau44 tau1 K r
          * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) / 2
        ≤ ∑ y ∈ H, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ∧
      ∀ y ∈ H,
        2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K
          ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ))
    ∨ (Sub44Propagation.tau44 tau1 K r
          * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ) / 2
        < ∑ y ∈ (goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).filter
            (fun y => ¬ (2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K
              ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ))),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
  classical
  have htotal : Sub44Propagation.tau44 tau1 K r
        * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hsum : Sub44Propagation.tau44 tau1 K r
          * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
        = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          Sub44Propagation.tau44 tau1 K r := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    exact Finset.sum_le_sum (fun y hy =>
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
  exact subfamily_or_violation407 htotal

/-! ## §3. Pair-energy estimate attempt (what is true, what is false) -/

/-- **Diagonal bound**: `|E_y| ≤ e_y` for every `y` (wrapper for
`Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38`,
TuranConflict:12209).  This is the only unconditional pointwise
lower bound available for `pairEnergy38 = Σ_{t∈2S} r_{E_y}(t)`. -/
theorem card_le_pairEnergy407 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (y : Fin r → ZMod N) :
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S r y

/-- **Pointwise subfamily estimate for small fibres**: if
`|E_y| ≤ K/2` then `e_y ≥ 2|E_y|²/K`, from the diagonal bound
alone (`e_y ≥ |E_y| ≥ 2|E_y|²/K`).  No produced hypotheses. -/
theorem pairEnergy407_ge_of_card_le_half {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {K : ℝ} (hK : 0 < K) {r : ℕ}
    (y : Fin r → ZMod N)
    (hcle : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ K / 2) :
    2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  have hcnn : (0 : ℝ) ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    Nat.cast_nonneg _
  have h2 : 2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
      ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * K := by
    calc 2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
        = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          * (2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by ring
      _ ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * K :=
          mul_le_mul_of_nonneg_left (by linarith [hcle]) hcnn
  have h3 : 2 * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K
      ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    (div_le_iff₀ hK).mpr h2
  exact le_trans h3 (card_le_pairEnergy407 S r y)

/-- **The suggested CS step is false for the actual definition.**
The claimed inequality `|E|⁴ ≤ e_y·|E+E|` (which would follow if
`e_y` were `Σ_w r_E(w)²`) fails at `S = {0,1,3}` in `ZMod 7`,
`r = 0`, `y` empty: `|E| = 3`, `e = 3`, `|E+E| = 6`, `3⁴ = 81 > 18`.
Values are the in-tree `sub38CounterS7_*` lemmas
(TuranConflict:12396-12425). -/
theorem not_card_pow_four407 {y : Fin 0 → ZMod 7} :
    ¬ (((Sub38ExtensionEnergy.extSet38 Sub38ExtensionEnergy.sub38CounterS7 0 y).card : ℝ) ^ 4
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 Sub38ExtensionEnergy.sub38CounterS7 0 y : ℕ) : ℝ)
        * (((Sub38ExtensionEnergy.sub38CounterS7
            + Sub38ExtensionEnergy.sub38CounterS7).card : ℝ))) := by
  intro h
  rw [Sub38ExtensionEnergy.sub38CounterS7_card_extSet38_zero,
    Sub38ExtensionEnergy.sub38CounterS7_pairEnergy38_zero,
    Sub38ExtensionEnergy.sub38CounterS7_add_card] at h
  norm_num at h

/-- The partial-energy CS comparison goes the **wrong way**
(wrapper for `Sub38ExtensionEnergy.sum_sq_rep_twoS_le_card_mul_pairEnergy38`,
TuranConflict:12352): `Σ_{t∈2S} r_{E_y}(t)² ≤ |E_y|·e_y`.  Combined
with the total-energy CS (`|E|⁴ ≤ |E+E|·Σ_t r_E(t)²`) it lower-bounds
nothing about `e_y`, since most of `Σ_t r_E(t)²` may sit outside `2S`
(the `ZMod 7` example: total energy `> ` partial sum `3`). -/
theorem sum_sq_rep_twoS407_le {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (y : Fin r → ZMod N) :
    (∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
        ((Sub11Energy.repCount (Sub38ExtensionEnergy.extSet38 S r y)
          (Sub38ExtensionEnergy.extSet38 S r y) t : ℝ)) ^ 2)
      ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
  Sub38ExtensionEnergy.sum_sq_rep_twoS_le_card_mul_pairEnergy38 S r y

/-- **`τ(r) ≥ 1` is false**: `tau44 1 8 2 = 1/16`.  (In the
application `τ(r) = τ₁/(2F)^(r-1)` with `F = 8·exp(363·kf)` decays
geometrically in `r`; it is `≥ 1` at most at small levels.) -/
theorem not_one_le_tau44_407 :
    ¬ ∀ (tau1 K : ℝ), 0 < tau1 → 0 < K → ∀ r : ℕ, 1 ≤ r →
      (1 : ℝ) ≤ Sub44Propagation.tau44 tau1 K r := by
  intro h
  have h12 := h 1 8 one_pos (by norm_num) 2 (by norm_num)
  simp only [Sub44Propagation.tau44] at h12
  norm_num at h12

/-- **Produced `N` is huge, not `≤ F`-scale**: at produced tuples,
`exp(kf^13/2048) ≤ N` (Sub227 `log_card_ge_produced227`:
`log|S| ≥ kf^13/2048`, plus `|S| ≤ N`).  Since `kf^13/2048 ≫ 363·kf`
for `2^88 ≤ kf`, bounds of the form `2N ≤ F/4` or `τ(r)²F ≥ 2N`
with `F = 8·exp(363·kf)` go the wrong way and cannot be discharged
from the produced hypotheses. -/
theorem exp_le_N407_of_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    Real.exp ((kf : ℝ) ^ 13 / 2048) ≤ (N : ℝ) := by
  classical
  have hlog := Erdos787Analytic.Sub227ProducedScale.log_card_ge_produced227 hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    hXpne, _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hXppos : (0 : ℝ) < (Xp.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXpne
  have hX''pos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
  have hSposNat : 0 < (X''.image f).card := by
    rw [Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)]
    exact_mod_cast hX''pos
  have hSpos : (0 : ℝ) < ((X''.image f).card : ℝ) := by exact_mod_cast hSposNat
  have hSleN : ((X''.image f).card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ (X''.image f)
    rw [ZMod.card N] at h
    exact_mod_cast h
  calc Real.exp ((kf : ℝ) ^ 13 / 2048)
      ≤ Real.exp (Real.log ((X''.image f).card : ℝ)) :=
        Real.exp_le_exp.mpr hlog
    _ = ((X''.image f).card : ℝ) := Real.exp_log hSpos
    _ ≤ (N : ℝ) := hSleN

/-! ## §4. `WeightedAt` modulo the exact remaining fibre-mass hypothesis -/

/-- **`WeightedAt kf` modulo exactly `hsmall`**: at every produced
tuple and every `1 ≤ r < kf`, the *small* fibres
`{y ∈ G : |E_y| ≤ F/2}` (`F = 8·exp(363·kf)`) carry
`≥ τ(r)|G|/2` of the `Σ|E_y|` mass.  On those fibres the pointwise
estimate `e_y ≥ 2|E_y|²/F` is the diagonal bound
(`pairEnergy407_ge_of_card_le_half`), so §1 applies with
`H` = the small-fibre filter.  `hsmall` is **not** proved here and
does not follow from the produced hypotheses (in particular not
from `exp(kf^13/2048) ≤ N` — small fibres are the ones that could
a priori be scarce), nor from `LpSampling267`/`Ss51Output264`
(Sub317: about convolution invariance in `ZMod N`, not about the
fibres `E_y`; cf. Sub402 §4). -/
theorem weightedAt407_uncond {kf : ℕ}
    (hsmall : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) / 2
          ≤ ∑ y ∈ (goodPrefixes (X''.image f)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).filter
              (fun y => ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)
                ≤ (8 * Real.exp (363 * (kf : ℝ))) / 2),
            ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)) :
    Sub366Bridge.WeightedAt kf := by
  apply weightedAt407_of_subfamily
  intro N instN X Y Y0 Xp X'' d f hprod r hr1 hrkf
  haveI := instN
  refine ⟨(goodPrefixes (X''.image f)
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ)))) r).filter
      (fun y => ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)
        ≤ (8 * Real.exp (363 * (kf : ℝ))) / 2),
    Finset.filter_subset _ _, hsmall hprod r hr1 hrkf, ?_⟩
  intro y hy
  exact pairEnergy407_ge_of_card_le_half (by positivity) y
    (Finset.mem_filter.mp hy).2

/-- **Equivalent form modulo the violating-mass bound**: if at
every produced tuple and `1 ≤ r < kf` the fibres violating
`e_y ≥ 2|E_y|²/F` carry `≤ τ(r)|G|/2` mass, then the dichotomy
(`subfamily_or_violation407_tau`) forces the good branch, hence
`WeightedAt kf`.  Same §1 core; this is the exact negation of the
"failure forces >half violating mass" branch in Handoff403 §4. -/
theorem weightedAt407_of_not_violation407 {kf : ℕ}
    (hbad : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        ∑ y ∈ (goodPrefixes (X''.image f)
            (Sub44Propagation.tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).filter
            (fun y => ¬ (2
                * ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) ^ 2
                / (8 * Real.exp (363 * (kf : ℝ)))
              ≤ ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ))),
          ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)
          ≤ Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) r
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) / 2) :
    Sub366Bridge.WeightedAt kf := by
  apply weightedAt407_of_subfamily
  intro N instN X Y Y0 Xp X'' d f hprod r hr1 hrkf
  haveI := instN
  rcases subfamily_or_violation407_tau (S := X''.image f)
      (tau1 := Sub57FinalAssembly.tau1Canon (X''.image f))
      (K := 8 * Real.exp (363 * (kf : ℝ))) hr1 with hgood | hviol
  · exact hgood
  · have hle := hbad hprod r hr1 hrkf
    linarith [hviol, hle]

end Erdos787Analytic.Sub407WeightedSub

#print axioms Erdos787Analytic.Sub407WeightedSub.two_mul_tau44_succ407
#print axioms Erdos787Analytic.Sub407WeightedSub.weighted_bound407_of_subfamily
#print axioms Erdos787Analytic.Sub407WeightedSub.weightedAt407_of_subfamily
#print axioms Erdos787Analytic.Sub407WeightedSub.subfamily_or_violation407
#print axioms Erdos787Analytic.Sub407WeightedSub.subfamily_or_violation407_tau
#print axioms Erdos787Analytic.Sub407WeightedSub.card_le_pairEnergy407
#print axioms Erdos787Analytic.Sub407WeightedSub.pairEnergy407_ge_of_card_le_half
#print axioms Erdos787Analytic.Sub407WeightedSub.not_card_pow_four407
#print axioms Erdos787Analytic.Sub407WeightedSub.sum_sq_rep_twoS407_le
#print axioms Erdos787Analytic.Sub407WeightedSub.not_one_le_tau44_407
#print axioms Erdos787Analytic.Sub407WeightedSub.exp_le_N407_of_produced
#print axioms Erdos787Analytic.Sub407WeightedSub.weightedAt407_uncond
#print axioms Erdos787Analytic.Sub407WeightedSub.weightedAt407_of_not_violation407
