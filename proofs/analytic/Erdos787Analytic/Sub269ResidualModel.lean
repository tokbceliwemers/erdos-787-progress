import Erdos787Analytic.Sub256GreedyStep
import Erdos787Analytic.Sub252MainTerm

/-!
# Sub258 scratch: Freiman-model counting for the greedy sparse residual

Scratch only: `C:\Temp\opencode\sub258_residual_model.lean`. No edits to
`proofs/`. Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic` with
`lake env lean C:\Temp\opencode\sub258_residual_model.lean`.

Core counting lemmas formalised here:

1. `intPairCount_le_midPairCount258` / `pairSet_image_le_midPairCount258`:
   in the ZMod model `S = f(X'')`, `pairSet241c S (f B) ≤` the integer
   sparse count with witnesses in `Xp ⊇ X''` (witnesses in `Xp \ X''`
   only increase the integer count). Via in-tree
   `Sub252MainTerm.pairSet_image_eq_intPairCount252`.
2. `card_progdiff_le258`, `progdiff_add_subset258`,
   `card_progdiff_add_self_le258`: the one-dimensional progression of
   in-tree `Sub98BogolyubovDischarge.freiman_containment_unconditional`
   (`TuranConflict.lean:30336`, `progdiff` at `:30250`) has
   `#progdiff ≤ 2*ell+1` and `#(progdiff+progdiff) ≤ 4*ell+1`.
3. `card_add_self_le_of_cover258` /
   `card_add_self_le_cover_progdiff258`: if `B' ⊆ S ⊆ T + progdiff x0 ell`
   then `#(B'+B') ≤ #T^2 * (4*ell+1)` (the model bound on the number
   `Δ` of distinct pair sums; cf. report §4).
4. Representation counts `rep258` in `ZMod N`: `rep258_le_card258`,
   `sum_rep258_eq_pairSet258` (`Σ_{s∈2S} r(s) = pairSet241c S B'`),
   `sum_sq_rep258_le258` (`Σ_{s∈2S} r(s)^2 ≤ n * pairSet S B'`, the
   sparse energy split), `energy_le_cube258` (`Σ_s r(s)^2 ≤ n^3`),
   `sq_sum_rep_le258` (Cauchy--Schwarz `(Σ_{s∈𝒴} r)^2 ≤ #𝒴 Σ r^2` via
   in-tree `Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214`).
5. `n_div_kp_le_card_of_sum_rep_ge258` and
   `false_of_card_lt258`: Turán gives `Σ_{𝒴} r ≥ n^2/k'`; hence
   `#𝒴 ≥ n/k'`. So the sharp-energy contradiction criterion
   `#𝒴 < n/k'^2` (needed against `E ≤ n^3`) is *impossible* for
   `k' > 1`: the Turán+energy route cannot close, in any coordinates.
6. `midpoint_injOn258` / `midpoint_image_card258`: for `p ∈ P`, the
   midpoint map `b ↦ (p+b)/2` (integer division) is injective on `B`
   and maps `B` into `Xp` (the `φ_p` structure of report §5).
7. `energy_le_of_partition258` / `energy_le_of_cover258`: piece energy
   bound `Σ_{s∈B'+B'} r(s)^2 ≤ #T * (2*ell+1) * n^2` for a partition of
   `B'` into `#T` progression pieces of length `≤ 2*ell+1` (the `#T`
   Cauchy--Schwarz loss of report §6). Uses the generic abstract
   Cauchy--Schwarz lemma `sq_sum_le_card_mul_sum_sq258` (applying the
   Jensen lemma with an explicit filter lambda times out in `whnf`).
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub269ResidualModel

/-! ## §1. Model pair count ≤ integer sparse count -/

/-- Integer pair count with witnesses in `X''` is at most the sparse
(midpoint-in-`Xp`) ordered pair count, for `X'' ⊆ Xp`. -/
theorem intPairCount_le_midPairCount258 {X'' Xp B : Finset ℤ}
    (hsub : X'' ⊆ Xp) :
    Sub252MainTerm.intPairCount X'' B
      ≤ (Sub256GreedyStep.midPairCount255 Xp B : ℝ) := by
  classical
  unfold Sub252MainTerm.intPairCount Sub256GreedyStep.midPairCount255
  have hle : ((B ×ˢ B).filter
        (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))).card
      ≤ ((B ×ˢ B).filter
        (fun p : ℤ × ℤ => Sub256GreedyStep.midPair255 Xp p.1 p.2)).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hmem, hsum⟩ := hp
    obtain ⟨z, hzX, hzsum⟩ := Finset.mem_image.mp hsum
    refine ⟨hmem, z, hsub hzX, ?_⟩
    rw [two_mul]
    exact hzsum.symm
  exact_mod_cast hle

/-- **Model sparsity**: `pairSet241c (f X'') (f B) ≤` integer sparse
count with witnesses in `Xp`. Hence sparse (`< |B|^2/K` in `ℤ wrt Xp`)
implies `pairSet241c S B' < |B'|^2/K` in the model, and `|B'| = |B|`. -/
theorem pairSet_image_le_midPairCount258 {N : ℕ} [NeZero N]
    {X'' Xp B : Finset ℤ} {f : ℤ → ZMod N}
    (hsub : X'' ⊆ Xp) (hB : B ⊆ X'')
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    Sub241cPairstep.pairSet241c (X''.image f) (B.image f)
      ≤ (Sub256GreedyStep.midPairCount255 Xp B : ℝ)
    ∧ (B.image f).card = B.card := by
  refine ⟨?_, Sub13Freiman.card_image_eq_card_of_freimanIso hf
    (Finset.coe_subset.mpr hB)⟩
  rw [Sub252MainTerm.pairSet_image_eq_intPairCount252 hB hf]
  exact intPairCount_le_midPairCount258 hsub

/-! ## §2. Progression piece bounds -/

/-- `#progdiff x0 ell ≤ 2*ell+1` (`Sub98BogolyubovDischarge.progdiff`). -/
theorem card_progdiff_le258 {N : ℕ} (x0 : ZMod N) (ell : ℕ) :
    (Sub98BogolyubovDischarge.progdiff x0 ell).card ≤ 2 * ell + 1 := by
  have hle : (Sub98BogolyubovDischarge.progdiff x0 ell).card
      ≤ (Finset.Icc (-(ell : ℤ)) (ell : ℤ)).card := by
    unfold Sub98BogolyubovDischarge.progdiff
    exact Finset.card_image_le
  rw [Int.card_Icc] at hle
  have heq : (ell : ℤ) + 1 - -(ell : ℤ) = ((2 * ell + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast] at hle
  exact hle

/-- `progdiff x0 ell + progdiff x0 ell ⊆ progdiff x0 (2*ell)`. -/
theorem progdiff_add_subset258 {N : ℕ} (x0 : ZMod N) (ell : ℕ) :
    Sub98BogolyubovDischarge.progdiff x0 ell
        + Sub98BogolyubovDischarge.progdiff x0 ell
      ⊆ Sub98BogolyubovDischarge.progdiff x0 (2 * ell) := by
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
  obtain ⟨j1, hj1, rfl⟩ :=
    (Sub98BogolyubovDischarge.mem_progdiff).mp ha
  obtain ⟨j2, hj2, rfl⟩ :=
    (Sub98BogolyubovDischarge.mem_progdiff).mp hb
  rw [Sub98BogolyubovDischarge.mem_progdiff]
  refine ⟨j1 + j2, ?_, by rw [add_zsmul]⟩
  rw [abs_le] at hj1 hj2 ⊢
  push_cast
  constructor <;> linarith

/-- `#(progdiff x0 ell + progdiff x0 ell) ≤ 4*ell+1`. -/
theorem card_progdiff_add_self_le258 {N : ℕ} (x0 : ZMod N) (ell : ℕ) :
    ((Sub98BogolyubovDischarge.progdiff x0 ell
      + Sub98BogolyubovDischarge.progdiff x0 ell).card) ≤ 4 * ell + 1 := by
  refine le_trans (Finset.card_le_card (progdiff_add_subset258 x0 ell)) ?_
  have h := card_progdiff_le258 x0 (2 * ell)
  omega

/-! ## §3. Covering bound on distinct pair sums (model `Δ`) -/

/-- If `B' ⊆ S ⊆ T + P0` then `#(B'+B') ≤ #T^2 * #(P0+P0)`. -/
theorem card_add_self_le_of_cover258 {N : ℕ} [NeZero N]
    {B' S T P0 : Finset (ZMod N)} (hBS : B' ⊆ S) (hcov : S ⊆ T + P0) :
    (B' + B').card ≤ T.card ^ 2 * (P0 + P0).card := by
  have hB'cov : B' ⊆ T + P0 := hBS.trans hcov
  have hsub : B' + B' ⊆ (T + T) + (P0 + P0) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨t1, ht1, p1, hp1, rfl⟩ := Finset.mem_add.mp (hB'cov ha)
    obtain ⟨t2, ht2, p2, hp2, rfl⟩ := Finset.mem_add.mp (hB'cov hb)
    rw [Finset.mem_add]
    refine ⟨t1 + t2, Finset.mem_add.mpr ⟨t1, ht1, t2, ht2, rfl⟩,
      p1 + p2, Finset.mem_add.mpr ⟨p1, hp1, p2, hp2, rfl⟩, by abel⟩
  calc (B' + B').card ≤ ((T + T) + (P0 + P0)).card :=
        Finset.card_le_card hsub
    _ ≤ (T + T).card * (P0 + P0).card := Finset.card_add_le
    _ ≤ (T.card * T.card) * (P0 + P0).card := by
        apply Nat.mul_le_mul_right
        exact le_trans Finset.card_add_le (Nat.mul_le_mul_right _ le_rfl)
    _ = T.card ^ 2 * (P0 + P0).card := by ring

/-- Covering by `#T` translates of `progdiff x0 ell`:
`#(B'+B') ≤ #T^2 * (4*ell+1)`. -/
theorem card_add_self_le_cover_progdiff258 {N : ℕ} [NeZero N]
    {B' S T : Finset (ZMod N)} {x0 : ZMod N} {ell : ℕ}
    (hBS : B' ⊆ S)
    (hcov : S ⊆ T + Sub98BogolyubovDischarge.progdiff x0 ell) :
    (B' + B').card ≤ T.card ^ 2 * (4 * ell + 1) := by
  refine le_trans (card_add_self_le_of_cover258 hBS hcov) ?_
  exact Nat.mul_le_mul_left _ (card_progdiff_add_self_le258 x0 ell)

/-! ## §4. Representation counts, energy split, Cauchy--Schwarz -/

/-- Ordered representation count `r_{B'}(s) = #{(a,b) ∈ B'^2 : a+b = s}`
(real cast). -/
noncomputable def rep258 {N : ℕ} [NeZero N] (B' : Finset (ZMod N)) (s : ZMod N) : ℝ :=
  ((((B' ×ˢ B').filter (fun p => p.1 + p.2 = s)).card : ℝ))

/-- `r_{B'}(s) ≤ |B'|`: pairs with sum `s` are determined by the first
coordinate. -/
theorem rep258_le_card258 {N : ℕ} [NeZero N] (B' : Finset (ZMod N)) (s : ZMod N) :
    rep258 B' s ≤ (B'.card : ℝ) := by
  unfold rep258
  have hle : ((B' ×ˢ B').filter (fun p => p.1 + p.2 = s)).card ≤ B'.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' : p ∈ (B' ×ˢ B').filter (fun p => p.1 + p.2 = s) :=
        Finset.mem_coe.mp hp
      rw [Finset.mem_filter] at hp'
      exact (Finset.mem_product.mp hp'.1).1
    · intro p hp q hq hpq
      have hp' : p ∈ (B' ×ˢ B').filter (fun p => p.1 + p.2 = s) :=
        Finset.mem_coe.mp hp
      have hq' : q ∈ (B' ×ˢ B').filter (fun p => p.1 + p.2 = s) :=
        Finset.mem_coe.mp hq
      rw [Finset.mem_filter] at hp' hq'
      have h1 : p.1 = q.1 := hpq
      have h2 : p.2 = q.2 := by
        have hsum_eq : p.1 + p.2 = q.1 + q.2 := by rw [hp'.2, hq'.2]
        rw [h1] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Prod.ext h1 h2
  exact_mod_cast hle

/-- `Σ_{s ∈ 2S} r_{B'}(s) = pairSet241c S B'` (group pairs by sum). -/
theorem sum_rep258_twoS_eq_pairSet258 {N : ℕ} [NeZero N]
    {S B' : Finset (ZMod N)} :
    ∑ s ∈ Sub38ExtensionEnergy.twoS38 S, rep258 B' s
      = Sub241cPairstep.pairSet241c S B' := by
  classical
  have hmaps : (↑(((B' ×ˢ B').filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S))) : Set (ZMod N × ZMod N)).MapsTo
      (fun p => p.1 + p.2) ↑(Sub38ExtensionEnergy.twoS38 S) := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ s ∈ Sub38ExtensionEnergy.twoS38 S,
      (((B' ×ˢ B').filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
        (fun p => p.1 + p.2 = s)).card
      = ((B' ×ˢ B').filter (fun p => p.1 + p.2 = s)).card := by
    intro s hs
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ hs⟩, h2⟩
  have hnat : (((B' ×ˢ B').filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card)
      = ∑ s ∈ Sub38ExtensionEnergy.twoS38 S,
          ((B' ×ˢ B').filter (fun p => p.1 + p.2 = s)).card := by
    rw [h]
    exact Finset.sum_congr rfl hfiber
  unfold rep258 Sub241cPairstep.pairSet241c
  rw [← Nat.cast_sum, hnat]

/-- Sparse energy split: `Σ_{s∈2S} r(s)^2 ≤ n * pairSet S B'`. -/
theorem sum_sq_rep258_twoS_le258 {N : ℕ} [NeZero N] {S B' : Finset (ZMod N)} :
    ∑ s ∈ Sub38ExtensionEnergy.twoS38 S, (rep258 B' s) ^ 2
      ≤ (B'.card : ℝ) * Sub241cPairstep.pairSet241c S B' := by
  rw [← sum_rep258_twoS_eq_pairSet258, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _hs
  rw [pow_two]
  have hnn : (0 : ℝ) ≤ rep258 B' s := by
    unfold rep258
    positivity
  exact mul_le_mul_of_nonneg_right (rep258_le_card258 B' s) hnn

/-- Trivial energy bound: `Σ_{s∈B'+B'} r(s)^2 ≤ n^3`. -/
theorem energy_le_cube258 {N : ℕ} [NeZero N] (B' : Finset (ZMod N)) :
    ∑ s ∈ B' + B', (rep258 B' s) ^ 2 ≤ (B'.card : ℝ) ^ 3 := by
  classical
  have hmaps : (↑(B' ×ˢ B') : Set (ZMod N × ZMod N)).MapsTo
      (fun p => p.1 + p.2) ↑(B' + B') := by
    intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp
    exact Finset.add_mem_add hp.1 hp.2
  have hsum : ∑ s ∈ B' + B', rep258 B' s = (B'.card : ℝ) ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_product] at h
    have hnat : (B' ×ˢ B').card
        = ∑ s ∈ B' + B', ((B' ×ˢ B').filter (fun p => p.1 + p.2 = s)).card := by
      rw [Finset.card_product]; exact h
    unfold rep258
    rw [← Nat.cast_sum, ← hnat, Finset.card_product]
    push_cast
    ring
  calc ∑ s ∈ B' + B', (rep258 B' s) ^ 2
      ≤ ∑ s ∈ B' + B', (B'.card : ℝ) * rep258 B' s := by
        apply Finset.sum_le_sum
        intro s _hs
        rw [pow_two]
        have hnn : (0 : ℝ) ≤ rep258 B' s := by unfold rep258; positivity
        exact mul_le_mul_of_nonneg_right (rep258_le_card258 B' s) hnn
    _ = (B'.card : ℝ) * ∑ s ∈ B' + B', rep258 B' s := by rw [Finset.mul_sum]
    _ = (B'.card : ℝ) ^ 3 := by rw [hsum]; ring

/-- Cauchy--Schwarz: `(Σ_{s∈𝒴} r(s))^2 ≤ #𝒴 * Σ_{s∈𝒴} r(s)^2`. -/
theorem sq_sum_rep_le258 {N : ℕ} [NeZero N] (B' : Finset (ZMod N))
    (𝒴 : Finset (ZMod N)) :
    (∑ s ∈ 𝒴, rep258 B' s) ^ 2
      ≤ (𝒴.card : ℝ) * ∑ s ∈ 𝒴, (rep258 B' s) ^ 2 := by
  have h := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214
    𝒴 (rep258 B') (fun s _ => by unfold rep258; positivity) 1
  simpa using h

/-- Generic Cauchy--Schwarz `(Σ x_i)^2 ≤ #s * Σ x_i^2` (abstract `x`). -/
theorem sq_sum_le_card_mul_sum_sq258 {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2 := by
  have h := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214
    s x hx 1
  simpa using h

/-! ## §5. Turán forces `Δ ≥ n/k'`; sharp criterion impossible -/

/-- If `Σ_{s∈𝒴} r(s) ≥ n^2/k'` (Turán Y-pairs) then `#𝒴 ≥ n/k'`
(since each `r(s) ≤ n`). -/
theorem n_div_kp_le_card_of_sum_rep_ge258 {N : ℕ} [NeZero N]
    {B' 𝒴 : Finset (ZMod N)} {kp : ℝ} (hkp : 0 < kp) (hn : 0 < (B'.card : ℝ))
    (hPY : (B'.card : ℝ) ^ 2 / kp ≤ ∑ s ∈ 𝒴, rep258 B' s) :
    (B'.card : ℝ) / kp ≤ (𝒴.card : ℝ) := by
  have hle : ∑ s ∈ 𝒴, rep258 B' s ≤ (𝒴.card : ℝ) * (B'.card : ℝ) := by
    calc ∑ s ∈ 𝒴, rep258 B' s ≤ ∑ _s ∈ 𝒴, (B'.card : ℝ) :=
          Finset.sum_le_sum (fun s _ => rep258_le_card258 B' s)
      _ = (𝒴.card : ℝ) * (B'.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hchain : (B'.card : ℝ) ^ 2 / kp ≤ (𝒴.card : ℝ) * (B'.card : ℝ) :=
    le_trans hPY hle
  rw [div_le_iff₀ hkp] at hchain ⊢
  have h2 : (B'.card : ℝ) * (B'.card : ℝ) ≤ (𝒴.card : ℝ) * (B'.card : ℝ) * kp := by
    have := hchain
    ring_nf at this ⊢
    linarith
  have h3 : (B'.card : ℝ) ≤ (𝒴.card : ℝ) * kp := by
    have hmul : (B'.card : ℝ) * (B'.card : ℝ) ≤ ((𝒴.card : ℝ) * kp) * (B'.card : ℝ) := by
      calc (B'.card : ℝ) * (B'.card : ℝ) ≤ (𝒴.card : ℝ) * (B'.card : ℝ) * kp := h2
        _ = ((𝒴.card : ℝ) * kp) * (B'.card : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hn
  calc (B'.card : ℝ) ≤ (𝒴.card : ℝ) * kp := h3
    _ = (𝒴.card : ℝ) * kp := rfl

/-- The sharp-energy contradiction criterion `#𝒴 < n/k'^2` is impossible
under the Turán hypothesis (for `k' > 1`): `#𝒴 ≥ n/k' > n/k'^2`. -/
theorem false_of_card_lt258 {N : ℕ} [NeZero N]
    {B' 𝒴 : Finset (ZMod N)} {kp : ℝ} (hkp : 1 < kp)
    (hn : 0 < (B'.card : ℝ))
    (hPY : (B'.card : ℝ) ^ 2 / kp ≤ ∑ s ∈ 𝒴, rep258 B' s)
    (hlt : (𝒴.card : ℝ) < (B'.card : ℝ) / kp ^ 2) : False := by
  have hge := n_div_kp_le_card_of_sum_rep_ge258 (by linarith) hn hPY
  have hlt2 : (B'.card : ℝ) / kp ^ 2 < (B'.card : ℝ) / kp := by
    apply div_lt_div_of_pos_left hn (by linarith)
    calc kp = kp ^ 1 := (pow_one kp).symm
      _ < kp ^ 2 := by
          apply pow_lt_pow_right₀ hkp (by norm_num)
  linarith

/-! ## §6. The `φ_p` midpoint maps in `ℤ` -/

/-- For fixed `p`, if every `b ∈ B` has a midpoint with `p` in `Xp`,
then `b ↦ (p+b)/2` (integer division) maps `B` into `Xp`. -/
theorem midpoint_mem258 {Xp B : Finset ℤ} {p : ℤ}
    (h : ∀ b ∈ B, Sub256GreedyStep.midPair255 Xp p b) :
    ∀ b ∈ B, (p + b) / 2 ∈ Xp := by
  intro b hb
  obtain ⟨z, hzX, hz⟩ := h b hb
  have heq : (p + b) / 2 = z := by
    rw [hz]
    exact Int.mul_ediv_cancel_left z (by norm_num)
  rw [heq]
  exact hzX

/-- `b ↦ (p+b)/2` is injective on `B`: `φ_p` is injective. -/
theorem midpoint_injOn258 {Xp B : Finset ℤ} {p : ℤ}
    (h : ∀ b ∈ B, Sub256GreedyStep.midPair255 Xp p b) :
    Set.InjOn (fun b : ℤ => (p + b) / 2) ↑B := by
  intro b1 hb1 b2 hb2 heq
  have hmem1 := midpoint_mem258 h b1 (Finset.mem_coe.mp hb1)
  have hmem2 := midpoint_mem258 h b2 (Finset.mem_coe.mp hb2)
  obtain ⟨z1, -, hz1⟩ := h b1 (Finset.mem_coe.mp hb1)
  obtain ⟨z2, -, hz2⟩ := h b2 (Finset.mem_coe.mp hb2)
  have e1 : (p + b1) / 2 = z1 := by
    rw [hz1]; exact Int.mul_ediv_cancel_left z1 (by norm_num)
  have e2 : (p + b2) / 2 = z2 := by
    rw [hz2]; exact Int.mul_ediv_cancel_left z2 (by norm_num)
  change (p + b1) / 2 = (p + b2) / 2 at heq
  rw [e1, e2] at heq
  have : p + b1 = p + b2 := by rw [hz1, hz2, heq]
  linarith

/-- Hence `#(φ_p B) = |B| ≤ |Xp|`: `φ_p B` is a `|B|`-subset of `Xp`. -/
theorem midpoint_image_card258 {Xp B : Finset ℤ} {p : ℤ}
    (h : ∀ b ∈ B, Sub256GreedyStep.midPair255 Xp p b) :
    (B.image (fun b : ℤ => (p + b) / 2)).card = B.card
    ∧ B.image (fun b : ℤ => (p + b) / 2) ⊆ Xp := by
  refine ⟨Finset.card_image_of_injOn (midpoint_injOn258 h), ?_⟩
  intro z hz
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
  exact midpoint_mem258 h b hb

/-! ## §7. Piece energy bound -/

/-- Left representation count: `#{(a,b) ∈ A×B' : a+b = s} ≤ |A|`. -/
theorem repCount_le_left258 {N : ℕ} [NeZero N]
    (A B' : Finset (ZMod N)) (s : ZMod N) :
    ((((A ×ˢ B').filter (fun p => p.1 + p.2 = s)).card : ℝ)) ≤ (A.card : ℝ) := by
  have hle : ((A ×ˢ B').filter (fun p => p.1 + p.2 = s)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' : p ∈ (A ×ˢ B').filter (fun p => p.1 + p.2 = s) :=
        Finset.mem_coe.mp hp
      rw [Finset.mem_filter] at hp'
      exact (Finset.mem_product.mp hp'.1).1
    · intro p hp q hq hpq
      have hp' : p ∈ (A ×ˢ B').filter (fun p => p.1 + p.2 = s) :=
        Finset.mem_coe.mp hp
      have hq' : q ∈ (A ×ˢ B').filter (fun p => p.1 + p.2 = s) :=
        Finset.mem_coe.mp hq
      rw [Finset.mem_filter] at hp' hq'
      have h1 : p.1 = q.1 := hpq
      have h2 : p.2 = q.2 := by
        have hsum_eq : p.1 + p.2 = q.1 + q.2 := by rw [hp'.2, hq'.2]
        rw [h1] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Prod.ext h1 h2
  exact_mod_cast hle

/-- **Piece energy bound**: if `B'` is partitioned by `τ : B' → T` with
each piece `≤ L`, then `Σ_{s∈B'+B'} r(s)^2 ≤ #T * L * n^2`.
The factor `#T` is the Cauchy--Schwarz loss for sum collisions across
pieces with the same `t₁+t₂` (report §6). -/
theorem energy_le_of_partition258 {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
    {B' : Finset (ZMod N)} {τ : ZMod N → ι} {T : Finset ι} {L : ℕ}
    (hτ : ∀ b ∈ B', τ b ∈ T)
    (hpiece : ∀ t ∈ T, (B'.filter (fun b => τ b = t)).card ≤ L) :
    ∑ s ∈ B' + B', (rep258 B' s) ^ 2
      ≤ (T.card : ℝ) * (L : ℝ) * (B'.card : ℝ) ^ 2 := by
  classical
  -- Decomposition of `r(s)` by the piece of the first summand (nat form).
  have hdecompNat : ∀ s : ZMod N,
      ((B' ×ˢ B').filter (fun p => p.1 + p.2 = s)).card
        = ∑ t ∈ T, ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
            (fun p => p.1 + p.2 = s)).card) := by
    intro s
    have hmaps : (↑((B' ×ˢ B').filter (fun p => p.1 + p.2 = s)) :
        Set (ZMod N × ZMod N)).MapsTo (fun p => τ p.1) ↑T := by
      intro p hp
      have hp' : p ∈ (B' ×ˢ B').filter (fun p => p.1 + p.2 = s) :=
        Finset.mem_coe.mp hp
      rw [Finset.mem_filter] at hp'
      exact Finset.mem_coe.mpr (hτ p.1 (Finset.mem_product.mp hp'.1).1)
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    rw [h]
    apply Finset.sum_congr rfl
    intro t _ht
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
  -- Sum of piece representation counts over all sums (nat form).
  have hsumtNat : ∀ t ∈ T,
      ∑ s ∈ B' + B', ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
          (fun p => p.1 + p.2 = s)).card)
        = (B'.filter (fun b => τ b = t)).card * B'.card := by
    intro t _ht
    have hsub : B'.filter (fun b => τ b = t) ⊆ B' := Finset.filter_subset _ _
    have hmaps : (↑(((B'.filter (fun b => τ b = t)) ×ˢ B')) :
        Set (ZMod N × ZMod N)).MapsTo (fun p => p.1 + p.2) ↑(B' + B') := by
      intro p hp
      have hp' : p ∈ ((B'.filter (fun b => τ b = t)) ×ˢ B') :=
        Finset.mem_coe.mp hp
      rw [Finset.mem_product] at hp'
      exact Finset.mem_coe.mpr (Finset.add_mem_add (hsub hp'.1) hp'.2)
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_product] at h
    exact h.symm
  -- Piece sizes sum to `n` (nat form).
  have hpartNat : ∑ t ∈ T, (B'.filter (fun b => τ b = t)).card = B'.card := by
    have hmaps : (↑B' : Set (ZMod N)).MapsTo τ ↑T := by
      intro b hb
      exact Finset.mem_coe.mpr (hτ b (Finset.mem_coe.mp hb))
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    exact h.symm
  -- Real forms.
  have hdecomp : ∀ s : ZMod N, rep258 B' s
      = ∑ t ∈ T, ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
          (fun p => p.1 + p.2 = s)).card : ℝ) := by
    intro s
    unfold rep258
    rw [hdecompNat s, Nat.cast_sum]
  have hsumt : ∀ t ∈ T,
      ∑ s ∈ B' + B', ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
          (fun p => p.1 + p.2 = s)).card : ℝ)
        = ((B'.filter (fun b => τ b = t)).card : ℝ) * (B'.card : ℝ) := by
    intro t ht
    rw [← Nat.cast_sum, hsumtNat t ht, Nat.cast_mul]
  have hpart : ∑ t ∈ T, ((B'.filter (fun b => τ b = t)).card : ℝ)
      = (B'.card : ℝ) := by
    exact_mod_cast hpartNat
  have hrle : ∀ t ∈ T, ∀ s : ZMod N,
      ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
          (fun p => p.1 + p.2 = s)).card : ℝ) ≤ (L : ℝ) := by
    intro t ht s
    refine le_trans (repCount_le_left258 _ _ s) ?_
    exact_mod_cast hpiece t ht
  have hrnn : ∀ t : ι, ∀ s : ZMod N,
      (0 : ℝ) ≤ ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
          (fun p => p.1 + p.2 = s)).card : ℝ) := fun _ _ => by positivity
  calc ∑ s ∈ B' + B', (rep258 B' s) ^ 2
      ≤ ∑ s ∈ B' + B', (T.card : ℝ)
          * ∑ t ∈ T, ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
              (fun p => p.1 + p.2 = s)).card : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro s _hs
        rw [hdecomp s]
        exact sq_sum_le_card_mul_sum_sq258 (fun t _ => hrnn t s)
    _ = (T.card : ℝ) * ∑ t ∈ T, ∑ s ∈ B' + B',
          ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
            (fun p => p.1 + p.2 = s)).card : ℝ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (T.card : ℝ) * ∑ t ∈ T, (L : ℝ)
          * (((B'.filter (fun b => τ b = t)).card : ℝ) * (B'.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro t ht
        calc ∑ s ∈ B' + B',
              ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
                (fun p => p.1 + p.2 = s)).card : ℝ) ^ 2
            ≤ ∑ s ∈ B' + B', (L : ℝ)
                * ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
                  (fun p => p.1 + p.2 = s)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro s _hs
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right (hrle t ht s) (hrnn t s)
          _ = (L : ℝ) * ∑ s ∈ B' + B',
                ((((B'.filter (fun b => τ b = t)) ×ˢ B').filter
                  (fun p => p.1 + p.2 = s)).card : ℝ) := by
              rw [Finset.mul_sum]
          _ = (L : ℝ) * (((B'.filter (fun b => τ b = t)).card : ℝ)
                * (B'.card : ℝ)) := by rw [hsumt t ht]
    _ = (T.card : ℝ) * (L : ℝ) * (B'.card : ℝ) ^ 2 := by
        have hfactor : ∑ t ∈ T, (L : ℝ)
              * (((B'.filter (fun b => τ b = t)).card : ℝ) * (B'.card : ℝ))
            = ((L : ℝ) * (B'.card : ℝ))
              * ∑ t ∈ T, ((B'.filter (fun b => τ b = t)).card : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _ht
          ring
        rw [hfactor, hpart]
        ring

/-- Piece energy bound from the `freiman_containment_unconditional`
covering: `Σ r^2 ≤ #T * (2*ell+1) * n^2`. -/
theorem energy_le_of_cover258 {N : ℕ} [NeZero N]
    {B' S T : Finset (ZMod N)} {x0 : ZMod N} {ell : ℕ}
    (hBS : B' ⊆ S)
    (hcov : S ⊆ T + Sub98BogolyubovDischarge.progdiff x0 ell) :
    ∑ s ∈ B' + B', (rep258 B' s) ^ 2
      ≤ (T.card : ℝ) * (2 * (ell : ℝ) + 1) * (B'.card : ℝ) ^ 2 := by
  classical
  by_cases hB'empty : B' = ∅
  · simp [hB'empty, rep258]
  · have hex : ∀ b : ZMod N, ∃ t : ZMod N, ∃ p : ZMod N,
        b ∈ B' → t ∈ T ∧ p ∈ Sub98BogolyubovDischarge.progdiff x0 ell ∧ t + p = b := by
      intro b
      by_cases hb : b ∈ B'
      · obtain ⟨t, ht, p, hp, hsum⟩ :=
          Finset.mem_add.mp (hcov (hBS hb))
        exact ⟨t, p, fun _ => ⟨ht, hp, hsum⟩⟩
      · exact ⟨0, 0, fun h => absurd h hb⟩
    choose τ π hτ using hex
    have hpiece : ∀ t ∈ T, (B'.filter (fun b => τ b = t)).card ≤ 2 * ell + 1 := by
      intro t _ht
      have hsub : B'.filter (fun b => τ b = t)
          ⊆ {t} + Sub98BogolyubovDischarge.progdiff x0 ell := by
        intro b hb
        rw [Finset.mem_filter] at hb
        obtain ⟨_htT, hπmem, hsum⟩ := hτ b hb.1
        rw [hb.2] at hsum
        exact Finset.mem_add.mpr ⟨t, Finset.mem_singleton_self t, π b, hπmem, hsum⟩
      have hcard_single : ({t} + Sub98BogolyubovDischarge.progdiff x0 ell).card
          = (Sub98BogolyubovDischarge.progdiff x0 ell).card := by
        have heq : {t} + Sub98BogolyubovDischarge.progdiff x0 ell
            = (Sub98BogolyubovDischarge.progdiff x0 ell).image (fun p => t + p) := by
          ext z
          simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
          constructor
          · rintro ⟨a, rfl, p, hp, rfl⟩
            exact ⟨p, hp, rfl⟩
          · rintro ⟨p, hp, rfl⟩
            exact ⟨t, rfl, p, hp, rfl⟩
        rw [heq]
        apply Finset.card_image_of_injOn
        intro x _hx y _hy hxy
        exact add_left_cancel hxy
      calc (B'.filter (fun b => τ b = t)).card
          ≤ ({t} + Sub98BogolyubovDischarge.progdiff x0 ell).card :=
            Finset.card_le_card hsub
        _ = (Sub98BogolyubovDischarge.progdiff x0 ell).card := hcard_single
        _ ≤ 2 * ell + 1 := card_progdiff_le258 x0 ell
    have hbound := energy_le_of_partition258
      (τ := τ) (T := T) (L := 2 * ell + 1)
      (fun b hb => (hτ b hb).1) hpiece
    refine le_trans hbound ?_
    apply le_of_eq
    push_cast
    ring

end Erdos787Analytic.Sub269ResidualModel

#print axioms Erdos787Analytic.Sub269ResidualModel.pairSet_image_le_midPairCount258
#print axioms Erdos787Analytic.Sub269ResidualModel.card_add_self_le_cover_progdiff258
#print axioms Erdos787Analytic.Sub269ResidualModel.sum_sq_rep258_twoS_le258
#print axioms Erdos787Analytic.Sub269ResidualModel.energy_le_cube258
#print axioms Erdos787Analytic.Sub269ResidualModel.false_of_card_lt258
#print axioms Erdos787Analytic.Sub269ResidualModel.midpoint_image_card258
#print axioms Erdos787Analytic.Sub269ResidualModel.energy_le_of_partition258
#print axioms Erdos787Analytic.Sub269ResidualModel.energy_le_of_cover258
