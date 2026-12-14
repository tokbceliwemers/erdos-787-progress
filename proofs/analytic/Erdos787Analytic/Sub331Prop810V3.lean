import Erdos787Analytic.Sub324PrimeSmall
import Erdos787Analytic.Sub307Prop810
import Erdos787Analytic.Sub313B2

/-!
# Sub271: `hProp810_v3` -- small-branch discharger for Sub324's amended
prime field (dropped-coordinate transfer + monotone threshold)

Scratch only: `C:\Temp\opencode\sub271_prop810v3.lean` (+ report
`C:\Temp\opencode\sub271_prop810v3.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub271_prop810v3.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## What is proved here

Modulo three explicitly stated interfaces (below), the small-branch
discharger for Sub324's amended prime field
`hPrimeSupply270_of_309`: partition coordinates into large
(`T ≤ δ·Ns i`, `δ = delta269 r`, `T = T271 r` the monotone threshold of
§1) and small (`S`); fix the small coordinates by
`exists_simultaneous_sliceFix270` (slice `⊆ A`, density `≥`); drop the
small coordinates (`dropCoord271` to the large subtype, rank
`r' = #{large}`); apply the reduced-rank Prop 8.10 form; transfer the
outcome back to the original `A` at the original rank.

* `midCount261_mono271` reuse (Sub281) + `midCount_image_eq271`
  (Freiman reflection + additivity + injectivity ⇒ `midCount` preserved
  under drop) + many/size transfer with **enlarged explicit constants**
  `Cp271 r T = Cp810 (1/512) + 2·log₂(1024·r·T) + 1`,
  `Cs271 r T = Cs810 (1/512) + log₂(1024·r·T) + 1` absorbing the
  `∏small Ns i` loss. **Same constants `Cp810 (1/512), Cs810 (1/512)`
  are not claimed**: the slice bound `|slice| ≥ |A|/∏small Ns i` is
  sharp (uniform `A`), and `T271 r` is nonconstructive (Sub309), so no
  bound `∏small ≤ slack(r, r')` is available. See report §2.
* Nice/increment branches: image equality
  `A'orig.image (φred ∘ drop) = Ared''.image φred` transfers
  `IsNice810 (delta269 r) Ns'' ·` verbatim (no re-embedding to rank `r`
  with side-`1` coordinates, where niceness clause (1) would fail:
  `not_isNice810_of_side_one271`). Density retention/increment
  transfer by cardinality equality + `μred ≥ μ`.
* `r' = 0`: direct many-progressions from the diagonal bound (all
  coordinates small ⇒ `|A| ≤ (1024·r·T)^r` absorbed by `Cp271`).
* `r' = 1`: **not** proved; isolated as hypothesis `Rank1Form270`
  (§4), stated at the original rank `r ≥ 2` in outcome form. The
  Sub322 shape `hRank1Needed269` (κ = 1/2, `StepProps269`) is false
  (Sub327 `hRank1Needed269_false`), and a rank-1 `Prop810Outcome810`
  is false for all constants (Sub313 `not_prop810Outcome_r1`), so no
  rank-1-shaped hypothesis of either kind can serve here. See report.

## Remaining interfaces (explicit hypotheses of `hProp810_v3`)

1. `hRed : Reduced810Form270` (§4): the **δ-decoupled copy** of
   Sub307 `prop810810` at reduced rank `r' ≤ r` with `δ = (1/512)/(2r)`
   (original rank in δ), ε = 1/512, constants `Cp810 (1/512),
   Cs810 (1/512)`, outcome `Outcome270`. This is *not* Sub307's
   statement (which has `δ = ε/(2r')`; at `εred = (r'/r)(1/512)` the
   increment factor `(1+εred/2)` would not transfer, and at
   `ε = 1/512` the niceness δ would mismatch). Proving it is a
   bounds-only copy of Sub307's proof with `(r', δ, ε)` decoupled --
   the remaining lemma isolated by the assignment's alternative.
2. `hSmooth270`, `hAlign270` (§5): the smoothing/alignment inputs at
   the δ-decoupled parameters, for all reduced configurations
   (consumption form of `Reduced810Form270`).
3. `hRank1 : Rank1Form270 Cp271· Cs271·` (§4): only invoked when
   `#{large} = 1`.

`hProp810_v3_of_le271` shows the exact step269-consumption form: it
plugs into `outcome_mono` iff record constants dominate
`Cp271 r (T271 r)`, `Cs271 r (T271 r)` at the instance rank.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub324PrimeSmall
open Erdos787Analytic.Sub302KmAssembly

namespace Erdos787Analytic.Sub331Prop810V3

/-! ## §0. Elementary `log₂` helpers -/

theorem logb2_mono271 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  Real.logb_le_logb_of_le (by norm_num) hx hxy

theorem logb2_prod_eq271 {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    Real.logb 2 (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb 2 (f i) := by
  unfold Real.logb
  rw [Real.log_prod hf, Finset.sum_div]

theorem logb2_ge_one271 {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
  have h : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast hr)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

/-! ## §1. Monotone prime threshold, small coordinates, dropped coordinates -/

/-- Sub309/Sub324 threshold family (choice), one per rank. -/
noncomputable def X0fam271 (k : ℕ) : ℝ :=
  Classical.choose (exists_primeSupply810_threshold270 k)

theorem X0fam271_spec (k : ℕ) :
    128 ≤ X0fam271 k ∧ ∀ (δ : ℝ) (Ns : Fin k → ℕ),
      (∀ i, X0fam271 k ≤ δ * (Ns i : ℝ)) → PrimeSupply810 δ Ns :=
  Classical.choose_spec (exists_primeSupply810_threshold270 k)

/-- **Monotone threshold**: `T271 r = ∑_{k ≤ r} (X0fam271 k + 1) ≥ 128`
dominates every `X0fam271 k`, `k ≤ r` (single term of a nonneg sum).
This is what lets the reduced rank `r' ≤ r` use the Sub309 threshold
`X0fam271 r'` while the small/large partition is defined at `T271 r`. -/
noncomputable def T271 (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), (X0fam271 k + 1)

theorem T271_nonneg_terms (r : ℕ) :
    ∀ k ∈ Finset.range (r + 1), (0 : ℝ) ≤ X0fam271 k + 1 := by
  intro k _
  have h := (X0fam271_spec k).1
  linarith

theorem X0fam271_le_T271 {k r : ℕ} (hk : k ≤ r) : X0fam271 k ≤ T271 r := by
  have h := Finset.single_le_sum (f := fun k => X0fam271 k + 1)
    (T271_nonneg_terms r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  unfold T271
  linarith

theorem T271_ge_128 (r : ℕ) : (128 : ℝ) ≤ T271 r := by
  have h0 : X0fam271 0 ≤ T271 r := X0fam271_le_T271 (Nat.zero_le r)
  have h128 := (X0fam271_spec 0).1
  linarith

theorem one_le_1024_mul_T271 {r : ℕ} (hr : 0 < r) :
    (1 : ℝ) ≤ 1024 * (r : ℝ) * T271 r := by
  have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h := mul_le_mul h1r (T271_ge_128 r) (by norm_num) (by norm_num)
  nlinarith [h]

/-- Small coordinates at threshold `T`: `δ·Ns i < T`. -/
noncomputable def smallCoords271 {r : ℕ} (δ T : ℝ) (Ns : Fin r → ℕ) :
    Finset (Fin r) :=
  @Finset.filter (Fin r) (fun i => δ * (Ns i : ℝ) < T) (Classical.decPred _)
    Finset.univ

theorem mem_smallCoords271 {r : ℕ} {δ T : ℝ} {Ns : Fin r → ℕ} {i : Fin r} :
    i ∈ smallCoords271 δ T Ns ↔ δ * (Ns i : ℝ) < T := by
  simp [smallCoords271]

theorem not_mem_smallCoords271 {r : ℕ} {δ T : ℝ} {Ns : Fin r → ℕ} {i : Fin r}
    (hi : i ∉ smallCoords271 δ T Ns) : T ≤ δ * (Ns i : ℝ) :=
  not_lt.mp (fun h => hi (mem_smallCoords271.mpr h))

/-- Small coordinates are short: `δ·Ns i < T271 r` at
`δ = delta269 r = (1/512)/(2r)` gives `Ns i ≤ 1024·r·T271 r`. -/
theorem ns_le_of_small271 {r : ℕ} (hr : 0 < r) {Ns : Fin r → ℕ} {i : Fin r}
    (h : delta269 r * (Ns i : ℝ) < T271 r) :
    (Ns i : ℝ) ≤ 1024 * (r : ℝ) * T271 r := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  unfold delta269 at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
    at h
  nlinarith [h]

/-- Equivalence `Fin #{large} ≃ {i // i ∉ small}`. -/
noncomputable def largeEquiv271 {r : ℕ} (δ T : ℝ) (Ns : Fin r → ℕ) :
    Fin (Fintype.card {i // i ∉ smallCoords271 δ T Ns}) ≃
      {i // i ∉ smallCoords271 δ T Ns} :=
  (Fintype.equivFin _).symm

/-- Drop the small coordinates: restrict a point to the large subtype,
reindexed to `Fin #{large}`. -/
noncomputable def dropCoord271 {r : ℕ} (δ T : ℝ) (Ns : Fin r → ℕ) (a : Fin r → ℤ) :
    Fin (Fintype.card {i // i ∉ smallCoords271 δ T Ns}) → ℤ :=
  fun j => a ((largeEquiv271 δ T Ns j).1)

/-- Box sides at the reduced rank: large sides only. -/
noncomputable def Nsred271 {r : ℕ} (δ T : ℝ) (Ns : Fin r → ℕ) :
    Fin (Fintype.card {i // i ∉ smallCoords271 δ T Ns}) → ℕ :=
  fun j => Ns ((largeEquiv271 δ T Ns j).1)

theorem dropCoord_add271 {r : ℕ} (δ T : ℝ) (Ns : Fin r → ℕ)
    (x y : Fin r → ℤ) :
    dropCoord271 δ T Ns (x + y) = dropCoord271 δ T Ns x + dropCoord271 δ T Ns y := by
  funext j
  rfl

/-- Product splitting over the partition: `∏ Ns = (∏small Ns)·(∏large Ns)`. -/
theorem prod_split271 {r : ℕ} (δ T : ℝ) (Ns : Fin r → ℕ) :
    (∏ i, (Ns i : ℝ)) =
      (∏ i, if i ∈ smallCoords271 δ T Ns then (Ns i : ℝ) else 1) *
        ∏ j, (Nsred271 δ T Ns j : ℝ) := by
  classical
  have h1 : (∏ j, (Nsred271 δ T Ns j : ℝ)) =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ smallCoords271 δ T Ns), (Ns i : ℝ) := by
    calc (∏ j, (Nsred271 δ T Ns j : ℝ))
        = ∏ x : {i // i ∉ smallCoords271 δ T Ns}, (Ns x.1 : ℝ) :=
          Fintype.prod_equiv (largeEquiv271 δ T Ns) _ _ (fun j => rfl)
      _ = ∏ i ∈ Finset.univ.filter (fun i => i ∉ smallCoords271 δ T Ns),
            (Ns i : ℝ) :=
          (Finset.prod_subtype
            (Finset.univ.filter (fun i => i ∉ smallCoords271 δ T Ns))
            (fun i => by simp) (fun i => (Ns i : ℝ))).symm
  have h2 := Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => i ∈ smallCoords271 δ T Ns) (fun i => (Ns i : ℝ))
  have h3 : (∏ i, if i ∈ smallCoords271 δ T Ns then (Ns i : ℝ) else 1) =
      ∏ i ∈ Finset.univ.filter (fun i => i ∈ smallCoords271 δ T Ns), (Ns i : ℝ) :=
    (Finset.prod_filter _ _).symm
  rw [h1, h3]
  exact h2.symm

/-! ## §2. Mid-count transfer lemmas -/

/-- `midCount` is preserved under an additive Freiman-2 injection
(reflection gives surjectivity on triples, additivity+injectivity the
elsewhere). This is the dropped-coordinate step: `dropCoord271` is
additive on the nose (`dropCoord_add271`). -/
theorem midCount_image_eq271 {r r' : ℕ} {A : Finset (Fin r → ℤ)}
    {φ : (Fin r → ℤ) → (Fin r' → ℤ)}
    (hφ : Freiman2Hom261 A φ) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hinj : Set.InjOn φ A) :
    midCount261 (A.image φ) = midCount261 A := by
  unfold midCount261
  symm
  apply Finset.card_bij (fun t _ => (φ t.1, φ t.2.1, φ t.2.2))
  · intro t ht
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨⟨h1, h2, h3⟩, hsum⟩ := ht
    refine ⟨⟨Finset.mem_image.mpr ⟨t.1, h1, rfl⟩,
      Finset.mem_image.mpr ⟨t.2.1, h2, rfl⟩,
      Finset.mem_image.mpr ⟨t.2.2, h3, rfl⟩⟩, ?_⟩
    calc φ t.1 + φ t.2.1 = φ (t.1 + t.2.1) := (hadd _ _).symm
      _ = φ (t.2.2 + t.2.2) := by rw [hsum]
      _ = φ t.2.2 + φ t.2.2 := hadd _ _
  · intro t ht u hu htu
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product] at ht hu
    have ha1 : φ t.1 = φ u.1 := congrArg Prod.fst htu
    have ha2 : φ t.2.1 = φ u.2.1 := congrArg (fun q => q.2.1) htu
    have ha3 : φ t.2.2 = φ u.2.2 := congrArg (fun q => q.2.2) htu
    exact Prod.ext (hinj ht.1.1 hu.1.1 ha1)
      (Prod.ext (hinj ht.1.2.1 hu.1.2.1 ha2) (hinj ht.1.2.2 hu.1.2.2 ha3))
  · intro s hs
    obtain ⟨a, b, c⟩ := s
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product] at hs
    obtain ⟨⟨ha, hb, hc⟩, hsum⟩ := hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx, hy, hz⟩, hφ x hx y hy z hz z hz hsum⟩

/-- Diagonal triples: `|A| ≤ midCount A` (as in Sub327). -/
theorem card_le_midCount271 {r : ℕ} (A : Finset (Fin r → ℤ)) :
    A.card ≤ midCount261 A := by
  have hinj : Set.InjOn (fun a => (a, a, a)) (A : Set (Fin r → ℤ)) := by
    intro a _ b _ h
    exact congrArg Prod.fst h
  have hsub : A.image (fun a => (a, a, a)) ⊆ midTripleSet261 A := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, ha, ha⟩, trivial⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj] at hle

/-! ## §3. Enlarged constants and the factor inequalities -/

/-- Enlarged progression constant: `Cp810 (1/512)` plus twice the
`log₂` of the small-coordinate side bound `1024·r·T`. -/
noncomputable def Cp271 (r : ℕ) (T : ℝ) : ℝ :=
  Cp810 (1 / 512) + 2 * Real.logb 2 (1024 * (r : ℝ) * T) + 1

/-- Enlarged size constant: `Cs810 (1/512)` plus once the same term. -/
noncomputable def Cs271 (r : ℕ) (T : ℝ) : ℝ :=
  Cs810 (1 / 512) + Real.logb 2 (1024 * (r : ℝ) * T) + 1

theorem Cp271_nonneg271 {r : ℕ} {T : ℝ} (hT1 : 1 ≤ 1024 * (r : ℝ) * T) :
    0 ≤ Cp271 r T := by
  unfold Cp271
  have hlog : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T) :=
    Real.logb_nonneg (by norm_num) hT1
  linarith [Cp810_512_nonneg, hlog]

theorem Cs271_nonneg271 {r : ℕ} {T : ℝ} (hT1 : 1 ≤ 1024 * (r : ℝ) * T) :
    0 ≤ Cs271 r T := by
  unfold Cs271
  have hlog : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T) :=
    Real.logb_nonneg (by norm_num) hT1
  linarith [Cs810_512_nonneg, hlog]

/- Exponent comparison common to both factor lemmas:
`C·(r'·log₂r') ≤ C'·(r·log₂r)` when `C ≤ C'` and the slack term
dominates `log₂P`. Proved inline in the two lemmas below. -/

/-- Many-progressions factor transfer:
`r^{-(Cp271·r)} ≤ r'^{-(Cp810·r')} / P²` whenever
`log₂P ≤ r·log₂(1024·r·T)`. The `P²` is the sharp slice loss
(`|Ared| ≥ |A|/P`); it is absorbed by the `2·log₂(1024·r·T)` slack in
`Cp271` and `log₂r ≥ 1`. -/
theorem factor_many271 {r r' : ℕ} {T P : ℝ}
    (hr2 : 2 ≤ r) (hr'2 : 2 ≤ r') (hr'le : r' ≤ r)
    (hPpos : 0 < P)
    (hPlog : Real.logb 2 P ≤ (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T))
    (hT1 : 1 ≤ 1024 * (r : ℝ) * T) :
    (r : ℝ) ^ (-(Cp271 r T * (r : ℝ))) ≤
      (r' : ℝ) ^ (-(Cp810 (1 / 512) * (r' : ℝ))) / P ^ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr'pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (show 0 < r' by omega)
  have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T) :=
    Real.logb_nonneg (by norm_num) hT1
  have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
  have hL'0 : 0 ≤ Real.logb 2 (r' : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ r' by omega))
  have hmono : (r' : ℝ) * Real.logb 2 (r' : ℝ) ≤
      (r : ℝ) * Real.logb 2 (r : ℝ) :=
    mul_le_mul (by exact_mod_cast hr'le)
      (logb2_mono271 hr'pos (by exact_mod_cast hr'le)) hL'0 (by positivity)
  have hCpE : (0 : ℝ) ≤ Cp810 (1 / 512) := Cp810_512_nonneg
  have h1 : Cp810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) ≤
      Cp810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ)) :=
    mul_le_mul_of_nonneg_left hmono hCpE
  have haL : Real.logb 2 (1024 * (r : ℝ) * T) ≤
      Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ) :=
    le_mul_of_one_le_right ha0 hL1
  have h2 : 2 * Real.logb 2 P ≤
      (2 * (r : ℝ)) * (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left haL
      (show (0 : ℝ) ≤ 2 * (r : ℝ) by positivity)
    linarith [hPlog, hmul]
  have hexp : Cp810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) +
        2 * Real.logb 2 P ≤
      Cp271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by
    have h3 : Cp271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) =
        Cp810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ)) +
          (2 * (r : ℝ)) *
            (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) +
          (r : ℝ) * Real.logb 2 (r : ℝ) := by
      unfold Cp271; ring
    rw [h3]
    have hrLnn : (0 : ℝ) ≤ (r : ℝ) * Real.logb 2 (r : ℝ) :=
      mul_nonneg hrpos.le (le_trans zero_le_one hL1)
    linarith [h1, h2, hrLnn]
  have eP : (P : ℝ) ^ (2 : ℕ) = (2 : ℝ) ^ (2 * Real.logb 2 P) := by
    rw [show (2 : ℝ) * Real.logb 2 P = Real.logb 2 P * ((2 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hPpos, Real.rpow_natCast]
  rw [rpow_eq265 hrpos, rpow_eq265 hr'pos, eP,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [hexp]

/-- Size factor transfer:
`r^{-(Cs271·r)} ≤ r'^{-(Cs810·r')} / P` (one power of the slice loss). -/
theorem factor_size271 {r r' : ℕ} {T P : ℝ}
    (hr2 : 2 ≤ r) (hr'2 : 2 ≤ r') (hr'le : r' ≤ r)
    (hPpos : 0 < P)
    (hPlog : Real.logb 2 P ≤ (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T))
    (hT1 : 1 ≤ 1024 * (r : ℝ) * T) :
    (r : ℝ) ^ (-(Cs271 r T * (r : ℝ))) ≤
      (r' : ℝ) ^ (-(Cs810 (1 / 512) * (r' : ℝ))) / P := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr'pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (show 0 < r' by omega)
  have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T) :=
    Real.logb_nonneg (by norm_num) hT1
  have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
  have hL'0 : 0 ≤ Real.logb 2 (r' : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ r' by omega))
  have hmono : (r' : ℝ) * Real.logb 2 (r' : ℝ) ≤
      (r : ℝ) * Real.logb 2 (r : ℝ) :=
    mul_le_mul (by exact_mod_cast hr'le)
      (logb2_mono271 hr'pos (by exact_mod_cast hr'le)) hL'0 (by positivity)
  have hCsE : (0 : ℝ) ≤ Cs810 (1 / 512) := Cs810_512_nonneg
  have h1 : Cs810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) ≤
      Cs810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ)) :=
    mul_le_mul_of_nonneg_left hmono hCsE
  have haL : Real.logb 2 (1024 * (r : ℝ) * T) ≤
      Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ) :=
    le_mul_of_one_le_right ha0 hL1
  have h2 : Real.logb 2 P ≤
      (r : ℝ) * (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left haL hrpos.le
    linarith [hPlog, hmul]
  have hexp : Cs810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) +
        Real.logb 2 P ≤
      Cs271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by
    have h3 : Cs271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) =
        Cs810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ)) +
          (r : ℝ) *
            (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) +
          (r : ℝ) * Real.logb 2 (r : ℝ) := by
      unfold Cs271; ring
    rw [h3]
    have hrLnn : (0 : ℝ) ≤ (r : ℝ) * Real.logb 2 (r : ℝ) :=
      mul_nonneg hrpos.le (le_trans zero_le_one hL1)
    linarith [h1, h2, hrLnn]
  have eP : (P : ℝ) = (2 : ℝ) ^ (Real.logb 2 P) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hPpos).symm
  rw [rpow_eq265 hrpos, rpow_eq265 hr'pos, eP,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [hexp]

/-! ## §4. Reduced outcome, reduced form, rank-1 interface -/

/-- **Reduced-rank outcome at decoupled parameters** (`r'` = ambient
rank of the reduced set, `r` = original rank entering δ, ε = 1/512):
many progressions with factor `r'^{-(Cp·r')}`, or a Freiman-2
relabelling with size `r'^{-(Cs·r')}|A'|` and either a nice image at
`IsNice810 (delta269 r)` with density retention `(1-5ε)`, or an
increment `(1+ε/2)`. This is `Prop810Outcome810` with the δ and the
`r`-power bases decoupled from the ambient rank. -/
def Outcome270 {r' : ℕ} (Ns' : Fin r' → ℕ) (A' : Finset (Fin r' → ℤ))
    (ε δ : ℝ) (Cp Cs : ℝ) : Prop :=
  (r' : ℝ) ^ (-(Cp * (r' : ℝ))) * density261 A' (box261 Ns') * (A'.card : ℝ) ^ 2
      ≤ (midCount261 A' : ℝ)
    ∨ ∃ (r'' : ℕ) (Ns'' : Fin r'' → ℕ) (A'' : Finset (Fin r' → ℤ))
        (φ : (Fin r' → ℤ) → (Fin r'' → ℤ)),
        A'' ⊆ A' ∧ (∀ a ∈ A'', φ a ∈ box261 Ns'') ∧ Freiman2Hom261 A'' φ
          ∧ r'' ≤ r'
          ∧ (r' : ℝ) ^ (-(Cs * (r' : ℝ))) * (A'.card : ℝ) ≤ (A''.card : ℝ)
          ∧ (((1 - 5 * ε) * density261 A' (box261 Ns')
                ≤ (A''.card : ℝ) / ((box261 Ns'').card : ℝ)
              ∧ IsNice810 δ Ns'' (A''.image φ))
            ∨ ((1 + ε / 2) * density261 A' (box261 Ns')
                ≤ (A''.card : ℝ) / ((box261 Ns'').card : ℝ)))

/-- **Remaining lemma (isolated)**: Prop 8.10 at reduced rank `r'`
with δ decoupled to the original rank `r` (`δ = (1/512)/(2r)`),
ε = 1/512, explicit constants `Cp810 (1/512)`, `Cs810 (1/512)`.
A bounds-only copy of Sub307 `prop810810`'s proof with `(r', δ, ε)`
decoupled proves exactly this (see report §3 for why Sub307's
statement at either `ε = 1/512` or `εred = (r'/r)(1/512)` does not
transfer). -/
def Reduced810Form270 : Prop :=
  ∀ {r' r : ℕ} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)},
    2 ≤ r' → r' ≤ r → A' ⊆ box261 Ns' →
    PrimeSupply810 (delta269 r) Ns' →
    (∀ p : Fin r' → ℕ,
      (∀ i, delta269 r * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ delta269 r * (Ns' i : ℝ)) →
      SmoothingInput810 (delta269 r) (1 / 512) Ns' A' p) →
    (∀ p : Fin r' → ℕ, AlignmentInput810 (delta269 r) p) →
    Outcome270 Ns' A' (1 / 512) (delta269 r)
      (Cp810 (1 / 512)) (Cs810 (1 / 512))

/-- **Rank-1 interface (amended form, stated at the original rank)**:
when exactly one coordinate is large (`#{large} = 1`, so the reduced
rank is 1 and the reduced outcome is false by Sub313), the original
configuration at rank `r ≥ 2` nevertheless has the full
`Prop810Outcome810` outcome. This is the exact remaining interface;
it is *not* Sub322's `hRank1Needed269` shape (false, Sub327) nor a
rank-1 outcome (false, Sub313). See report §4. -/
def Rank1Form270 (Cp Cs : ℕ → ℝ) : Prop :=
  ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
    2 ≤ r → A ⊆ box261 Ns → (∀ i, 0 < Ns i) →
    Fintype.card {i // i ∉ smallCoords271 (delta269 r) (T271 r) Ns} = 1 →
    Prop810Outcome810 Ns A (1 / 512) (Cp r) (Cs r)

/-- Niceness clause (1) at a collapsed (side-1) coordinate fails:
a side of length `1` is not prime. Hence niceness cannot be
re-embedded to the original rank with side-1 coordinates; the
outcome must be stated at its output rank (as
`Prop810Outcome810` allows), which is what the transfer in §5 does. -/
theorem not_isNice810_of_side_one271 {r : ℕ} {δ : ℝ} {Ns' : Fin r → ℕ}
    {B : Finset (Fin r → ℤ)} {i : Fin r} (hi : Ns' i = 1) :
    ¬ IsNice810 δ Ns' B := by
  intro h
  have hprime := (h.1 i).1
  rw [hi] at hprime
  exact (by norm_num : ¬ Nat.Prime 1) hprime

/-! ## §5. Dropped-coordinate transfer lemmas -/

theorem freiman_drop271 {r : ℕ} {δ T : ℝ} {Ns : Fin r → ℕ}
    {slice : Finset (Fin r → ℤ)} {v : Fin r → ℤ}
    (hfix : ∀ a ∈ slice, ∀ i, i ∈ smallCoords271 δ T Ns → a i = v i) :
    Freiman2Hom261 slice (dropCoord271 δ T Ns) := by
  intro x hx y hy u hu z hz hsum
  funext i
  by_cases hi : i ∈ smallCoords271 δ T Ns
  · simp only [Pi.add_apply]
    rw [hfix x hx i hi, hfix y hy i hi, hfix u hu i hi, hfix z hz i hi]
  · have h := congrFun hsum ((largeEquiv271 δ T Ns).symm ⟨i, hi⟩)
    have he : ((largeEquiv271 δ T Ns
        ((largeEquiv271 δ T Ns).symm ⟨i, hi⟩)).1) = i := by
      rw [Equiv.apply_symm_apply]
    simp only [Pi.add_apply] at h ⊢
    simp only [dropCoord271, he] at h
    exact h

theorem injOn_drop271 {r : ℕ} {δ T : ℝ} {Ns : Fin r → ℕ}
    {slice : Finset (Fin r → ℤ)} {v : Fin r → ℤ}
    (hfix : ∀ a ∈ slice, ∀ i, i ∈ smallCoords271 δ T Ns → a i = v i) :
    Set.InjOn (dropCoord271 δ T Ns) slice := by
  intro a ha b hb hab
  funext i
  by_cases hi : i ∈ smallCoords271 δ T Ns
  · rw [hfix a ha i hi, hfix b hb i hi]
  · have h := congrFun hab ((largeEquiv271 δ T Ns).symm ⟨i, hi⟩)
    simp only [dropCoord271, Equiv.apply_symm_apply] at h
    exact h

theorem drop_mem_box271 {r : ℕ} {δ T : ℝ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} (hA : A ⊆ box261 Ns)
    {a : Fin r → ℤ} (ha : a ∈ A) :
    dropCoord271 δ T Ns a ∈ box261 (Nsred271 δ T Ns) := by
  rw [mem_box261]
  intro j
  exact (mem_box261 Ns a).mp (hA ha) ((largeEquiv271 δ T Ns j).1)

theorem box_card_cast271 {r : ℕ} (M : Fin r → ℕ) :
    ((box261 M).card : ℝ) = ∏ i, (M i : ℝ) := by
  rw [card_box261]
  push_cast
  rfl

/-! ## §6. Main theorem `hProp810_v3` -/

/-- **Small-branch discharger**: for every configuration at rank
`r ≥ 2`, `Prop810Outcome810` at ε = 1/512 with the enlarged explicit
constants `Cp271 r (T271 r)`, `Cs271 r (T271 r)`, modulo exactly
`Reduced810Form270`, the δ-decoupled smoothing/alignment inputs, and
`Rank1Form270` (the last only when `#{large} = 1`). No prime-supply
hypothesis at the original configuration: the partition at the
monotone threshold `T271 r` supplies it at the reduced rank
(`X0fam271_le_T271` + Sub309 via `X0fam271_spec`). -/
theorem hProp810_v3 (hRed : Reduced810Form270)
    (hSmooth270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)}
      {δ : ℝ}, ∀ p : Fin r' → ℕ,
      (∀ i, δ * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ δ * (Ns' i : ℝ)) →
      SmoothingInput810 δ (1 / 512) Ns' A' p)
    (hAlign270 : ∀ {r' : ℕ} {δ : ℝ}, ∀ p : Fin r' → ℕ,
      AlignmentInput810 δ p)
    (hRank1 : Rank1Form270 (fun r => Cp271 r (T271 r))
      (fun r => Cs271 r (T271 r))) :
    ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) (Cp271 r (T271 r)) (Cs271 r (T271 r)) := by
  intro r Ns A hr2 hAsub
  classical
  by_cases hAempty : A = ∅
  · subst hAempty
    unfold Prop810Outcome810
    left
    simp [density261]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hNpos : ∀ i, 0 < Ns i := Ns_pos_of_nonempty_subset_box hAne hAsub
    have hrpos : 0 < r := by omega
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hT1 : (1 : ℝ) ≤ 1024 * (r : ℝ) * T271 r := one_le_1024_mul_T271 hrpos
    -- partition + simultaneous slice fixing of the small coordinates
    obtain ⟨v, slice, -, hslice_sub, hslice_fixed, hcard_slice, -, -, -, -, -⟩ :=
      exists_simultaneous_sliceFix270 hAsub hNpos
        (smallCoords271 (delta269 r) (T271 r) Ns)
    -- reduced data
    set r' := Fintype.card
      {i // i ∉ smallCoords271 (delta269 r) (T271 r) Ns} with hr'def
    set Ared := slice.image (dropCoord271 (delta269 r) (T271 r) Ns) with hAreddef
    have hr'le : r' ≤ r := by
      rw [hr'def]
      simpa [Fintype.card_fin] using
        Fintype.card_subtype_le (fun i => i ∉ smallCoords271 (delta269 r) (T271 r) Ns)
    have hfreeDrop : Freiman2Hom261 slice (dropCoord271 (delta269 r) (T271 r) Ns) :=
      freiman_drop271 hslice_fixed
    have hinjDrop : Set.InjOn (dropCoord271 (delta269 r) (T271 r) Ns) slice :=
      injOn_drop271 hslice_fixed
    have hcardAredR : ((Ared).card : ℝ) = (slice.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn hinjDrop
    have hAredsub : Ared ⊆ box261 (Nsred271 (delta269 r) (T271 r) Ns) := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact drop_mem_box271 hAsub (hslice_sub ha)
    -- the small product and its positivity / log bound
    have hfacpos : ∀ i, (0 : ℝ) <
        (if i ∈ smallCoords271 (delta269 r) (T271 r) Ns then (Ns i : ℝ) else 1) := by
      intro i
      by_cases hi : i ∈ smallCoords271 (delta269 r) (T271 r) Ns
      · rw [if_pos hi]; exact_mod_cast hNpos i
      · rw [if_neg hi]; norm_num
    have hPpos : (0 : ℝ) < ∏ i, (if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
        then (Ns i : ℝ) else 1) :=
      Finset.prod_pos (fun i _ => hfacpos i)
    have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T271 r) :=
      Real.logb_nonneg (by norm_num) hT1
    have hlogP : Real.logb 2 (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
          then (Ns i : ℝ) else 1) ≤
        (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) := by
      rw [logb2_prod_eq271 (fun i _ => (hfacpos i).ne')]
      calc (∑ i, Real.logb 2 (if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
              then (Ns i : ℝ) else 1))
          ≤ ∑ _i : Fin r, Real.logb 2 (1024 * (r : ℝ) * T271 r) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i ∈ smallCoords271 (delta269 r) (T271 r) Ns
            · rw [if_pos hi]
              exact logb2_mono271 (by exact_mod_cast hNpos i)
                (ns_le_of_small271 hrpos (mem_smallCoords271.mp hi))
            · rw [if_neg hi, Real.logb_one]; exact ha0
        _ = (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- density does not decrease under fixing+dropping (factor 1)
    have hlargepos : (0 : ℝ) < ∏ j, (Nsred271 (delta269 r) (T271 r) Ns j : ℝ) := by
      refine Finset.prod_pos fun j _ => ?_
      show (0 : ℝ) < ((Ns ((largeEquiv271 (delta269 r) (T271 r) Ns j).1) : ℕ) : ℝ)
      exact_mod_cast hNpos _
    have hμred : density261 A (box261 Ns) ≤
        density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) := by
      unfold density261
      rw [hcardAredR, box_card_cast271 Ns, box_card_cast271 (Nsred271 (delta269 r) (T271 r) Ns),
        prod_split271 (delta269 r) (T271 r) Ns, ← div_div]
      exact (div_le_div_iff_of_pos_right hlargepos).mpr hcard_slice
    have hAleP : (A.card : ℝ) ≤
        (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns then (Ns i : ℝ) else 1) *
          (Ared.card : ℝ) := by
      rw [hcardAredR]
      have h := (div_le_iff₀ hPpos).mp hcard_slice
      linarith [h]
    rcases (show r' = 0 ∨ r' = 1 ∨ 2 ≤ r' by omega) with h0 | h1 | h2r'
    · -- r' = 0: every coordinate is small; direct many-progressions.
      have hallS : ∀ i, i ∈ smallCoords271 (delta269 r) (T271 r) Ns := by
        intro i
        by_contra hi
        have hpos : 0 < r' := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        omega
      have hNsle : ∀ i, (Ns i : ℝ) ≤ 1024 * (r : ℝ) * T271 r := fun i =>
        ns_le_of_small271 hrpos (mem_smallCoords271.mp (hallS i))
      have hprodle : (∏ i, (Ns i : ℝ)) ≤ (1024 * (r : ℝ) * T271 r) ^ r := by
        calc (∏ i, (Ns i : ℝ)) ≤ ∏ _i : Fin r, (1024 * (r : ℝ) * T271 r) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hNsle i)
          _ = (1024 * (r : ℝ) * T271 r) ^ r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hAcardle : (A.card : ℝ) ≤ (1024 * (r : ℝ) * T271 r) ^ r := by
        have h1 : (A.card : ℝ) ≤ ((box261 Ns).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hAsub
        rw [box_card_cast271 Ns] at h1
        exact le_trans h1 hprodle
      have hBTpos : (0 : ℝ) < 1024 * (r : ℝ) * T271 r := lt_of_lt_of_le one_pos hT1
      have hkey : (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
          ((1024 * (r : ℝ) * T271 r) ^ r) ≤ 1 := by
        have eB : ((1024 * (r : ℝ) * T271 r) ^ r) =
            (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r)) := by
          rw [mul_comm ((r : ℝ)) (Real.logb 2 (1024 * (r : ℝ) * T271 r)),
            Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hBTpos, Real.rpow_natCast]
        have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
        have hCpnn : (0 : ℝ) ≤ Cp271 r (T271 r) := Cp271_nonneg271 hT1
        have hAge : Real.logb 2 (1024 * (r : ℝ) * T271 r) ≤ Cp271 r (T271 r) := by
          unfold Cp271
          linarith [Cp810_512_nonneg, ha0]
        have hexp : -((Cp271 r (T271 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
            (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) ≤ 0 := by
          have hmul1 : Real.logb 2 (1024 * (r : ℝ) * T271 r) * (r : ℝ) ≤
              Cp271 r (T271 r) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hAge hrR.le
          have hmul2 : Cp271 r (T271 r) * (r : ℝ) ≤
              (Cp271 r (T271 r) * (r : ℝ)) * Real.logb 2 (r : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg hCpnn hrR.le) hL1
          have hcomm : (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) =
              Real.logb 2 (1024 * (r : ℝ) * T271 r) * (r : ℝ) := mul_comm _ _
          linarith [hmul1, hmul2, hcomm.le]
        rw [rpow_eq265 hrR, eB, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        calc (2 : ℝ) ^ (-((Cp271 r (T271 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
              (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r))
            ≤ (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 := Real.rpow_zero 2
      have hμA : density261 A (box261 Ns) * (A.card : ℝ) ≤
          (1024 * (r : ℝ) * T271 r) ^ r := by
        have h := mul_le_mul (density261_le_one hAsub) hAcardle
          (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using h
      unfold Prop810Outcome810
      left
      calc (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
            density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          = ((r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ)))) *
              (density261 A (box261 Ns) * (A.card : ℝ)) * (A.card : ℝ) := by ring
        _ ≤ ((r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ)))) *
              ((1024 * (r : ℝ) * T271 r) ^ r) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμA (Real.rpow_nonneg hrR.le _))
              (Nat.cast_nonneg _)
        _ ≤ 1 * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg _)
        _ ≤ ((midCount261 A : ℕ) : ℝ) := by
            have hdiag : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast card_le_midCount271 A
            simpa using hdiag
    · -- r' = 1: the isolated rank-1 interface.
      have h1' : Fintype.card
          {i // i ∉ smallCoords271 (delta269 r) (T271 r) Ns} = 1 := by
        rw [← hr'def]; exact h1
      exact hRank1 hr2 hAsub hNpos h1'
    · -- r' ≥ 2: reduced outcome + transfer back.
      have hPrimeRed : PrimeSupply810 (delta269 r)
          (Nsred271 (delta269 r) (T271 r) Ns) := by
        refine (X0fam271_spec r').2 (delta269 r) _ fun j => ?_
        have hiS := (largeEquiv271 (delta269 r) (T271 r) Ns j).2
        have hTle := not_mem_smallCoords271 hiS
        exact le_trans (X0fam271_le_T271 hr'le) hTle
      have hRedOut := hRed (r' := r') (r := r) h2r' hr'le hAredsub hPrimeRed
        (hSmooth270 (Ns' := Nsred271 (delta269 r) (T271 r) Ns) (A' := Ared)
          (δ := delta269 r))
        (hAlign270 (δ := delta269 r))
      unfold Outcome270 at hRedOut
      rcases hRedOut with hmany | hsecond
      · -- many progressions transfer (subset monotonicity of midCount)
        have hmidEq : (midCount261 Ared : ℝ) = (midCount261 slice : ℝ) := by
          exact_mod_cast midCount_image_eq271 hfreeDrop
            (fun x y => dropCoord_add271 _ _ _ x y) hinjDrop
        have hfac := factor_many271 hr2 h2r' hr'le hPpos hlogP hT1
        unfold Prop810Outcome810
        left
        calc (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
              density261 A (box261 Ns) * (A.card : ℝ) ^ 2
            = (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
                (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
          _ ≤ (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hrR.le _)
              have hsq : (A.card : ℝ) ^ 2 ≤
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hAleP 2
              calc density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                  ≤ density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                      ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                        then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                    mul_le_mul hμred hsq (pow_nonneg (Nat.cast_nonneg _) _)
                      (density261_nonneg _ _)
                _ = (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                      then (Ns i : ℝ) else 1) ^ 2 *
                      (density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                        (Ared.card : ℝ) ^ 2) := by ring
          _ ≤ (((r' : ℝ) ^ (-(Cp810 (1 / 512) * (r' : ℝ)))) /
                (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hfac
                (mul_nonneg (pow_nonneg hPpos.le _)
                  (mul_nonneg (density261_nonneg _ _)
                    (pow_nonneg (Nat.cast_nonneg _) _)))
          _ = (r' : ℝ) ^ (-(Cp810 (1 / 512) * (r' : ℝ))) *
                density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                (Ared.card : ℝ) ^ 2 := by
              have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
              field_simp
          _ ≤ ((midCount261 Ared : ℕ) : ℝ) := hmany
          _ = ((midCount261 slice : ℕ) : ℝ) := hmidEq
          _ ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast midCount261_mono hslice_sub
      · obtain ⟨r'', Ns'', Ared'', φred, hAred''sub, hφredbox, hφredfree,
            hr''le, hsizeRed, hbranchRed⟩ := hsecond
        -- pull the reduced subset back to the slice
        set A'orig := slice.filter
          (fun a => dropCoord271 (delta269 r) (T271 r) Ns a ∈ Ared'') with hA'origdef
        have hA'orig_sub_slice : A'orig ⊆ slice := Finset.filter_subset _ _
        have himageDrop : A'orig.image (dropCoord271 (delta269 r) (T271 r) Ns) =
            Ared'' := by
          apply Finset.Subset.antisymm
          · intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact (Finset.mem_filter.mp ha).2
          · intro b hb
            have hbAred := hAred''sub hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbAred
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩, rfl⟩
        have hcardOrigR : ((A'orig).card : ℝ) = ((Ared'').card : ℝ) := by
          have himg := Finset.card_image_of_injOn
            (s := A'orig) (f := dropCoord271 (delta269 r) (T271 r) Ns)
            (hinjDrop.mono (Finset.coe_subset.mpr hA'orig_sub_slice))
          rw [himageDrop] at himg
          exact_mod_cast himg.symm
        have hφorigfree : Freiman2Hom261 A'orig
            (φred ∘ dropCoord271 (delta269 r) (T271 r) Ns) :=
          Freiman2Hom261.comp261 (hfreeDrop.restrict261 hA'orig_sub_slice)
            (by rw [himageDrop]; exact hφredfree)
        have hsizeOrig : (r : ℝ) ^ (-(Cs271 r (T271 r) * (r : ℝ))) * (A.card : ℝ) ≤
            ((A'orig).card : ℝ) := by
          have hfac := factor_size271 hr2 h2r' hr'le hPpos hlogP hT1
          calc (r : ℝ) ^ (-(Cs271 r (T271 r) * (r : ℝ))) * (A.card : ℝ)
              ≤ (r : ℝ) ^ (-(Cs271 r (T271 r) * (r : ℝ))) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hAleP (Real.rpow_nonneg hrR.le _)
            _ ≤ (((r' : ℝ) ^ (-(Cs810 (1 / 512) * (r' : ℝ)))) /
                  (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1)) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hfac (mul_nonneg hPpos.le (Nat.cast_nonneg _))
            _ = (r' : ℝ) ^ (-(Cs810 (1 / 512) * (r' : ℝ))) * (Ared.card : ℝ) := by
                have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
                field_simp
            _ ≤ ((Ared'').card : ℝ) := hsizeRed
            _ = ((A'orig).card : ℝ) := hcardOrigR.symm
        have himageφ : A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271 r) Ns) =
            Ared''.image φred := by
          rw [← Finset.image_image, himageDrop]
        have hbranchOrig :
            (((1 - 5 * (1 / 512)) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ)
              ∧ IsNice810 ((1 / 512) / (2 * (r : ℝ))) Ns''
                (A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271 r) Ns)))
            ∨ ((1 + (1 / 512) / 2) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ))) := by
          rcases hbranchRed with ⟨hdensret, hNice⟩ | hdensinc
          · refine Or.inl ⟨?_, ?_⟩
            · calc (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                  ≤ (1 - 5 * (1 / 512 : ℝ)) *
                      density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) :=
                    mul_le_mul_of_nonneg_left hμred (by norm_num)
                _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensret
                _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                    rw [hcardOrigR]
            · rw [himageφ]
              exact hNice
          · refine Or.inr ?_
            calc (1 + (1 / 512 : ℝ) / 2) * density261 A (box261 Ns)
                ≤ (1 + (1 / 512 : ℝ) / 2) *
                    density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) :=
                  mul_le_mul_of_nonneg_left hμred (by norm_num)
              _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensinc
              _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                  rw [hcardOrigR]
        unfold Prop810Outcome810
        refine Or.inr ⟨r'', Ns'', A'orig, φred ∘ dropCoord271 (delta269 r) (T271 r) Ns,
          hA'orig_sub_slice.trans hslice_sub, ?_, hφorigfree, le_trans hr''le hr'le,
          hsizeOrig, hbranchOrig⟩
        intro a ha
        show φred (dropCoord271 (delta269 r) (T271 r) Ns a) ∈ box261 Ns''
        exact hφredbox _ (Finset.mem_filter.mp ha).2

/-- **step269-consumption form**: `hProp810_v3` dominates record
constants exactly when they dominate `Cp271 r (T271 r)`,
`Cs271 r (T271 r)` (via Sub313 `outcome_mono`). -/
theorem hProp810_v3_of_le271 (hRed : Reduced810Form270)
    (hSmooth270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)}
      {δ : ℝ}, ∀ p : Fin r' → ℕ,
      (∀ i, δ * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ δ * (Ns' i : ℝ)) →
      SmoothingInput810 δ (1 / 512) Ns' A' p)
    (hAlign270 : ∀ {r' : ℕ} {δ : ℝ}, ∀ p : Fin r' → ℕ,
      AlignmentInput810 δ p)
    (hRank1 : Rank1Form270 (fun r => Cp271 r (T271 r))
      (fun r => Cs271 r (T271 r)))
    {CpR CsR : ℝ} (hCp : ∀ r, Cp271 r (T271 r) ≤ CpR)
    (hCs : ∀ r, Cs271 r (T271 r) ≤ CsR) :
    ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) CpR CsR := by
  intro r Ns A hr hAsub
  exact outcome_mono (by omega) (hCp r) (hCs r)
    (hProp810_v3 hRed hSmooth270 hAlign270 hRank1 hr hAsub)

end Erdos787Analytic.Sub331Prop810V3

#print axioms Erdos787Analytic.Sub331Prop810V3.hProp810_v3
#print axioms Erdos787Analytic.Sub331Prop810V3.factor_many271
#print axioms Erdos787Analytic.Sub331Prop810V3.factor_size271
#print axioms Erdos787Analytic.Sub331Prop810V3.midCount_image_eq271
#print axioms Erdos787Analytic.Sub331Prop810V3.prod_split271
