import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub255FibreUniform
import Erdos787Analytic.Sub402WeightedAt
import Erdos787Analytic.Sub438Trim

/-!
# Sub476: can Terminal460 be produced directly from unconditional KM?

Scratch only: `C:\Temp\opencode\sub476_km.lean` (+ `.md` report).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub476_km.lean` (retry once on olean errors).
No `sorry` / `native_decide`.

## Verdict (proved skeleton + obstruction below)

* At the single scale `Γ = ∅`, `B = G = ZMod N`, `X'_j = S`,
  `W_j = 2S = twoS38 S`, `γ_j = γmax = max(exp(-C442g·H), |S|/N)`,
  `m = |S|`, **every** field of `Terminal460` (Sub462Final:858) except
  `Z438 ≥ 2^{-k}` is elementary in-file (§3: `γ`–floor is
  `le_max_left`, the volume floors follow from `Nα ≤ |S|` and
  `exp(-·) ≤ 1`, `0 < m` from `α > 0` for `k ≥ 1`).  The natural
  density choice `γ = |S|/N` also passes the `γ`–floor for `k ≥ 2`
  (`gammaConstDens_floor476`, via Sub447 `log_alpha_inv_le442`).
* `Z438 ≥ 2^{-k}` at constant scales is, via Sub457 `terminal_Z455`
  (= Sub441 `two_sided438`), exactly the three tests Row/C2/G2k for
  `kernel455`.  Named hypothesis `ConstTests476` (§3) packages them;
  `terminal460_of_constTests476` then proves `Terminal460` with **KM
  unused**.  So the whole question is whether KM supplies the tests.
* It does not, at the level proved here: KM (`KMInput230le265`,
  integer sets `T ⊆ [0,M]`, `|T| ≤ M` only — §0 spec) transfers to
  `ZMod N` only through representatives at `M = N`
  (`km_midRep476`, Sub230 §2 transfer), giving the **level-0** pair
  bound `km_pairSet476` and, for every `E ⊆ S`, the per-fibre bound
  `km_fibre_loss476` with **E-dependent loss**
  `exp(CKM·(log(2N/|E|))¹²)`.  This is the hp1 shape
  (Sub370 `km_level0_only279`, restated as
  `km_level0_produced476`): one fibre `E = S`, `r = 0`.
* Quantitatively the KM factor is far below what even the *average*
  Row test needs at constant scales: `km_factor_insufficient476`
  (§4) shows `exp(-CKM·ℓ¹²) < (1-1/d)·γdens` once
  `ℓ + log 2 < CKM·ℓ¹²` (`ℓ = log(2N/|S|)`, `γdens = 2e^{-ℓ}`), and
  `exists_large_gap476` shows this gap holds for all large `ℓ` at
  any fixed `CKM > 0`.  Per-coordinate Row (after `trim438`, §3
  `row_trim455` specialization) and the C2/G2k grid *upper* bounds
  need conditional richness / sampler cancellation, not a total
  lower bound.  The trim carrier branch is precisely where the
  435-iterator gain (Sub435/Sub454 `row_gain452` modulo
  `OutSpanDev452`) is consumed in-tree.
* Equivalence mapping (§5): KM + the named uniform fibre-loss bound
  `FibreLoss476` (for `E = S` and good fibres `E_y` only) ⇒ modular
  fibre bound ⇒ (Sub252 bridge, proved in-file
  `fibreUniformInt_of_modularFibres476`) `FibreUniformInt255` ⇒
  (Sub255 + Sub402) `WeightedAt`.  KM is used, but `FibreLoss476`
  is the sole missing input and is **not** the level-0 budget:
  at `E = S` it is the eventual Sub230 budget
  `CKM·(1000 log kf+3000)¹²+3 ≤ 363kf`; at fibres `E_y` it would
  need `CKM·ℓ_{E_y}¹² ≤ 363kf+3`, i.e. `ℓ_{E_y} ≲ kf^{1/12}`, while
  `goodPrefixes` only gives `|E_y| ≥ tau44 = τ₁/(2K)^{r-1}`,
  `K = 8exp(363kf)`, `r < kf` — an允许 scale `ℓ_{E_y} ~ kf²`.
  Hence KM-direct at constant scales is not a different route:
  it collapses to FibreUniform/WeightedAt again.  See the `.md`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub255FibreUniform
open Erdos787Analytic.Sub44Propagation
open scoped Pointwise

namespace Erdos787Analytic.Sub479KM

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Exact specifications (quoted by `Iff.rfl` / `rfl`) -/

/-- **KM quoted precisely** (`Sub302KmAssembly.KMInput230le265`, :83-88):
integers only, `T ⊆ [0,M]`, `0 < |T|`, and the correction `|T| ≤ M`.
No Bohr sets, no `ZMod p` subsets as stated; the `ZMod N` form is
only via representatives `T = {z.val}` at `M = N` (Sub230 §2). -/
theorem kmInput230le265_spec476 (C : ℝ) :
    KMInput230le265 C ↔
      ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
        T.card ≤ M →
        (T.card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
          ≤ midRepInt T :=
  Iff.rfl

/-- The literal `KMInput230` (Sub230:85-89) is the same without
`|T| ≤ M` (and is false as stated, Sub302 `not_kmInput230265`). -/
theorem kmInput230_spec476 (C : ℝ) :
    KMInput230 C ↔
      ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
        (T.card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
          ≤ midRepInt T :=
  Iff.rfl

/-- **Unconditional KM at the source** (Sub412:34-35), restated. -/
theorem exists_KM476 : ∃ C : ℝ, 0 < C ∧ KMInput230le265 C :=
  Erdos787Analytic.Sub412KMFinal.exists_KMInput412

/-- **`Z438` quoted** (Sub440Config:43-45): expectation over the
product of the parts `X' i` of `∏_{i<j} 1_{W_j}(x_i+x_j)/γ_j`. -/
theorem z438_def476 {k N : ℕ} (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) :
    Z438 X' W γ =
      weightedExpect (uniformWeight (Ω := Ω438 X'))
        (fun x => ∏ p : CollisionPair k, kernel438 W γ x.val p) :=
  rfl

/-- **`Dom438` quoted** (Sub440Config:51-53). -/
theorem dom438_spec476 {k N : ℕ} (X' : Fin k → Finset (ZMod N))
    (γ : Fin k → ℝ) (m : ℕ) :
    Dom438 X' γ m ↔
      (Fintype.card (CollisionPair k) : ℝ) / (m : ℝ) <
        (1 / (2 : ℝ) ^ k) * gammaProd438 γ :=
  Iff.rfl

/-- **`Terminal460` quoted verbatim** (Sub462Final:858-869). -/
theorem terminal460_spec476 :
    Erdos787Analytic.Sub462Final.Terminal460 ↔
      ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}, Odd N →
        1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
        (N : ℝ) * α ≤ (S.card : ℝ) →
        ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
          0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
          (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
          (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
          1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
          (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (m : ℝ) ∧
          (N : ℝ) * α * Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
            (m : ℝ) :=
  Iff.rfl

/-! ## §1. What KM gives at `ZMod N`: level-0 pair bound, per-fibre loss -/

/-- **KM at `ZMod N`, level 0** (Sub230 §2 transfer at `M = N`,
`|T| = |S| ≤ N`): `|S|²·exp(-CKM·ℓ¹²) ≤ midRepSum44 S`,
`ℓ = log(2N/|S|)`.  No density/budget hypothesis is needed in this
form; the budget only enters when the factor is converted to
`1/(8exp(363kf))` (Sub230 `hp1_prod209_km`). -/
theorem km_midRep476 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (hS : 0 < S.card) :
    (S.card : ℝ) ^ 2
        * Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12))
      ≤ Sub44Propagation.midRepSum44 S := by
  classical
  set R : Finset ℤ := S.image (fun z => ((z.val : ℤ))) with hRdef
  have hRcard : R.card = S.card := card_reps230 S
  have hRpos : 0 < R.card := by rw [hRcard]; exact hS
  have hcardle : R.card ≤ N := by
    rw [hRcard]
    have h := Finset.card_le_univ S
    rwa [ZMod.card N] at h
  have hKMapp := hKM N R (reps_subset_Icc230 S) hRpos hcardle
  rw [hRcard] at hKMapp
  exact le_trans hKMapp (midRepInt_reps_le_midRepSum44 S)

/-- Pair-set form of the level-0 bound (`pairSet241c S S =
midRepSum44 S` for odd `N`, the Sub255 `hbase` chain). -/
theorem km_pairSet476 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) (hS : 0 < S.card) :
    (S.card : ℝ) ^ 2
        * Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12))
      ≤ pairSet241c S S := by
  have hbase : pairSet241c S S = Sub44Propagation.midRepSum44 S := by
    rw [Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
      (y := (0 : Fin 0 → ZMod N)), ← pairSet_ext, extSet38_zero]
  rw [hbase]
  exact km_midRep476 hKM S hS

theorem pairSet241c_nonneg476 {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) :
    0 ≤ pairSet241c S U := by
  unfold pairSet241c
  exact Nat.cast_nonneg _

/-- **KM for a subset**: for `E ⊆ S`, the level-0 bound at `E`
transported to `pairSet S E` (monotonicity `2E ⊆ 2S`).  This is the
exact KM content available for a trim carrier `T ⊆ S` or a fibre
`E_y ⊆ S`. -/
theorem km_pairSet_subset476 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S E : Finset (ZMod N)}
    (hES : E ⊆ S) (hE : 0 < E.card) :
    (E.card : ℝ) ^ 2
        * Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12))
      ≤ pairSet241c S E := by
  classical
  refine le_trans (km_pairSet476 hKM hNodd E hE) ?_
  unfold pairSet241c
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro q hq
  rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
  refine ⟨hq.1, ?_⟩
  have hq2 : q.1 + q.2 ∈ twoS38 E := hq.2
  unfold twoS38 at hq2 ⊢
  obtain ⟨z, hzE, hz⟩ := Finset.mem_image.mp hq2
  exact Finset.mem_image.mpr ⟨z, hES hzE, hz⟩

/-- **Per-fibre KM bound with E-dependent loss** (rearranged):
`|E|² ≤ exp(CKM·ℓ_E¹²)·pairSet S E` for every nonempty `E ⊆ S`.
Compare `FibreUniformInt255` (Sub255:25-31), which needs the
*uniform* loss `K = 8exp(363kf)`, and the Row test (§4), which
needs loss `≈ 1/γ`. -/
theorem km_fibre_loss476 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S E : Finset (ZMod N)}
    (hES : E ⊆ S) (hE : 0 < E.card) :
    (E.card : ℝ) ^ 2 ≤
      Real.exp (CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12)
        * pairSet241c S E := by
  set X : ℝ := CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12 with hXdef
  have h := km_pairSet_subset476 hKM hNodd hES hE
  calc (E.card : ℝ) ^ 2
      = ((E.card : ℝ) ^ 2 * Real.exp (-X)) * Real.exp X := by
        rw [Real.exp_neg, mul_assoc, inv_mul_cancel₀ (Real.exp_pos X).ne',
          mul_one]
    _ ≤ pairSet241c S E * Real.exp X :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos X).le
    _ = Real.exp X * pairSet241c S E := mul_comm _ _

/-- **In-tree level-0-only statement, restated** (Sub370
`km_level0_only279`): at produced tuples KM + budget gives hp1 and
`Re(err215 S S) ≥ -α|S|²` — one fibre, `r = 0`.  No `1 ≤ r`
weighted bound and nothing restricted to `M_{D219}`. -/
theorem km_level0_produced476 {C : ℝ} (hC : 0 < C) (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hk2 : 2 ≤ kf)
    (hbudget : C * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (((X''.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)
      ∧ -((((X''.image f).card : ℝ) / (N : ℝ))
          * (((X''.image f).card : ℝ)) ^ 2)
        ≤ (Sub215FourierPair.err215 (X''.image f) (X''.image f)).re :=
  Erdos787Analytic.Sub370WeightedAt.km_level0_only279 hC hKM hk2 hbudget hprod

/-! ## §2. Small constant-scale helpers -/

theorem dd_pos476 {k : ℕ} (hk : 1 ≤ k) : 0 < Sub69MdblBound.Dd k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC1 : 0 < Sub69MdblBound.C1 := by
    unfold Sub69MdblBound.C1; positivity
  have harg : (0 : ℝ) <
      (800 * Sub69MdblBound.C1 ^ 2 * (k : ℝ) ^ 28) / (1 / 12) ^ 2 :=
    div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hC1 2)) (pow_pos hkR 28))
      (pow_pos (by norm_num) 2)
  have hC2pos : 0 < Sub69MdblBound.C2 k := by
    unfold Sub69MdblBound.C2
    exact Nat.ceil_pos.mpr harg
  have hC2R : (0 : ℝ) < (Sub69MdblBound.C2 k : ℝ) := by exact_mod_cast hC2pos
  unfold Sub69MdblBound.Dd
  exact mul_pos (mul_pos (pow_pos (by norm_num) 30) (pow_pos hC2R 6))
    (pow_pos (div_pos (mul_pos (by norm_num) hkR) (by norm_num)) 13)

theorem alpha_pos476 {k : ℕ} {α : ℝ} (hk : 1 ≤ k)
    (hlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) : 0 < α :=
  lt_of_lt_of_le
    (div_pos one_pos (mul_pos (by norm_num) (pow_pos (dd_pos476 hk) 4))) hlow

theorem card_pos476 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    (hαpos : 0 < α) (hαN : (N : ℝ) * α ≤ (S.card : ℝ)) : 0 < S.card := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hpos : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hNpos hαpos) hαN
  exact_mod_cast hpos

theorem cinit452_nonneg476 : (0 : ℝ) ≤ Cinit452 := by
  unfold Cinit452; norm_num

theorem cvol452_nonneg476 : (0 : ℝ) ≤ Cvol452 := by
  have h : (0 : ℝ) < Cvol452 := by
    unfold Cvol452 CL452 Ctot452 Crank452; positivity
  exact h.le

/-- `exp(-(C·H^e)) ≤ 1` for `C ≥ 0` (volume-floor factor). -/
theorem exp_neg_le_one476 {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) :
    Real.exp (-(C * x)) ≤ 1 := by
  calc Real.exp (-(C * x)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg hC hx])
    _ = 1 := Real.exp_zero

/-- Volume floor at constant scale: `Nα·exp(-(C·x)) ≤ |S|` from
`Nα ≤ |S|`.  This discharges both `m`-floors of `Terminal460` at
`m = |S|` with no Bohr shrinkage. -/
theorem vol_floor_const476 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α C x : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hαnn : (0 : ℝ) ≤ (N : ℝ) * α)
    (hαN : (N : ℝ) * α ≤ (S.card : ℝ)) :
    (N : ℝ) * α * Real.exp (-(C * x)) ≤ (S.card : ℝ) := by
  calc (N : ℝ) * α * Real.exp (-(C * x))
      ≤ ((N : ℝ) * α) * 1 :=
        mul_le_mul_of_nonneg_left (exp_neg_le_one476 hC hx) hαnn
    _ ≤ (S.card : ℝ) := by rw [mul_one]; exact hαN

/-! ## §3. Constant scales: all Terminal460 fields except `Z438`, and `Z438` modulo the tests -/

/-- Constant-scale `γ`: `max(exp(-C442g·H), |S|/N)`.  The `γ`-floor
field of `Terminal460` is then `le_max_left` for every `k`
(including the degenerate `k = 0, 1` the density choice would need
a case split for); for `k ≥ 2` the density itself already passes
(`gammaConstDens_floor476` below). -/
noncomputable def gammaConst476 (k N : ℕ) (S : Finset (ZMod N)) : ℝ :=
  max (Real.exp (-(C442g * H442 k))) ((S.card : ℝ) / (N : ℝ))

theorem gammaConst476_pos {k N : ℕ} (S : Finset (ZMod N)) :
    0 < gammaConst476 k N S :=
  lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)

theorem gammaConst476_floor {k N : ℕ} (S : Finset (ZMod N)) :
    Real.exp (-(C442g * H442 k)) ≤ gammaConst476 k N S :=
  le_max_left _ _

/-- The density choice `γ = |S|/N ≥ α` also passes the floor for
`k ≥ 2` (Sub447 `log_alpha_inv_le442`: `log α⁻¹ ≤ 4000H`,
`C442g = 5000`). -/
theorem gammaConstDens_floor476 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {α : ℝ} (hk2 : 2 ≤ k)
    (hlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (_hα1 : α ≤ 1)
    (hαN : (N : ℝ) * α ≤ (S.card : ℝ)) :
    Real.exp (-(C442g * H442 k)) ≤ (S.card : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : 0 < α :=
    lt_of_lt_of_le
      (div_pos one_pos (mul_pos (by norm_num) (pow_pos (dd_pos476 (by omega)) 4)))
      hlow
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hlogα : -(4000 * H442 k) ≤ Real.log α := by
    have h := log_alpha_inv_le442 hk2 hlow
    rw [Real.log_inv] at h
    linarith
  have hexpα : Real.exp (-(4000 * H442 k)) ≤ α := by
    rw [← Real.exp_log hαpos]
    exact Real.exp_le_exp.mpr hlogα
  have hexp_le : Real.exp (-(C442g * H442 k)) ≤ Real.exp (-(4000 * H442 k)) := by
    apply Real.exp_le_exp.mpr
    unfold C442g
    linarith [mul_nonneg (show (0 : ℝ) ≤ 5000 by norm_num) hHnn]
  have hαdens : α ≤ (S.card : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    calc α * (N : ℝ) = (N : ℝ) * α := mul_comm _ _
      _ ≤ (S.card : ℝ) := hαN
  exact le_trans hexp_le (le_trans hexpα hαdens)

/-- **The missing tests at constant scales (named hypothesis).**
Row/C2/G2k for `kernel455` on `X'_j = ↥S`, `W_j = twoS38 S`,
`γ_j = gammaConst476`, exactly as consumed by Sub457
`terminal_Z455` (= Sub441 `two_sided438`).  This is *not* proved
here; §4 shows KM's factor cannot supply even the average Row
bound. -/
def ConstTests476 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}, Odd N →
    1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
    (N : ℝ) * α ≤ (S.card : ℝ) →
    ∃ (B : ℝ) (p : ℕ), 1 ≤ B ∧ 2 ≤ p ∧ Even p ∧ ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
      (∀ i j : Fin k, i < j → ∀ (x y : ↥S),
        0 ≤ kernel455 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
              (fun _ : Fin k => gammaConst476 k N S) i j x y ∧
          kernel455 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
              (fun _ : Fin k => gammaConst476 k N S) i j x y ≤ B) ∧
      (∀ i j : Fin k, i < j → ∀ x : ↥S,
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          weightedExpect uniformWeight
            (kernel455 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
              (fun _ : Fin k => gammaConst476 k N S) i j x)) ∧
      (∀ i j : Fin k, i < j →
        uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
            (kernel455 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
              (fun _ : Fin k => gammaConst476 k N S) i j) ≤ (2 : ℝ) ^ (p + 1)) ∧
      (∀ i j : Fin k, i < j →
        uniformGridRawMoment (2 * k) (k * p)
            (kernel455 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
              (fun _ : Fin k => gammaConst476 k N S) i j) ≤ (2 : ℝ) ^ (k * p))

/-- `Z438 ≥ 2^{-k}` at constant scales from `ConstTests476`, via
Sub457 `terminal_Z455`.  KM is not used. -/
theorem z_const_of_tests476 (hTests : ConstTests476)
    {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ} (hNodd : Odd N)
    (hlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hαN : (N : ℝ) * α ≤ (S.card : ℝ)) :
    1 / (2 : ℝ) ^ k ≤
      Z438 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
        (fun _ : Fin k => gammaConst476 k N S) := by
  obtain ⟨B, p, hB, hp2, heven, hpL, hFB, hrow, hC2, hG2k⟩ :=
    hTests S hNodd hlow hα1 hαN
  refine terminal_Z455 (X' := fun _ : Fin k => S)
    (W := fun _ : Fin k => twoS38 S)
    (γ := fun _ : Fin k => gammaConst476 k N S) (B := B) (p := p) ?_ hB hp2 heven hpL
    hFB hrow hC2 hG2k
  intro i
  have hk1 : 1 ≤ k := by have h := i.2; omega
  have hαpos : 0 < α := alpha_pos476 hk1 hlow
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (card_pos476 hαpos hαN)
  exact ⟨s, hs⟩

/-- **Terminal460 at constant scales, modulo `ConstTests476`.**
All fields except `Z438` are proved here (the `k = 0` degenerate
case gets `m = |S|+1`, all `Fin 0` fields vacuous).  The hypothesis
`hKM` is accepted to match the proposed route and is *unused*:
the tests, not KM, are the input. -/
theorem terminal460_of_constTests476
    (_hKM : ∃ C : ℝ, 0 < C ∧ KMInput230le265 C)
    (hTests : ConstTests476) :
    Erdos787Analytic.Sub462Final.Terminal460 := by
  intro k N _inst S α hNodd hlow hα1 hαN
  have hW : ∀ j : Fin k, ∀ w ∈ twoS38 S, ∃ z ∈ S, w = z + z := by
    intro j w hw
    unfold twoS38 at hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
    exact ⟨z, hz, hzw.symm⟩
  have hZ : 1 / (2 : ℝ) ^ k ≤
      Z438 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
        (fun _ : Fin k => gammaConst476 k N S) :=
    z_const_of_tests476 hTests S hNodd hlow hα1 hαN
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨fun _ => S, fun _ => twoS38 S, fun _ => gammaConst476 0 N S,
      S.card + 1, by exact_mod_cast Nat.succ_pos _, ?_, ?_, ?_, ?_, hW, hZ, ?_, ?_⟩
    · intro i; exact (Nat.not_lt_zero _ i.2).elim
    · intro j; exact (Nat.not_lt_zero _ j.2).elim
    · intro j; exact (Nat.not_lt_zero _ j.2).elim
    · intro i; exact Finset.Subset.refl _
    · have hαnn : (0 : ℝ) ≤ (N : ℝ) * α :=
        mul_nonneg (Nat.cast_nonneg _)
          (le_trans (by positivity :
            (0 : ℝ) ≤ 1 / (17 * (Sub69MdblBound.Dd 0) ^ 4)) hlow)
      have h1 := vol_floor_const476 (S := S) (α := α)
        cinit452_nonneg476 (pow_nonneg (H442_pos 0).le 2) hαnn hαN
      refine le_trans h1 ?_
      push_cast
      have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
    · have hαnn : (0 : ℝ) ≤ (N : ℝ) * α :=
        mul_nonneg (Nat.cast_nonneg _)
          (le_trans (by positivity :
            (0 : ℝ) ≤ 1 / (17 * (Sub69MdblBound.Dd 0) ^ 4)) hlow)
      have h1 := vol_floor_const476 (S := S) (α := α)
        (C := Cvol452 * ((0 : ℕ) : ℝ) ^ 12) (x := (H442 0) ^ 5)
        (mul_nonneg cvol452_nonneg476 (pow_nonneg (Nat.cast_nonneg _) 12))
        (pow_nonneg (H442_pos 0).le 5) hαnn hαN
      refine le_trans h1 ?_
      push_cast
      have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hαpos : 0 < α := alpha_pos476 hk1 hlow
    have hSpos : 0 < S.card := card_pos476 hαpos hαN
    refine ⟨fun _ => S, fun _ => twoS38 S, fun _ => gammaConst476 k N S,
      S.card, hSpos, fun _ => le_rfl, fun _ => gammaConst476_pos S,
      fun _ => gammaConst476_floor S, fun _ => Finset.Subset.refl _, hW, hZ,
      ?_, ?_⟩
    · exact vol_floor_const476 cinit452_nonneg476
        (pow_nonneg (H442_pos k).le 2)
        (mul_pos (by exact_mod_cast NeZero.pos N) hαpos).le hαN
    · exact vol_floor_const476 (C := Cvol452 * (k : ℝ) ^ 12) (x := (H442 k) ^ 5)
        (mul_nonneg cvol452_nonneg476 (pow_nonneg (Nat.cast_nonneg _) 12))
        (pow_nonneg (H442_pos k).le 5)
        (mul_pos (by exact_mod_cast NeZero.pos N) hαpos).le hαN

/-- Combined form matching the proposed route: unconditional KM
(Sub412) + `ConstTests476` ⇒ `Terminal460`.  KM enters only as the
(unused) existential; the tests are the real input. -/
theorem terminal460_of_KM_and_constTests476 (hTests : ConstTests476) :
    Erdos787Analytic.Sub462Final.Terminal460 :=
  terminal460_of_constTests476 exists_KM476 hTests

/-! ## §3b. Trim at constant scales (unconditional counting; carrier = obstruction) -/

/-- `trim438` dichotomy at constant scales (Sub457 `row_trim455` =
Sub438Trim `trim438_spec438` at `d = 9216k²`, `X i = ↥S`,
`Xp j = univ`): kept rows satisfy Row; otherwise a carrier
`T i` of relative size `≥ 1/(10000·d·k)` with double average
`≤ 1 - 1/d`.  The carrier branch is not excluded by KM (§4); in
the 435-iterator it is converted to a density gain. -/
theorem trim_const476 {k N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hS : S.Nonempty) (hk : 0 < k) :
    ((∃ X'' : Fin k → Finset ↥S, ∃ T : Fin k → Finset ↥S,
      (∀ i, X'' i ⊆ Finset.univ) ∧
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j →
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          rowMean438 (kernel455 (fun _ : Fin k => S)
            (fun _ : Fin k => twoS38 S)
            (fun _ : Fin k => gammaConst476 k N S)) (fun _ => Finset.univ) i j x) ∧
      ∀ i, (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) *
            ((Fintype.card ↥S : ℝ)) ≤ ((X'' i).card : ℝ)) ∨
    (∃ (X'' : Fin k → Finset ↥S) (T : Fin k → Finset ↥S)
      (i j : Fin k), i < j ∧
      (1 / (10000 * (9216 * (k : ℝ) ^ 2) * (k : ℝ))) *
          ((Fintype.card ↥S : ℝ)) ≤ ((T i).card : ℝ) ∧
        (∑ x ∈ T i, ∑ y ∈ (Finset.univ : Finset ↥S),
          kernel455 (fun _ : Fin k => S) (fun _ : Fin k => twoS38 S)
            (fun _ : Fin k => gammaConst476 k N S) i j x y) /
            (((T i).card : ℝ) * ((Finset.univ : Finset ↥S).card : ℝ))
          ≤ 1 - 1 / (9216 * (k : ℝ) ^ 2) ∧
        ∀ x ∈ T i, rowMean438 (kernel455 (fun _ : Fin k => S)
          (fun _ : Fin k => twoS38 S)
          (fun _ : Fin k => gammaConst476 k N S)) (fun _ => Finset.univ) i j x
          < 1 - 1 / (9216 * (k : ℝ) ^ 2))) := by
  obtain ⟨s, hs⟩ := hS
  haveI : Nonempty ↥S := ⟨⟨s, hs⟩⟩
  haveI : ∀ i : Fin k, Nonempty ↥S := fun _ => ⟨⟨s, hs⟩⟩
  exact row_trim455 (kernel455 (fun _ : Fin k => S)
    (fun _ : Fin k => twoS38 S)
    (fun _ : Fin k => gammaConst476 k N S)) (fun _ => Finset.univ)
    (fun _ => Finset.univ_nonempty) hk

/-! ## §4. Quantitative obstruction: KM factor vs Row factor -/

/-- **KM factor insufficiency (abstract form).**  If
`ℓ + log 2 < CKM·ℓ¹²`, the KM pair factor `exp(-CKM·ℓ¹²)` is
strictly below `(1-1/d)·γdens` for every `d ≥ 2`, where
`γdens = 2e^{-ℓ} = |S|/N` at `ℓ = log(2N/|S|)`.  The Row test
needs pair count `≥ (1-1/d)·γ·|S|²` on average (summed over rows);
KM supplies only `exp(-CKM·ℓ¹²)·|S|²`. -/
theorem km_factor_insufficient476 {CKM ℓ γd d : ℝ}
    (hγ : γd = 2 * Real.exp (-ℓ))
    (hgap : ℓ + Real.log 2 < CKM * ℓ ^ 12) (hd : 2 ≤ d) :
    Real.exp (-(CKM * ℓ ^ 12)) < (1 - 1 / d) * γd := by
  have hγpos : 0 < γd := by rw [hγ]; positivity
  have h1d : (1 : ℝ) / 2 ≤ 1 - 1 / d := by
    have h : (1 : ℝ) / d ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hd
    linarith
  have hrow : Real.exp (-ℓ) ≤ (1 - 1 / d) * γd := by
    have h := mul_le_mul_of_nonneg_right h1d hγpos.le
    rw [hγ] at h ⊢
    linarith [h, Real.exp_pos (-ℓ)]
  have hexp1 : Real.exp (-(CKM * ℓ ^ 12)) < Real.exp (-ℓ) / 2 := by
    have hlt : Real.exp (-(CKM * ℓ ^ 12)) < Real.exp (-(ℓ + Real.log 2)) :=
      Real.exp_lt_exp.mpr (by linarith [hgap])
    have heq : Real.exp (-(ℓ + Real.log 2)) = Real.exp (-ℓ) / 2 := by
      have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      rw [show -(ℓ + Real.log 2) = -ℓ + (-Real.log 2) by ring, Real.exp_add, h2]
      ring
    rw [heq] at hlt
    exact hlt
  linarith [hexp1, hrow, Real.exp_pos (-ℓ)]

/-- The gap hypothesis is eventually true at any fixed `CKM > 0`:
`∃ L0, ∀ ℓ ≥ L0, ℓ + log 2 < CKM·ℓ¹²`. -/
theorem exists_large_gap476 {CKM : ℝ} (hC : 0 < CKM) :
    ∃ L0 : ℝ, ∀ ℓ : ℝ, L0 ≤ ℓ → ℓ + Real.log 2 < CKM * ℓ ^ 12 := by
  refine ⟨max 2 ((Real.log 2 + 3) / CKM), fun ℓ hℓ => ?_⟩
  have hℓ2 : (2 : ℝ) ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓge : (Real.log 2 + 3) / CKM ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hCKMℓ : Real.log 2 + 3 ≤ CKM * ℓ := by
    have h := (div_le_iff₀ hC).mp hℓge
    linarith [h]
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2 ≤ ℓ := by
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hpow : ℓ ^ 2 ≤ ℓ ^ 12 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have h1 : CKM * ℓ ^ 2 ≤ CKM * ℓ ^ 12 :=
    mul_le_mul_of_nonneg_left hpow hC.le
  have h2 : CKM * ℓ ^ 2 = ℓ * (CKM * ℓ) := by ring
  have h3 : ℓ * 3 ≤ ℓ * (CKM * ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith [hCKMℓ, hlog2nn]) (by linarith)
  linarith [h1, h2, h3, hlog2le]

/-- Density at `ℓ = log(2N/|S|)`: `|S|/N = 2·exp(-ℓ)` (for
`0 < |S|`, `0 < N`), connecting `km_factor_insufficient476` to
`km_pairSet476`. -/
theorem gammaDens_eq476 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) :
    (S.card : ℝ) / (N : ℝ)
      = 2 * Real.exp (-(Real.log (2 * (N : ℝ) / (S.card : ℝ)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hpos : (0 : ℝ) < 2 * (N : ℝ) / (S.card : ℝ) :=
    div_pos (mul_pos (by norm_num) hNpos) hSpos
  rw [Real.exp_neg, Real.exp_log hpos]
  field_simp

/-! ## §5. Equivalence mapping: KM + FibreLoss ⇒ FibreUniform ⇒ WeightedAt -/

/-- **The uniform fibre-loss bound (named missing input).**
For `E = S` and for every good fibre `E_y = extSet38 S r y`
(`y ∈ goodPrefixes S (tau44 τ₁ K) r`, `K = 8exp(363kf)`), the KM
loss `exp(CKM·ℓ_E¹²)` is at most the uniform `K`.  At `E = S` this
is the eventual Sub230 budget; at fibres it is exactly what KM
does not give (§4, md). -/
def FibreLoss476 (CKM : ℝ) (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {S E : Finset (ZMod N)}, E ⊆ S → E.Nonempty →
    (E = S ∨ ∃ r y, y ∈ goodPrefixes S
        (tau44 (Sub57FinalAssembly.tau1Canon S) (8 * Real.exp (363 * (kf : ℝ)))) r
        ∧ E = extSet38 S r y) →
    Real.exp (CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12)
      ≤ 8 * Real.exp (363 * (kf : ℝ))

/-- Modular fibre bound ⇒ integer `FibreUniformInt255` (Sub252
bridge `pairSet_eq_intPairCount_preimage252`, both directions as
in Sub255; only `V = S` and `V = E_y` are needed). -/
theorem fibreUniformInt_of_modularFibres476 {N : ℕ} [NeZero N]
    {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {K : ℝ}
    (hmod : ∀ V ⊆ X''.image f,
      (V = X''.image f ∨ ∃ r y, y ∈ goodPrefixes (X''.image f)
          (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f)) K) r
          ∧ V = extSet38 (X''.image f) r y) →
      (V.card : ℝ) ^ 2 ≤ K * pairSet241c (X''.image f) V) :
    FibreUniformInt255 X'' f K := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hpair, hcard⟩ :=
      Sub252MainTerm.pairSet_eq_intPairCount_preimage252 hf (Finset.Subset.refl _)
    have hfilter : X''.filter (fun a => f a ∈ X''.image f) = X'' := by
      apply Finset.filter_true_of_mem
      intro a ha
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rw [hfilter] at hpair hcard
    have h := hmod _ (Finset.Subset.refl _) (Or.inl rfl)
    rw [hpair, hcard] at h
    exact h
  · intro r y hy
    obtain ⟨hpair, hcard⟩ :=
      Sub252MainTerm.pairSet_eq_intPairCount_preimage252 hf
        (extSet38_subset _ _ _)
    have h := hmod _ (extSet38_subset _ _ _)
      (Or.inr ⟨r, y, hy, rfl⟩)
    rw [hpair, hcard] at h
    exact h

/-- **KM + `FibreLoss476` at a produced tuple ⇒
`FibreUniformInt255`** at the uniform loss `K = 8exp(363kf)`.
KM is used through `km_fibre_loss476`; the only extra input is
`FibreLoss476`. -/
theorem fibreUniformInt_of_km_fibreLoss476 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {kf : ℕ} (hLoss : FibreLoss476 CKM kf)
    {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    FibreUniformInt255 X'' f (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  -- `S = X''.image f` is nonempty (halving + `Xp` nonempty).
  have hX''pos : 0 < X''.card := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSne : (X''.image f).Nonempty :=
    Finset.Nonempty.image (Finset.card_pos.mp hX''pos) f
  have hSpos : 0 < (X''.image f).card := Finset.card_pos.mpr hSne
  set K : ℝ := 8 * Real.exp (363 * (kf : ℝ)) with hKdef
  have hKpos : 0 < K := by rw [hKdef]; positivity
  refine fibreUniformInt_of_modularFibres476 hf (K := K) ?_
  intro V hVsub hVcase
  have hVne : V.Nonempty := by
    rcases hVcase with rfl | ⟨r, y, hy, rfl⟩
    · exact hSne
    · cases r with
      | zero =>
          rw [extSet38_zero]
          exact hSne
      | succ s =>
          have ht := Sub44Propagation.tau44_succ_le_card_extSet38_of_mem_goodPrefixes hy
          have hτpos : (0 : ℝ) < tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f)) K (s + 1) :=
            Sub44Propagation.tau44_pos
              (Sub57FinalAssembly.tau1Canon_pos hSpos) hKpos _
          have hcardpos : (0 : ℝ) <
              ((extSet38 (X''.image f) (s + 1) y).card : ℝ) :=
            lt_of_lt_of_le hτpos ht
          exact Finset.card_pos.mp (by exact_mod_cast hcardpos)
  have hloss : Real.exp (CKM * (Real.log (2 * (N : ℝ) / (V.card : ℝ))) ^ 12)
      ≤ K :=
    hLoss hVsub hVne hVcase
  have hkm := km_fibre_loss476 hKM hNodd hVsub (Finset.card_pos.mpr hVne)
  exact le_trans hkm
    (mul_le_mul_of_nonneg_right hloss (pairSet241c_nonneg476 _ _))

/-- **KM + `FibreLoss476` ⇒ `WeightedAt`** (Sub255
`countingInput_of_produced_fibreUniform` + Sub402
`weightedAt287_of_counting287`).  This is the honest skeleton:
the KM-direct route to the endpoint collapses to proving
`FibreLoss476`, i.e. FibreUniform-strength input again. -/
theorem weightedAt_of_km_fibreLoss476 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {kf : ℕ} (hLoss : FibreLoss476 CKM kf) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf :=
  Erdos787Analytic.Sub402WeightedAt.weightedAt287_of_counting287
    (Sub255FibreUniform.countingInput_of_produced_fibreUniform kf
      (fun hprod => fibreUniformInt_of_km_fibreLoss476 hKM hLoss hprod))

end Erdos787Analytic.Sub479KM

#print axioms Erdos787Analytic.Sub479KM.kmInput230le265_spec476
#print axioms Erdos787Analytic.Sub479KM.terminal460_spec476
#print axioms Erdos787Analytic.Sub479KM.exists_KM476
#print axioms Erdos787Analytic.Sub479KM.km_midRep476
#print axioms Erdos787Analytic.Sub479KM.km_pairSet476
#print axioms Erdos787Analytic.Sub479KM.km_pairSet_subset476
#print axioms Erdos787Analytic.Sub479KM.km_fibre_loss476
#print axioms Erdos787Analytic.Sub479KM.km_level0_produced476
#print axioms Erdos787Analytic.Sub479KM.gammaConstDens_floor476
#print axioms Erdos787Analytic.Sub479KM.z_const_of_tests476
#print axioms Erdos787Analytic.Sub479KM.terminal460_of_constTests476
#print axioms Erdos787Analytic.Sub479KM.trim_const476
#print axioms Erdos787Analytic.Sub479KM.km_factor_insufficient476
#print axioms Erdos787Analytic.Sub479KM.exists_large_gap476
#print axioms Erdos787Analytic.Sub479KM.gammaDens_eq476
#print axioms Erdos787Analytic.Sub479KM.fibreUniformInt_of_modularFibres476
#print axioms Erdos787Analytic.Sub479KM.fibreUniformInt_of_km_fibreLoss476
#print axioms Erdos787Analytic.Sub479KM.weightedAt_of_km_fibreLoss476
