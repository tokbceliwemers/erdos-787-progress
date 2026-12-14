import Erdos787Analytic.Sub545Dom
import Erdos787Analytic.Sub518Evens

/-!
# Sub495 — verdict on RowKept494: TRUE modulo the diagonal θ-interface,
via the `k-1`-step nested chain (not stabilisation, not cross-variance)

Scratch only: `C:\Temp\opencode\sub495_rowkept.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub547Rowkept`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub495_rowkept.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Exact forms read in tree

* `Sub545Dom.RowKept494` (Sub545Dom:152-159): `∃ X' : Fin k → Finset (ZMod N)`,
  `X' i ⊆ X0`, `(1-eta494 k)|X0| ≤ |X' i|`, and for `i < j` only,
  `rowMean438 (kernel455 (const X0) (const W0) (const γ0)) (Xp494 X') i j x`
  good for `x ∈ X' i`.  `eta494 k = 1/(10000·9216k²)`.
* `Sub441GraphInd.two_sided438` (:865-873): types are the trimmed parts
  `X i`, Row is `∀ i j, i < j → ∀ x : X i, weightedExpect (Fij i j x)` over
  the trimmed target `X j`.  So RowKept494's form is exactly the consumed
  form: later trimmed targets only, no `i ≤ j`, no untrimmed source.
* `Sub438Trim.trim438`/`kept438`: frozen targets `Xp`, kept rows against
  every later frozen target.  RowKept494 is the self-referential case
  `Xp j = X' j`; the chain below resolves it.
* `Sub537Km492.bad_card_le_of_variance492` (:725): Chebyshev,
  bad `≤ dR²·V·|s|` from `Σ(r-1)² ≤ V|s|`, `dR = 9216k²`.
* `Sub518Evens.no_fullAP_produced489` (:356): no full AP of length
  `≥ 2kf-1` in `X''` at a produced tuple (AP branch of the interface dies).

## The construction (kills the off-by-one)

`S₀ = X0`, `S_{m+1} = keptStep S_m = {x ∈ S_m : R_{S_m}(x) ≥ 1-1/d}` where
`R_T` is the row mean over target `T` (`rowMeanOver495`).  Put

  `X' i = S_{k-1-i}`     (`X' (k-1) = X0`, `X' 0 = S_{k-1}`).

For `i < j`, with `b = k-1-j`: `X' i = S_{k-1-i} ⊆ S_{b+1}` by nesting, and
`S_{b+1}` is by definition the kept set over target `S_b = X' j`.  Hence
every `x ∈ X' i` is good over `X' j`.  Only the *consecutive* step is used;
no union bound over targets, no cross-variance `Var_{X0}(R_T)`, and no
stabilisation: exactly `k-1` steps.  Mass: step `m` loses
`≤ d²θ|S_m| ≤ d²θ|X0|` (Chebyshev + diagonal interface at `S_m`), so
`|S_m| ≥ (1 - m·d²θ)|X0|`; with `θ = theta495 k = 1/(10000·k·(9216k²)³)`
one has `k·d²θ = η`, giving `(1-η)|X0| ≤ |S_{k-1}| ≤ |X' i|`.

## Interface assumed (sibling `sub495_theta` extraction, stated here)

`ThetaInt495` (§5): for `T ⊆ X̃'' ⊆ [0,M]` with
`dens_T = |T|/(M+1) ≥ kf^{-31}/2`, either `Var_T(R_T) ≤ θ` or `X̃''`
contains a full AP (`HasAP495`).  At produced tuples the AP branch is
`False` (`no_hasAP495_of_produced495`, §5, from Sub518).  The bridge
`thetaInterface495_of_thetaInt495` (§5) transfers it to the ZMod diagonal
interface `ThetaInterface495` under the Freiman row-count transfer
(in-tree `Sub537Km492.rowCount_image_f492`) taken as named hypotheses
`hR`, plus `dens_{X̃''} ≥ kf^{-31}` so chain sets meet the threshold.

## Verdict

**(A) TRUE modulo `ThetaInt495` at `θ = theta495 k`** (explicitly
`θ = η/(k·d²) ≪ η/d²`; the extra `1/k` is the price of the `k-1` chain
steps and is essential — `θ ≪ η/d²` without `1/k` does not close the
mass budget).  Full-target variance alone (Sub537 kept mass) does **not**
give RowKept494: the cross term `η/γ0` is astronomically large at produced
scales (`.md`).  Stabilisation to a fixed point is also the wrong target:
the chain need only run `k-1` steps, and in abstract shift kernels the
fixed point is empty while the `k-1`-step chain still loses only
`k·γ_ℤ ≪ η` (`.md`).  No countermodel exists under the stated interface:
`rowKept494_of_thetaInt495` (§5) is a proof, so (B) is impossible there.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub537Km492
open Erdos787Analytic.Sub545Dom

namespace Erdos787Analytic.Sub547Rowkept

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Row mean over a target finset, kept step, chain -/

/-- Row mean of the same-centre kernel over target `T` at `x`:
`(1/|T|) Σ_{y∈T} 1_{W0}(x+y)/γ0`.  For `T = X0` this is
`rowMeanZ491 X0 W0 γ0 x` (Sub529; count form). -/
noncomputable def rowMeanOver495 {N : ℕ} (W0 : Finset (ZMod N)) (γ0 : ℝ)
    (T : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  (∑ y ∈ T, if x + y ∈ W0 then γ0⁻¹ else 0) / ((T.card : ℝ))

/-- One kept step: rows of `T` good against target `T` itself. -/
noncomputable def keptStep495 {k N : ℕ} (W0 : Finset (ZMod N)) (γ0 : ℝ)
    (T : Finset (ZMod N)) : Finset (ZMod N) :=
  T.filter (fun x => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMeanOver495 W0 γ0 T x)

/-- The decreasing chain `S₀ = X0`, `S_{m+1} = keptStep S_m`. -/
noncomputable def chain495 {k N : ℕ} (W0 : Finset (ZMod N)) (γ0 : ℝ)
    (X0 : Finset (ZMod N)) : ℕ → Finset (ZMod N)
  | 0 => X0
  | m + 1 => keptStep495 (k := k) W0 γ0 (chain495 (k := k) W0 γ0 X0 m)

theorem chain495_zero {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    {X0 : Finset (ZMod N)} :
    chain495 (k := k) W0 γ0 X0 0 = X0 := rfl

theorem chain495_succ {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    {X0 : Finset (ZMod N)} (m : ℕ) :
    chain495 (k := k) W0 γ0 X0 (m + 1) =
      keptStep495 (k := k) W0 γ0 (chain495 (k := k) W0 γ0 X0 m) := rfl

theorem keptStep495_subset {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    (T : Finset (ZMod N)) :
    keptStep495 (k := k) W0 γ0 T ⊆ T :=
  Finset.filter_subset _ _

theorem chain495_succ_subset {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    {X0 : Finset (ZMod N)} (m : ℕ) :
    chain495 (k := k) W0 γ0 X0 (m + 1) ⊆ chain495 (k := k) W0 γ0 X0 m := by
  rw [chain495_succ]
  exact keptStep495_subset _

/-- Nesting by an additive offset: `S_{m+t} ⊆ S_m`. -/
theorem chain495_add_subset {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    {X0 : Finset (ZMod N)} : ∀ (t m : ℕ),
    chain495 (k := k) W0 γ0 X0 (m + t) ⊆ chain495 (k := k) W0 γ0 X0 m
  | 0, _m => Finset.Subset.refl _
  | t + 1, m => by
      have h1 : chain495 (k := k) W0 γ0 X0 (m + (t + 1)) =
          chain495 (k := k) W0 γ0 X0 ((m + t) + 1) := rfl
      rw [h1]
      exact Finset.Subset.trans (chain495_succ_subset (m + t))
        (chain495_add_subset t m)

theorem chain495_subset {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    {X0 : Finset (ZMod N)} (m : ℕ) :
    chain495 (k := k) W0 γ0 X0 m ⊆ X0 := by
  have h := chain495_add_subset (k := k) (W0 := W0) (γ0 := γ0) (X0 := X0) m 0
  simpa [chain495_zero] using h

theorem mem_keptStep495 {k N : ℕ} {W0 : Finset (ZMod N)} {γ0 : ℝ}
    {T : Finset (ZMod N)} {x : ZMod N} :
    x ∈ keptStep495 (k := k) W0 γ0 T ↔
      x ∈ T ∧ 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMeanOver495 W0 γ0 T x := by
  simp [keptStep495]

/-! ## §1. The diagonal θ-interface (ZMod form) and the explicit θ -/

/-- **Diagonal θ-interface** (ZMod form): every `S ⊆ X0` of mass
`≥ (1-η)|X0|` has `Σ_{x∈S} (R_S(x)-1)² ≤ θ|S|`, where `R_S` is
`rowMeanOver495` over target `S` and source `S`.  This is the form the
chain consumes (applied only at the chain sets `S_m`); §5 transfers the
ℤ form `ThetaInt495` to it. -/
def ThetaInterface495 {k N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 θ : ℝ) : Prop :=
  ∀ S : Finset (ZMod N), S ⊆ X0 →
    (1 - eta494 k) * ((X0.card : ℝ)) ≤ ((S.card : ℝ)) →
    (∑ x ∈ S, (rowMeanOver495 W0 γ0 S x - 1) ^ 2) ≤ θ * ((S.card : ℝ))

/-- Explicit θ: `θ₀ = η/(k·d²) = 1/(10000·k·(9216k²)³)`, `d = 9216k²`. -/
noncomputable def theta495 (k : ℕ) : ℝ :=
  1 / (10000 * (k : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 3)

theorem theta495_pos {k : ℕ} (hk : 0 < k) : 0 < theta495 k := by
  unfold theta495
  positivity

theorem theta495_spec {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * theta495 k = eta494 k := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd : (9216 * (k : ℝ) ^ 2) ≠ 0 := by positivity
  unfold theta495 eta494
  field_simp

/-- `theta495 k` is at most the Sub537 budget `1/(20000·d³)` when `k ≥ 2`
(ratio `2/k`: `1/(10000kd³)` vs `1/(20000d³)`). -/
theorem theta495_le_sub537 {k : ℕ} (hk : 2 ≤ k) :
    theta495 k ≤ 1 / (20000 * (9216 * (k : ℝ) ^ 2) ^ 3) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd3 : (0 : ℝ) < (9216 * (k : ℝ) ^ 2) ^ 3 := by positivity
  unfold theta495
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [mul_nonneg hkR.le hd3.le]

/-! ## §2. Chain mass: one Chebyshev loss `d²θ|X0|` per step, `k-1` steps -/

/-- **Chain mass**: `|S_m| ≥ (1 - m·d²θ)|X0|` for `m ≤ k`, under the
diagonal θ-interface and `k·d²θ ≤ η`.  Proof: induction; at step `m`
the interface applies since `|S_m| ≥ (1-η)|X0|` by IH, Chebyshev
(Sub537 `bad_card_le_of_variance492`) bounds the loss by `d²θ|S_m|`. -/
theorem chain495_mass {k N : ℕ} (hk : 0 < k)
    {X0 W0 : Finset (ZMod N)} {γ0 θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : (k : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ ≤ eta494 k)
    (hΘ : ThetaInterface495 (k := k) X0 W0 γ0 θ) :
    ∀ m : ℕ, m ≤ k →
      (1 - (m : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ) * ((X0.card : ℝ)) ≤
        ((chain495 (k := k) W0 γ0 X0 m).card : ℝ) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp [chain495_zero]
  | succ m ih =>
      intro hm1
      have hm : m ≤ k := by omega
      have ih' := ih hm
      have hdR : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
      have hθnn : (0 : ℝ) ≤ (9216 * (k : ℝ) ^ 2) ^ 2 * θ :=
        mul_nonneg (by positivity) hθ0
      -- `|S_m| ≥ (1-η)|X0|`: from IH and `m·d²θ ≤ k·d²θ ≤ η`.
      have hmθ : (m : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ ≤ eta494 k := by
        have hmR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
        have h2 : (m : ℝ) * ((9216 * (k : ℝ) ^ 2) ^ 2 * θ) ≤
            (k : ℝ) * ((9216 * (k : ℝ) ^ 2) ^ 2 * θ) :=
          mul_le_mul_of_nonneg_right hmR hθnn
        linarith [h2, hθ]
      have hSmass : (1 - eta494 k) * ((X0.card : ℝ)) ≤
          ((chain495 (k := k) W0 γ0 X0 m).card : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((X0.card : ℝ)) := Nat.cast_nonneg _
        have hcoef : (1 - eta494 k) ≤
            1 - (m : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ := by linarith [hmθ]
        exact le_trans (mul_le_mul_of_nonneg_right hcoef hnn) ih'
      -- Variance at `S_m` (diagonal interface) + Chebyshev loss bound.
      have hvar := hΘ (chain495 (k := k) W0 γ0 X0 m)
        (chain495_subset m) hSmass
      have hbad := bad_card_le_of_variance492 (chain495 (k := k) W0 γ0 X0 m)
        (rowMeanOver495 W0 γ0 (chain495 (k := k) W0 γ0 X0 m)) hdR hvar
      -- Bad set = `S_m \ S_{m+1}` (filter of the negation).
      have hpart : ((keptStep495 (k := k) W0 γ0
            (chain495 (k := k) W0 γ0 X0 m)).card : ℝ) +
          (((chain495 (k := k) W0 γ0 X0 m).filter
            (fun x => ¬(1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMeanOver495 W0 γ0
              (chain495 (k := k) W0 γ0 X0 m) x))).card : ℝ) =
          ((chain495 (k := k) W0 γ0 X0 m).card : ℝ) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := chain495 (k := k) W0 γ0 X0 m)
          (p := fun x => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMeanOver495 W0 γ0
            (chain495 (k := k) W0 γ0 X0 m) x)
        have hkept : keptStep495 (k := k) W0 γ0
            (chain495 (k := k) W0 γ0 X0 m) =
            (chain495 (k := k) W0 γ0 X0 m).filter
              (fun x => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMeanOver495 W0 γ0
                (chain495 (k := k) W0 γ0 X0 m) x) := rfl
        rw [hkept]
        exact_mod_cast h
      have hSm_le : ((chain495 (k := k) W0 γ0 X0 m).card : ℝ) ≤
          ((X0.card : ℝ)) := by
        exact_mod_cast Finset.card_le_card (chain495_subset m)
      have hloss : (((chain495 (k := k) W0 γ0 X0 m).filter
            (fun x => ¬(1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMeanOver495 W0 γ0
              (chain495 (k := k) W0 γ0 X0 m) x))).card : ℝ) ≤
          (9216 * (k : ℝ) ^ 2) ^ 2 * θ * ((X0.card : ℝ)) :=
        le_trans hbad (mul_le_mul_of_nonneg_left hSm_le hθnn)
      -- Assemble: `|S_{m+1}| = |S_m| - bad ≥ …`.
      have hsucc_card : ((chain495 (k := k) W0 γ0 X0 (m + 1)).card : ℝ) =
          ((keptStep495 (k := k) W0 γ0
            (chain495 (k := k) W0 γ0 X0 m)).card : ℝ) := by
        rw [chain495_succ]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hsucc_card]
      have hgoal_eq : (1 - ((m + 1 : ℕ) : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ) *
            ((X0.card : ℝ)) =
          (1 - (m : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ) * ((X0.card : ℝ)) -
            (9216 * (k : ℝ) ^ 2) ^ 2 * θ * ((X0.card : ℝ)) := by
        rw [hcast]; ring
      rw [hgoal_eq]
      linarith [ih', hpart, hloss]

/-! ## §3. Conversion: `rowMeanOver495` = Sub438 `rowMean438` over `Xp494` -/

/-- The Sub438 row mean over the frozen trimmed target `Xp494 X' j` is
`rowMeanOver495` over `X' j` (sameCentre consumption form). -/
theorem rowMeanOver495_eq_rowMean438 {k N : ℕ}
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    {X' : Fin k → Finset (ZMod N)} (hX'sub : ∀ i, X' i ⊆ X0)
    {i j : Fin k} (x : ↥X0) :
    rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
        (fun _ : Fin k => γ0)) (Xp494 X') i j x =
      rowMeanOver495 W0 γ0 (X' j) (x : ZMod N) := by
  classical
  have hcard : (Xp494 (X0 := X0) X' j).card = (X' j).card := by
    refine Finset.card_bij (fun y _ => (y : ZMod N)) ?_ ?_ ?_
    · intro y hy
      simp only [Xp494, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      refine ⟨⟨y, hX'sub j hy⟩, ?_, rfl⟩
      simp only [Xp494, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy
  have hsum : (∑ y ∈ Xp494 (X0 := X0) X' j,
        kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j x y) =
      ∑ y ∈ X' j, (if (x : ZMod N) + y ∈ W0 then γ0⁻¹ else 0) := by
    refine Finset.sum_bij (fun y _ => (y : ZMod N)) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Xp494, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      refine ⟨⟨y, hX'sub j hy⟩, ?_, rfl⟩
      simp only [Xp494, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy
    · intro y _
      rfl
  unfold rowMean438 rowMeanOver495
  rw [hsum, hcard]

/-! ## §4. Main theorem: RowKept494 from the diagonal θ-interface -/

/-- **RowKept494 modulo `ThetaInterface495`** (the `(A)` verdict, ZMod
form): if `0 ≤ θ`, `k·d²θ ≤ η` (`d = 9216k²`, `η = eta494 k`) and the
diagonal interface holds at every `S ⊆ X0` of mass `≥ (1-η)|X0|`, then
`RowKept494 k X0 W0 γ0`, with the explicit nested family
`X' i = S_{k-1-i}` (`S` = `chain495`).  Note: no hypothesis on `γ0`
beyond the interface itself (the interface is vacuous/false at bad
`γ0`); no nonemptiness of `X0` needed. -/
theorem rowKept494_of_theta495 {k N : ℕ} (hk : 0 < k)
    {X0 W0 : Finset (ZMod N)} {γ0 θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : (k : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ ≤ eta494 k)
    (hΘ : ThetaInterface495 (k := k) X0 W0 γ0 θ) :
    RowKept494 k X0 W0 γ0 := by
  classical
  set S : ℕ → Finset (ZMod N) := chain495 (k := k) W0 γ0 X0 with hSdef
  have hmassS : ∀ m : ℕ, m ≤ k →
      (1 - (m : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ) * ((X0.card : ℝ)) ≤
        ((S m).card : ℝ) :=
    chain495_mass hk hθ0 hθ hΘ
  refine ⟨fun i => S (k - 1 - i.val), ?_, ?_, ?_⟩
  · intro i
    exact chain495_subset _
  · intro i
    have hi : i.val < k := i.isLt
    have hm : k - 1 - i.val ≤ k := by omega
    have h1 := hmassS (k - 1 - i.val) hm
    have hθnn : (0 : ℝ) ≤ (9216 * (k : ℝ) ^ 2) ^ 2 * θ :=
      mul_nonneg (by positivity) hθ0
    have hmθ : ((k - 1 - i.val : ℕ) : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ ≤
        eta494 k := by
      have hle : ((k - 1 - i.val : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hm
      have h2 : ((k - 1 - i.val : ℕ) : ℝ) *
            ((9216 * (k : ℝ) ^ 2) ^ 2 * θ) ≤
          (k : ℝ) * ((9216 * (k : ℝ) ^ 2) ^ 2 * θ) :=
        mul_le_mul_of_nonneg_right hle hθnn
      linarith [h2, hθ]
    have hnn : (0 : ℝ) ≤ ((X0.card : ℝ)) := Nat.cast_nonneg _
    have hcoef : (1 - eta494 k) ≤
        1 - ((k - 1 - i.val : ℕ) : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 2 * θ := by
      linarith [hmθ]
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hnn) h1
  · intro i j hij x hx
    have hi : i.val < k := i.isLt
    have hj : j.val < k := j.isLt
    have hijv : i.val < j.val := hij
    -- `x ∈ S_{k-1-i} ⊆ S_{b+1}` where `b = k-1-j`, by nesting.
    set b : ℕ := k - 1 - j.val with hbdef
    have hdecomp : k - 1 - i.val = (b + 1) + (j.val - i.val - 1) := by
      rw [hbdef]; omega
    have hxS : (x : ZMod N) ∈ S (b + 1) := by
      have hsub : S (k - 1 - i.val) ⊆ S (b + 1) := by
        rw [hdecomp]
        exact chain495_add_subset _ _
      exact hsub hx
    -- `S_{b+1} = keptStep S_b`, so the row over `S_b = X' j` is good.
    have hxgood : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        rowMeanOver495 W0 γ0 (S b) (x : ZMod N) := by
      have hmem : (x : ZMod N) ∈ keptStep495 (k := k) W0 γ0 (S b) := by
        have e : S (b + 1) = keptStep495 (k := k) W0 γ0 (S b) :=
          chain495_succ b
        rwa [e] at hxS
      exact (mem_keptStep495.mp hmem).2
    rw [rowMeanOver495_eq_rowMean438 (fun i' => chain495_subset _)]
    exact hxgood

/-- **RowKept494 at the explicit `θ = theta495 k`** from
`ThetaInterface495` at that θ. -/
theorem rowKept494_of_theta495_explicit {k N : ℕ} (hk : 0 < k)
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hΘ : ThetaInterface495 (k := k) X0 W0 γ0 (theta495 k)) :
    RowKept494 k X0 W0 γ0 :=
  rowKept494_of_theta495 hk (theta495_pos hk).le
    (theta495_spec hk).le hΘ

/-! ## §5. The ℤ θ-interface (`ThetaInt495`), AP branch, and the bridge -/

/-- Integer doubles `W = A + A` (image under `z ↦ z+z`), ℤ analogue of
`W0of`. -/
noncomputable def Wint495 (A : Finset ℤ) : Finset ℤ :=
  A.image (fun z => z + z)

/-- ℤ row mean over target `T` at `x`, normalised by `γz`. -/
noncomputable def rowMeanInt495 (A : Finset ℤ) (γz : ℝ) (T : Finset ℤ)
    (x : ℤ) : ℝ :=
  (∑ y ∈ T, if x + y ∈ Wint495 A then γz⁻¹ else 0) / ((T.card : ℝ))

/-- A full AP of length `2kf` in `X̃''` (the KM dichotomy's dense branch,
in the form consumed by Sub518). -/
def HasAP495 {kf : ℕ} (Xtil : Finset ℤ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ ∀ j : ℕ, j < 2 * kf → a + (j : ℤ) * d ∈ Xtil

/-- **ℤ θ-equidistribution interface** (sibling extraction, assumed):
every `T ⊆ X̃''` with interval density `|T|/(M+1) ≥ kf^{-31}/2` has
`Var_T(R_T) ≤ θ`, or `X̃''` contains a full AP.  Terminal form of the
Sub541/Sub543 KM dichotomy: the many-triples branch alone is
insufficient (Sub537 §5, coefficient `≤ 1/2` below threshold); this
interface is exactly the extra equidistribution content. -/
def ThetaInt495 {kf : ℕ} (Xtil : Finset ℤ) (M : ℕ) (γz θ : ℝ) : Prop :=
  ∀ T : Finset ℤ, T ⊆ Xtil →
    (1 / (kf : ℝ) ^ 31) / 2 ≤ ((T.card : ℝ)) / (((M : ℝ)) + 1) →
    ((∑ x ∈ T, (rowMeanInt495 Xtil γz T x - 1) ^ 2) ≤
      θ * ((T.card : ℝ))) ∨ HasAP495 (kf := kf) Xtil

/-- At a produced tuple the AP branch is impossible: a length-`2kf` full
AP in `X''` contradicts Sub518 `no_fullAP_produced489`. -/
theorem no_hasAP495_of_produced495 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f) :
    ¬ HasAP495 (kf := kf) X'' := by
  rintro ⟨a, d, hd, hfull⟩
  have hkf : 1 ≤ kf := (Sub518Evens.produced_chain489 hprod).2.2.2.2
  exact Sub518Evens.no_fullAP_produced489 (N := 2 * kf - 1) hprod hd (by omega)
    (fun j hj => hfull j (by omega))

/-- **Bridge**: the ℤ interface `ThetaInt495` (+ AP-free) implies the
ZMod diagonal interface `ThetaInterface495`, under the named transfer
data: `X0 = f '' X̃''`, `f` injective on `X̃''`, the row-mean transfer
`hR` (in-tree at produced tuples by `Sub537Km492.rowCount_image_f492`
+ `Sub503Transfer.midpoint_iff486`, for `W0 = W0of X0`, `γ0 = γz`
normalisations matched), and `dens_{X̃''} ≥ kf^{-31}` so that chain sets
`T` with `|T| ≥ (1-η)|X̃''|` meet the `kf^{-31}/2` threshold
(`η ≤ 1/2`). -/
theorem thetaInterface495_of_thetaInt495 {k kf N : ℕ} (hk : 0 < k)
    {Xtil : Finset ℤ} {M : ℕ} {f : ℤ → ZMod N}
    {X0 W0 : Finset (ZMod N)} {γ0 γz θ : ℝ}
    (hX0eq : X0 = Xtil.image f)
    (hinj : Set.InjOn f ↑Xtil)
    (hdensXtil : 1 / (kf : ℝ) ^ 31 ≤ ((Xtil.card : ℝ)) / (((M : ℝ)) + 1))
    (hnoAP : ¬ HasAP495 (kf := kf) Xtil)
    (hR : ∀ T : Finset ℤ, T ⊆ Xtil → ∀ x ∈ T,
      rowMeanOver495 W0 γ0 (T.image f) (f x) = rowMeanInt495 Xtil γz T x)
    (hΘint : ThetaInt495 (kf := kf) Xtil M γz θ) :
    ThetaInterface495 (k := k) X0 W0 γ0 θ := by
  classical
  intro S hSsub hSmass
  set T : Finset ℤ := Xtil.filter (fun x => f x ∈ S) with hTdef
  have hTsub : T ⊆ Xtil := Finset.filter_subset _ _
  have hinjT : ∀ a ∈ T, ∀ b ∈ T, f a = f b → a = b :=
    fun a ha b hb hab =>
      hinj (Finset.mem_coe.mpr (hTsub ha)) (Finset.mem_coe.mpr (hTsub hb)) hab
  have hTimg : T.image f = S := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy
      rw [hTdef, Finset.mem_filter] at hxT
      exact hxT.2
    · intro y hy
      have hyX0 : y ∈ X0 := hSsub hy
      rw [hX0eq] at hyX0
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyX0
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      rw [hTdef, Finset.mem_filter]
      exact ⟨hxX, hy⟩
  have hcardT : T.card = S.card := by
    rw [← hTimg]
    exact (Finset.card_image_of_injOn hinjT).symm
  have hcardX0 : X0.card = Xtil.card := by
    rw [hX0eq]
    exact Finset.card_image_of_injOn
      (fun a ha b hb hab =>
        hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)
  -- Density of `T`: `|T|/(M+1) ≥ (1-η)·dens_{X̃''} ≥ kf^{-31}/2`.
  have hM1 : (0 : ℝ) < ((M : ℝ)) + 1 := by positivity
  have hkf31nn : (0 : ℝ) ≤ 1 / (kf : ℝ) ^ 31 := by positivity
  have hηhalf : eta494 k ≤ 1 / 2 := eta494_le_half hk
  have hdensnn : (0 : ℝ) ≤ ((Xtil.card : ℝ)) / (((M : ℝ)) + 1) := by
    positivity
  have hdensT : (1 / (kf : ℝ) ^ 31) / 2 ≤ ((T.card : ℝ)) / (((M : ℝ)) + 1) := by
    have hcardX0R : ((X0.card : ℝ)) = ((Xtil.card : ℝ)) := by
      exact_mod_cast hcardX0
    have hnum : (1 - eta494 k) * ((Xtil.card : ℝ)) ≤ ((S.card : ℝ)) := by
      rw [← hcardX0R]
      exact hSmass
    have hstep1 : ((1 - eta494 k) * ((Xtil.card : ℝ))) / (((M : ℝ)) + 1) ≤
        ((S.card : ℝ)) / (((M : ℝ)) + 1) := by
      rw [div_le_iff₀ hM1]
      have e : (((S.card : ℝ)) / (((M : ℝ)) + 1)) * (((M : ℝ)) + 1) =
          ((S.card : ℝ)) := by field_simp
      rw [e]
      exact hnum
    have hlow : (1 / (kf : ℝ) ^ 31) / 2 ≤
        ((1 - eta494 k) * ((Xtil.card : ℝ))) / (((M : ℝ)) + 1) := by
      have h5 : (1 : ℝ) / 2 ≤ 1 - eta494 k := by linarith [hηhalf]
      have hmul : (1 / (kf : ℝ) ^ 31) * (1 / 2) ≤
          (((Xtil.card : ℝ)) / (((M : ℝ)) + 1)) * (1 - eta494 k) :=
        mul_le_mul hdensXtil h5 (by norm_num) hdensnn
      have e1 : (1 / (kf : ℝ) ^ 31) / 2 = (1 / (kf : ℝ) ^ 31) * (1 / 2) := by
        ring
      have e2 : ((1 - eta494 k) * ((Xtil.card : ℝ))) / (((M : ℝ)) + 1) =
          (1 - eta494 k) * (((Xtil.card : ℝ)) / (((M : ℝ)) + 1)) := by
        rw [mul_div_assoc]
      rw [e1, e2, mul_comm (1 - eta494 k)]
      exact hmul
    have hcardTR : ((T.card : ℝ)) = ((S.card : ℝ)) := by
      exact_mod_cast hcardT
    rw [hcardTR]
    exact le_trans hlow hstep1
  rcases hΘint T hTsub hdensT with hvarT | hAP
  · -- Convert the ℤ variance sum to the ZMod sum over `S = f '' T`.
    have hsum_eq : (∑ z ∈ S, (rowMeanOver495 W0 γ0 S z - 1) ^ 2) =
        ∑ x ∈ T, (rowMeanInt495 Xtil γz T x - 1) ^ 2 := by
      rw [← hTimg]
      rw [Finset.sum_image hinjT]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hR T hTsub x hx]
    rw [hsum_eq]
    have hcardTR : ((T.card : ℝ)) = ((S.card : ℝ)) := by
      exact_mod_cast hcardT
    rw [hcardTR] at hvarT
    exact hvarT
  · exact absurd hAP hnoAP

/-- **RowKept494 modulo `ThetaInt495`** (the `(A)` verdict, assembled):
ℤ θ-interface at `θ = theta495 k` + AP-free + Freiman transfer +
`dens_{X̃''} ≥ kf^{-31}` ⇒ `RowKept494 k X0 W0 γ0`.  At produced tuples
take `k = kf`, `X0 = f '' X̃''` (the piece), `W0 = W0of X0`; the AP-free
hypothesis is `no_hasAP495_of_produced495`. -/
theorem rowKept494_of_thetaInt495 {k kf N : ℕ} (hk : 0 < k)
    {Xtil : Finset ℤ} {M : ℕ} {f : ℤ → ZMod N}
    {X0 W0 : Finset (ZMod N)} {γ0 γz : ℝ}
    (hX0eq : X0 = Xtil.image f)
    (hinj : Set.InjOn f ↑Xtil)
    (hdensXtil : 1 / (kf : ℝ) ^ 31 ≤ ((Xtil.card : ℝ)) / (((M : ℝ)) + 1))
    (hnoAP : ¬ HasAP495 (kf := kf) Xtil)
    (hR : ∀ T : Finset ℤ, T ⊆ Xtil → ∀ x ∈ T,
      rowMeanOver495 W0 γ0 (T.image f) (f x) = rowMeanInt495 Xtil γz T x)
    (hΘint : ThetaInt495 (kf := kf) Xtil M γz (theta495 k)) :
    RowKept494 k X0 W0 γ0 :=
  rowKept494_of_theta495_explicit hk
    (thetaInterface495_of_thetaInt495 hk hX0eq hinj hdensXtil hnoAP hR hΘint)

end

end Erdos787Analytic.Sub547Rowkept

#print axioms Erdos787Analytic.Sub547Rowkept.rowKept494_of_theta495
#print axioms Erdos787Analytic.Sub547Rowkept.rowKept494_of_theta495_explicit
#print axioms Erdos787Analytic.Sub547Rowkept.rowKept494_of_thetaInt495
#print axioms Erdos787Analytic.Sub547Rowkept.no_hasAP495_of_produced495
#print axioms Erdos787Analytic.Sub547Rowkept.chain495_mass
