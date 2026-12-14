import Erdos787Analytic.Sub407WeightedSub
import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub227ProducedScale

/-!
# Sub413 (scratch): is `hsmall` true at AP test tuples?

Scratch only: `C:\Temp\opencode\sub413_hsmalltest.lean`.  No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`.  Verify with
`lake env lean C:\Temp\opencode\sub413_hsmalltest.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict

For the interval `S = {0, …, m-1} ⊆ ZMod N` with `8m < N` (so in
particular `2m < N` and no wrap-around in sums of two elements), at
level `r = 1`:

* `E_{(t)} = {u < m : u ≡ t [mod 2]}` cast into `ZMod N`, exactly
  (`extSet_AP413_eq`).  Hence `|E_{(t)}| ≥ m/2` in natural division
  (`card_ext_AP413_ge`), in particular `≥ m/4` over `ℝ` for `m ≥ 2`
  (`card_ext_AP413_ge_real`).  This is for **every** `t < m`, hence
  every `y ∈ G₁`.
* `e_y = |E_y|²` exactly (`pairEnergy_AP413_eq`): if `a = u`, `b = v`
  both have the parity of `t`, their integer midpoint `(u+v)/2 < m`
  lies in `S`.  Python brute force agrees (e.g. `N=101, m=9`:
  `|E| ∈ {4,5}`, `e = |E|²`).
* Consequently, when `(m:ℝ) > 8·exp(363·kf) + 2` (i.e. `F + 2 < m`,
  `F = 8·exp(363·kf)`), **every** fibre over `G₁` has
  `|E_y| > F/2`: the small-fibre filter is empty, its mass is `0`,
  and the `hsmall` inequality of `Sub407WeightedSub.weightedAt407_uncond`
  (verbatim at `r = 1` for `S = SAP413 m`) is **false**
  (`hsmall_false_AP413`, via `smallMass_AP413_zero`).
  Parameters with `8m < N`, `N` prime, `m ≥ exp(kf^13/2048)` (the
  Sub227 produced scale: `log_card_ge_produced227` gives
  `log|S| ≥ kf^13/2048`, i.e. `exp(kf^13/2048) ≤ |S|`, at produced
  tuples) and `m > F + 2` exist for every `kf`
  (`exists_AP413_params`).

Scope caveat (important): the AP theorem is stated for the abstract
interval `SAP413 m ⊆ ZMod N`, **not** with a `ProducedTuple209`
hypothesis realising this interval as some `X''.image f`.  What it
rules out is deriving `hsmall` from scale/cardinality/`2m < N`
information alone: on this whole class of sets (which satisfies the
Sub227 `exp(kf^13/2048) ≤ |S|` scale and `8m < N`) all fibres are
large.  Any successful proof of `hsmall` at genuinely produced
tuples would have to use produced structure excluding intervals;
the diagonal/small-fibre subfamily route of Sub407 is therefore
dead as a scale-only argument.  At the AP parameters themselves
`WeightedAt` at `r = 1` is nevertheless true, via `e_y = |E_y|²`
(`weighted_bound_AP413_one`).

## The replacement reduction (midpoint density)

`weighted_bound413_of_density` (and its `WeightedAt` form
`weightedAt413_of_midpointDensity`): if
`e_y ≥ |E_y|²/F` for **every** `y ∈ G` (no subfamily, no factor `2`),
then the `WeightedAt` bound at that level follows, since
`e_y/|E_y| ≥ |E_y|/F ≥ τ(r)/F` on `G`.  This is exactly the `H = G`
case of Sub407's core estimate at half the pointwise strength,
with total mass `Σ|E_y| ≥ τ(r)|G|` instead of a half-mass
subfamily.  The dichotomy companion
`weighted_bound413_of_tau_or_density` records the other regime:
if `τ(r) ≤ F` (and `τ(r) > 0`) the diagonal `e_y ≥ |E_y|` already
gives `e_y/|E_y| ≥ 1 ≥ τ(r)/F`.  So the clean remaining target is:

  `τ(r) ≤ F`  **or**  midpoint-density `e_y ≥ |E_y|²/F` on `G`
  (failure of the latter = `E_y × E_y` midpoint-avoiding into `S`
  at density `< 1/F`, a very weak density to violate).

At AP level 1 the density holds with room to spare:
`e_y = |E_y|² ≥ |E_y|²/F` since `F ≥ 1`.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub413HsmallTest

set_option maxRecDepth 8192

/-! ## §0. The cast interval and cast injectivity below `N` -/

/-- The interval `S = {0, …, m-1}` cast into `ZMod N`. -/
def SAP413 {N : ℕ} (m : ℕ) : Finset (ZMod N) :=
  (Finset.range m).image (fun u : ℕ => (u : ZMod N))

theorem mem_SAP413 {N : ℕ} {m : ℕ} {a : ZMod N} :
    a ∈ SAP413 (N := N) m ↔ ∃ u < m, (u : ZMod N) = a := by
  simp only [SAP413, Finset.mem_image, Finset.mem_range]

/-- Casts of naturals `< N` that agree in `ZMod N` are equal in `ℕ`. -/
theorem nat_eq_of_cast_eq_of_lt413 {N a b : ℕ} [NeZero N]
    (ha : a < N) (hb : b < N) (h : (a : ZMod N) = (b : ZMod N)) : a = b :=
  ((ZMod.natCast_eq_natCast_iff a b N).mp h).eq_of_lt_of_lt ha hb

/-- `|SAP413 m| = m` when `m ≤ N` (cast injective on `range m`). -/
theorem card_SAP413 {N m : ℕ} [NeZero N] (hmN : m ≤ N) :
    (SAP413 (N := N) m).card = m := by
  classical
  unfold SAP413
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  have haN : a < N := lt_of_lt_of_le (Finset.mem_range.mp ha) hmN
  have hbN : b < N := lt_of_lt_of_le (Finset.mem_range.mp hb) hmN
  exact nat_eq_of_cast_eq_of_lt413 haN hbN h

/-! ## §1. Level-1 fibres of the interval: exact parity description -/

/-- Forward parity: if `cast u ∈ E_{(cast t)}` for the interval
(`8m < N`), then `u ≡ t [mod 2]`.  The midpoint witness gives
`t + u = w + w` in `ℕ` (both sides `< 2m < N`, so no wrap). -/
theorem parity_of_mem_ext_AP413 {N m t u : ℕ} [NeZero N]
    (h8 : 8 * m < N) (ht : t < m) (hu : u < m)
    (h : ((u : ZMod N)) ∈ Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
      (fun _ => ((t : ZMod N)))) :
    u % 2 = t % 2 := by
  classical
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at h
  obtain ⟨-, hall⟩ := h
  have hmem := hall 0
  -- `cast t + cast u ∈ twoS38 SAP`, i.e. image of `z ↦ z + z`.
  obtain ⟨z, hzS, hz⟩ := Finset.mem_image.mp hmem
  obtain ⟨w, hw, hwz⟩ := mem_SAP413.mp hzS
  subst hwz
  -- `hz : cast w + cast w = cast t + cast u`
  have hcast : (((w + w : ℕ)) : ZMod N) = (((t + u : ℕ)) : ZMod N) := by
    push_cast
    exact hz
  have heq : w + w = t + u :=
    nat_eq_of_cast_eq_of_lt413 (by omega) (by omega) hcast
  omega

/-- Reverse parity: if `u < m` and `u ≡ t [mod 2]`, then
`cast u ∈ E_{(cast t)}`: the midpoint `(t+u)/2 < m` is in `S` and
doubles to `t + u` in `ℕ`, hence in `ZMod N`. -/
theorem mem_ext_AP413_of_parity {N m t u : ℕ} [NeZero N]
    (ht : t < m) (hu : u < m) (hpar : u % 2 = t % 2) :
    ((u : ZMod N)) ∈ Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
      (fun _ => ((t : ZMod N))) := by
  classical
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  refine ⟨mem_SAP413.mpr ⟨u, hu, rfl⟩, fun j => ?_⟩
  have hmidlt : (t + u) / 2 < m := by omega
  have hmid2 : (t + u) / 2 + (t + u) / 2 = t + u := by omega
  refine Finset.mem_image.mpr
    ⟨(((t + u) / 2 : ℕ) : ZMod N), mem_SAP413.mpr ⟨(t + u) / 2, hmidlt, rfl⟩, ?_⟩
  -- goal: cast ((t+u)/2) + cast ((t+u)/2) = cast t + cast u
  have hcast : ((((t + u) / 2 + (t + u) / 2 : ℕ)) : ZMod N)
      = (((t + u : ℕ)) : ZMod N) := by rw [hmid2]
  push_cast at hcast
  exact hcast

/-- **Exact level-1 fibre of the interval**:
`E_{(cast t)} = {cast u : u < m, u ≡ t [mod 2]}`. -/
theorem extSet_AP413_eq {N m t : ℕ} [NeZero N]
    (h8 : 8 * m < N) (ht : t < m) :
    Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 (fun _ => ((t : ZMod N)))
      = ((Finset.range m).filter (fun u => u % 2 = t % 2)).image
          (fun u : ℕ => (u : ZMod N)) := by
  classical
  ext a
  constructor
  · intro ha
    have haS : a ∈ SAP413 (N := N) m :=
      Sub38ExtensionEnergy.extSet38_subset _ _ _ ha
    obtain ⟨u, hu, rfl⟩ := mem_SAP413.mp haS
    have hpar : u % 2 = t % 2 := parity_of_mem_ext_AP413 h8 ht hu ha
    exact Finset.mem_image.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hpar⟩, rfl⟩
  · intro ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hur, hpar⟩ := Finset.mem_filter.mp hu
    exact mem_ext_AP413_of_parity ht (Finset.mem_range.mp hur) hpar

/-- Lower bound `|E_{(cast t)}| ≥ m/2` (natural division), via the
subset `{cast (2j + t%2) : j < m/2} ⊆ E_{(cast t)}`. -/
theorem card_ext_AP413_ge {N m t : ℕ} [NeZero N]
    (h8 : 8 * m < N) (ht : t < m) :
    m / 2 ≤ (Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
      (fun _ => ((t : ZMod N)))).card := by
  classical
  set p : ℕ := t % 2 with hpdef
  have hp2 : p < 2 := Nat.mod_lt _ (by norm_num)
  have hmN : m ≤ N := by omega
  set P : Finset (ZMod N) :=
    (Finset.range (m / 2)).image (fun j : ℕ => (((2 * j + p : ℕ)) : ZMod N)) with hPdef
  have hPsub : P ⊆ Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
      (fun _ => ((t : ZMod N))) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hjlt : j < m / 2 := Finset.mem_range.mp hj
    have hult : 2 * j + p < m := by omega
    have hpar : (2 * j + p) % 2 = t % 2 := by omega
    exact mem_ext_AP413_of_parity ht hult hpar
  have hPcard : P.card = m / 2 := by
    rw [hPdef, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    have hilt : 2 * i + p < m := by
      have : i < m / 2 := Finset.mem_range.mp hi
      omega
    have hjlt : 2 * j + p < m := by
      have : j < m / 2 := Finset.mem_range.mp hj
      omega
    have heq : 2 * i + p = 2 * j + p :=
      nat_eq_of_cast_eq_of_lt413 (lt_of_lt_of_le hilt hmN)
        (lt_of_lt_of_le hjlt hmN) h
    omega
  rw [← hPcard]
  exact Finset.card_le_card hPsub

/-- Real corollary of the `m/2` bound: `(m:ℝ)/4 ≤ |E_{(cast t)}|`
for `2 ≤ m` (the prompt's `m/4`-form, here stronger). -/
theorem card_ext_AP413_ge_real {N m t : ℕ} [NeZero N]
    (h8 : 8 * m < N) (ht : t < m) (hm2 : 2 ≤ m) :
    (m : ℝ) / 4 ≤ ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
      (fun _ => ((t : ZMod N)))).card : ℝ) := by
  have hnat := card_ext_AP413_ge h8 ht
  have hnat2 : m ≤ 2 * (Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
      (fun _ => ((t : ZMod N)))).card + 1 := by omega
  have hR : (m : ℝ) ≤ 2 * (((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
      (fun _ => ((t : ZMod N)))).card : ℝ)) + 1 := by exact_mod_cast hnat2
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  linarith

/-- **Exact pair energy at the interval, level 1**: `e_y = |E_y|²`.
Every pair `a = cast u`, `b = cast v ∈ E_{(cast t)}` has
`u ≡ v ≡ t [mod 2]`, so `(u+v)/2 < m` is a midpoint witness in `S`. -/
theorem pairEnergy_AP413_eq {N m t : ℕ} [NeZero N]
    (h8 : 8 * m < N) (ht : t < m) :
    Sub38ExtensionEnergy.pairEnergy38 (SAP413 (N := N) m) 1 (fun _ => ((t : ZMod N)))
      = (Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1
          (fun _ => ((t : ZMod N)))).card ^ 2 := by
  classical
  unfold Sub38ExtensionEnergy.pairEnergy38
  rw [Finset.filter_true_of_mem, Finset.card_product, pow_two]
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_product] at hab
  obtain ⟨haE, hbE⟩ := hab
  have haS := Sub38ExtensionEnergy.extSet38_subset _ _ _ haE
  have hbS := Sub38ExtensionEnergy.extSet38_subset _ _ _ hbE
  obtain ⟨u, hu, rfl⟩ := mem_SAP413.mp haS
  obtain ⟨v, hv, rfl⟩ := mem_SAP413.mp hbS
  have hup : u % 2 = t % 2 := parity_of_mem_ext_AP413 h8 ht hu haE
  have hvp : v % 2 = t % 2 := parity_of_mem_ext_AP413 h8 ht hv hbE
  have hmidlt : (u + v) / 2 < m := by omega
  refine ⟨(((u + v) / 2 : ℕ) : ZMod N),
    mem_SAP413.mpr ⟨(u + v) / 2, hmidlt, rfl⟩, ?_⟩
  -- goal: cast u + cast v = cast ((u+v)/2) + cast ((u+v)/2)
  have h2 : (u + v) / 2 + (u + v) / 2 = u + v := by omega
  have hcast : ((((u + v) / 2 + (u + v) / 2 : ℕ)) : ZMod N)
      = (((u + v : ℕ)) : ZMod N) := by rw [h2]
  push_cast at hcast
  exact hcast.symm

/-! ## §2. Fibres over `G₁` for a general `Fin 1` prefix -/

/-- For `y ∈ goodPrefixes S τ 1`, the sole coordinate `y 0 ∈ S`. -/
theorem mem_zero_of_mem_goodPrefixes_one413 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ : ℕ → ℝ} {y : Fin 1 → ZMod N}
    (hy : y ∈ goodPrefixes S τ 1) : y 0 ∈ S := by
  have h := goodPrefixes_subset_goodTuples S τ 1 hy
  exact mem_goodTuples_one_iff.mp h

/-- `extSet38 S 1 y` depends only on `y 0` (every `Fin 1` tuple is
constant), and similarly for `pairEnergy38`. -/
theorem extSet_one_eq_const413 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (y : Fin 1 → ZMod N) :
    Sub38ExtensionEnergy.extSet38 S 1 y
      = Sub38ExtensionEnergy.extSet38 S 1 (fun _ => y 0) := by
  have h : y = (fun _ => y 0) := eq_const_of_fin1
  rw [h]

theorem pairEnergy_one_eq_const413 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (y : Fin 1 → ZMod N) :
    Sub38ExtensionEnergy.pairEnergy38 S 1 y
      = Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => y 0) := by
  have h : y = (fun _ => y 0) := eq_const_of_fin1
  rw [h]

/-- Every good level-1 fibre of the interval has `> F/2` elements
when `F + 2 < m` (real): `(m:ℝ) ≤ 2|E_y| + 1`. -/
theorem gt_ext_AP413_of_mem_good_one {N m kf : ℕ} [NeZero N]
    (h8 : 8 * m < N)
    {y : Fin 1 → ZMod N}
    (hy : y ∈ goodPrefixes (SAP413 (N := N) m)
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
        (8 * Real.exp (363 * (kf : ℝ)))) 1)
    (hmF : 8 * Real.exp (363 * (kf : ℝ)) + 2 < (m : ℝ)) :
    (8 * Real.exp (363 * (kf : ℝ))) / 2
      < ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ) := by
  classical
  have hy0 : y 0 ∈ SAP413 (N := N) m := mem_zero_of_mem_goodPrefixes_one413 hy
  obtain ⟨t, ht, ht_eq⟩ := mem_SAP413.mp hy0
  have hconst : (fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => ((t : ZMod N))) := by
    rw [← ht_eq]
  have hcardge : m / 2 ≤ (Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card := by
    rw [extSet_one_eq_const413, hconst]
    exact card_ext_AP413_ge h8 ht
  have hnat2 : m ≤ 2 * (Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card + 1 := by
    omega
  have hR : (m : ℝ) ≤ 2 * (((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ)) + 1 := by
    exact_mod_cast hnat2
  linarith

/-- **Small-fibre mass at the interval is `0`**: the filter of
`G₁ = goodPrefixes (SAP413 m) (tau44 τ₁ F) 1` of fibres with
`|E_y| ≤ F/2` (`F = 8·exp(363·kf)`) is empty when `F + 2 < m` and
`8m < N`, so its `Σ|E_y|` mass is `0`. -/
theorem smallMass_AP413_zero {N m kf : ℕ} [NeZero N]
    (h8 : 8 * m < N)
    (hmF : 8 * Real.exp (363 * (kf : ℝ)) + 2 < (m : ℝ)) :
    (∑ y ∈ (goodPrefixes (SAP413 (N := N) m)
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
          (8 * Real.exp (363 * (kf : ℝ)))) 1).filter
        (fun y => ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ)
          ≤ (8 * Real.exp (363 * (kf : ℝ))) / 2),
      ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ)) = 0 := by
  classical
  have hempty : (goodPrefixes (SAP413 (N := N) m)
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
          (8 * Real.exp (363 * (kf : ℝ)))) 1).filter
        (fun y => ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ)
          ≤ (8 * Real.exp (363 * (kf : ℝ))) / 2) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyG, hle⟩ := Finset.mem_filter.mp hy
    have hgt := gt_ext_AP413_of_mem_good_one h8 hyG hmF
    linarith
  rw [hempty, Finset.sum_empty]

/-- **`hsmall` is FALSE at AP parameters** (the `r = 1` instance of
the `hsmall` statement of `Sub407WeightedSub.weightedAt407_uncond`,
with `S = SAP413 m`): for `N` prime, `8m < N`, `0 < m`, and
`8·exp(363·kf) + 2 < (m:ℝ)`, the small fibres carry mass `0`, which
is `< τ₁|G₁|/2` since `τ₁ = tau1Canon S > 0` and `G₁` is nonempty
(`Sub227ProducedScale.goodPrefixes_card_pos227`).  See the scope
caveat in the file header: this is the abstract interval, at the
Sub227 scale `exp(kf^13/2048) ≤ m` (see `exists_AP413_params`),
not a `ProducedTuple209` realisation. -/
theorem hsmall_false_AP413 {N m kf : ℕ} [NeZero N]
    (hprime : Nat.Prime N) (h8 : 8 * m < N) (hm : 0 < m)
    (hmF : 8 * Real.exp (363 * (kf : ℝ)) + 2 < (m : ℝ)) :
    ¬ (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
          (8 * Real.exp (363 * (kf : ℝ))) 1
        * ((goodPrefixes (SAP413 (N := N) m)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
              (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ) / 2
      ≤ ∑ y ∈ (goodPrefixes (SAP413 (N := N) m)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
              (8 * Real.exp (363 * (kf : ℝ)))) 1).filter
          (fun y => ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ)
            ≤ (8 * Real.exp (363 * (kf : ℝ))) / 2),
        ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ)) := by
  classical
  intro hsmall
  rw [smallMass_AP413_zero h8 hmF] at hsmall
  -- `G₁` nonempty (Sub227 argmax lemma) and `τ(1) = τ₁ > 0`.
  have hNodd : Odd N := by
    have hN2 : N ≠ 2 := by omega
    exact hprime.odd_of_ne_two hN2
  have hmN : m ≤ N := by omega
  have hSpos : 0 < (SAP413 (N := N) m).card := by
    rw [card_SAP413 hmN]
    exact hm
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have h2K : (1 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    linarith [Real.exp_pos (363 * (kf : ℝ))]
  have hGpos : 0 < (goodPrefixes (SAP413 (N := N) m)
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
        (8 * Real.exp (363 * (kf : ℝ)))) 1).card :=
    Erdos787Analytic.Sub227ProducedScale.goodPrefixes_card_pos227 hNodd hSpos
      hKpos h2K 1 le_rfl
  have hGposR : (0 : ℝ) < ((goodPrefixes (SAP413 (N := N) m)
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
        (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ) := by exact_mod_cast hGpos
  have hτ1eq : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
        (8 * Real.exp (363 * (kf : ℝ))) 1
      = Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m) :=
    Sub44Propagation.tau44_one _ _
  rw [hτ1eq] at hsmall
  have hpos2 : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m)
      * ((goodPrefixes (SAP413 (N := N) m)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
            (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ) / 2 :=
    by positivity
  linarith

/-- AP parameters at the Sub227 scale exist for every `kf`:
some `m` with `exp(kf^13/2048) ≤ m` and `8·exp(363·kf) + 2 < m`,
and a prime `N > 8m`. -/
theorem exists_AP413_params (kf : ℕ) :
    ∃ m N : ℕ, Nat.Prime N ∧ 8 * m < N ∧ 0 < m
      ∧ 8 * Real.exp (363 * (kf : ℝ)) + 2 < (m : ℝ)
      ∧ Real.exp ((kf : ℝ) ^ 13 / 2048) ≤ (m : ℝ) := by
  classical
  set B : ℝ := max (Real.exp ((kf : ℝ) ^ 13 / 2048))
    (8 * Real.exp (363 * (kf : ℝ)) + 3) with hBdef
  set m : ℕ := ⌈B⌉₊ with hmdef
  have hmB : B ≤ (m : ℝ) := Nat.le_ceil B
  obtain ⟨N, hNge, hNprime⟩ := Nat.exists_infinite_primes (8 * m + 1)
  refine ⟨m, N, hNprime, by omega, ?_, ?_, ?_⟩
  · -- `0 < m` since `(m:ℝ) ≥ B ≥ 8·exp(…) + 3 > 0`
    have hB2 : 8 * Real.exp (363 * (kf : ℝ)) + 3 ≤ B := le_max_right _ _
    have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
    have hmposR : (0 : ℝ) < (m : ℝ) := by linarith [hmB, hB2, hKpos]
    exact_mod_cast hmposR
  · have hB2 : 8 * Real.exp (363 * (kf : ℝ)) + 3 ≤ B := le_max_right _ _
    linarith [hmB, hB2]
  · have hB1 : Real.exp ((kf : ℝ) ^ 13 / 2048) ≤ B := le_max_left _ _
    linarith [hmB, hB1]

/-! ## §3. Midpoint-density reduction (general `S`, general `r`) -/

/-- **Midpoint-density reduction, level form**: if
`e_y ≥ |E_y|²/K` for **every** `y ∈ G = goodPrefixes S (tau44 τ₁ K) r`
(no subfamily needed), then the `WeightedAt` level bound holds:
`(2·τ(r+1))|G| ≤ Σ_{y∈G} e_y/|E_y|`.  Per term:
`τ(r)/K ≤ |E_y|/K ≤ e_y/|E_y|`, using `τ(r) ≤ |E_y|` on `G` and
`|E_y|/K = (|E_y|²/K)/|E_y|`.  Compare Sub407 §1: factor `1`
instead of `2`, and `H = G` with total mass `Σ|E_y| ≥ τ(r)|G|`. -/
theorem weighted_bound413_of_density {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {tau1 K : ℝ} (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (hdens : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K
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
    Erdos787Analytic.Sub407WeightedSub.two_mul_tau44_succ407 hK.ne' hr
  have htarget : (2 * Sub44Propagation.tau44 tau1 K (r + 1)) * (G.card : ℝ)
      = Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / K := by
    rw [hid]
    ring
  rw [htarget]
  have hterm : ∀ y ∈ G,
      Sub44Propagation.tau44 tau1 K r / K
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτle : Sub44Propagation.tau44 tau1 K r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have hcardK : Sub44Propagation.tau44 tau1 K r / K
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / K :=
      (div_le_div_iff_of_pos_right hK).mpr hτle
    refine le_trans hcardK ?_
    by_cases hc : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) = 0
    · rw [hc]
      simp
    · have hcpos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc)
      have heq : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / K
          = (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
        field_simp [hc]
      rw [heq]
      exact (div_le_div_iff_of_pos_right hcpos).mpr (hdens y hy)
  calc Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / K
      = ∑ _y ∈ G, Sub44Propagation.tau44 tau1 K r / K := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ y ∈ G, ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum hterm

/-- Diagonal branch: if `0 < τ(r) ≤ K`, the diagonal bound
`e_y ≥ |E_y|` alone gives `e_y/|E_y| ≥ 1 ≥ τ(r)/K` on `G`
(`|E_y| ≥ τ(r) > 0` there), hence the level bound. -/
theorem weighted_bound413_of_tau_le {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {tau1 K : ℝ} (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (hτpos : 0 < Sub44Propagation.tau44 tau1 K r)
    (hτK : Sub44Propagation.tau44 tau1 K r ≤ K) :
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
    Erdos787Analytic.Sub407WeightedSub.two_mul_tau44_succ407 hK.ne' hr
  have htarget : (2 * Sub44Propagation.tau44 tau1 K (r + 1)) * (G.card : ℝ)
      = Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / K := by
    rw [hid]
    ring
  rw [htarget]
  have hτK1 : Sub44Propagation.tau44 tau1 K r / K ≤ 1 := by
    rw [div_le_one hK]
    exact hτK
  have hterm : ∀ y ∈ G,
      Sub44Propagation.tau44 tau1 K r / K
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτle : Sub44Propagation.tau44 tau1 K r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have hcpos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτpos hτle
    have hdiag : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
      Erdos787Analytic.Sub407WeightedSub.card_le_pairEnergy407 S r y
    have h1le : (1 : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      rw [le_div_iff₀ hcpos]
      simpa using hdiag
    exact le_trans hτK1 h1le
  calc Sub44Propagation.tau44 tau1 K r * (G.card : ℝ) / K
      = ∑ _y ∈ G, Sub44Propagation.tau44 tau1 K r / K := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ y ∈ G, ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum hterm

/-- **Dichotomy form**: the level bound follows from
`τ(r) ≤ K` (diagonal branch, needs `τ(r) > 0`) **or** the
midpoint-density condition `e_y ≥ |E_y|²/K` for all `y ∈ G`. -/
theorem weighted_bound413_of_tau_or_density {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {tau1 K : ℝ} (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (hτpos : 0 < Sub44Propagation.tau44 tau1 K r)
    (h : Sub44Propagation.tau44 tau1 K r ≤ K
      ∨ ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / K
            ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)) :
    (2 * Sub44Propagation.tau44 tau1 K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 tau1 K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 tau1 K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  rcases h with hτK | hdens
  · exact weighted_bound413_of_tau_le hK hr hτpos hτK
  · exact weighted_bound413_of_density hK hr hdens

/-- **`WeightedAt` from midpoint density at every produced tuple**:
if at every produced tuple and `1 ≤ r < kf`,
`e_y ≥ |E_y|²/F` (`F = 8·exp(363·kf)`) for every
`y ∈ goodPrefixes (X''.image f) (tau44 τ₁ F) r`, then
`WeightedAt kf`.  Antecedents verbatim from
`Sub366Bridge.WeightedAt`, packaged as in Sub407 §1. -/
theorem weightedAt413_of_midpointDensity {kf : ℕ}
    (hdens : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        ∀ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r,
          ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) ^ 2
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
  exact weighted_bound413_of_density (by positivity) hr1
    (hdens hprod r hr1 hrkf)

/-! ## §4. AP level-1 WeightedAt bound via `e_y = |E_y|²` -/

/-- **AP `WeightedAt` bound at `r = 1`**: for the interval
`SAP413 m` with `8m < N`, the level-1 `WeightedAt` inequality
holds.  Proof: on `G₁`, `e_y = |E_y|²` (`pairEnergy_AP413_eq`,
via `y 0 = cast t`), so the midpoint-density condition
`|E_y|²/F ≤ e_y` holds since `F ≥ 1`; then
`weighted_bound413_of_density` applies. -/
theorem weighted_bound_AP413_one {N m kf : ℕ} [NeZero N]
    (h8 : 8 * m < N) :
    (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
          (8 * Real.exp (363 * (kf : ℝ))) (1 + 1))
        * ((goodPrefixes (SAP413 (N := N) m)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
              (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (SAP413 (N := N) m)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (SAP413 (N := N) m))
            (8 * Real.exp (363 * (kf : ℝ)))) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 (SAP413 (N := N) m) 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ) := by
  classical
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hK1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    linarith
  refine weighted_bound413_of_density hKpos le_rfl (fun y hy => ?_)
  have hy0 : y 0 ∈ SAP413 (N := N) m := mem_zero_of_mem_goodPrefixes_one413 hy
  obtain ⟨t, ht, ht_eq⟩ := mem_SAP413.mp hy0
  have hconst : (fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => ((t : ZMod N))) := by
    rw [← ht_eq]
  have heq_nat : Sub38ExtensionEnergy.pairEnergy38 (SAP413 (N := N) m) 1 y
      = (Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card ^ 2 := by
    rw [pairEnergy_one_eq_const413, extSet_one_eq_const413, hconst]
    exact pairEnergy_AP413_eq h8 ht
  have heqR : ((Sub38ExtensionEnergy.pairEnergy38 (SAP413 (N := N) m) 1 y : ℕ) : ℝ)
      = ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ) ^ 2 := by
    rw [heq_nat]
    push_cast
    ring
  rw [heqR]
  rw [div_le_iff₀ hKpos]
  have hmul := mul_le_mul_of_nonneg_left hK1
    (show (0 : ℝ) ≤ ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ) ^ 2
      by positivity)
  -- `hmul : 1 * c² ≤ K * c²`; goal `c² ≤ c² * K`
  have : ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ) ^ 2 ≤
      ((Sub38ExtensionEnergy.extSet38 (SAP413 (N := N) m) 1 y).card : ℝ) ^ 2
        * (8 * Real.exp (363 * (kf : ℝ))) := by
    simpa using hmul
  exact this

end Erdos787Analytic.Sub413HsmallTest

#print axioms Erdos787Analytic.Sub413HsmallTest.mem_SAP413
#print axioms Erdos787Analytic.Sub413HsmallTest.card_SAP413
#print axioms Erdos787Analytic.Sub413HsmallTest.parity_of_mem_ext_AP413
#print axioms Erdos787Analytic.Sub413HsmallTest.mem_ext_AP413_of_parity
#print axioms Erdos787Analytic.Sub413HsmallTest.extSet_AP413_eq
#print axioms Erdos787Analytic.Sub413HsmallTest.card_ext_AP413_ge
#print axioms Erdos787Analytic.Sub413HsmallTest.card_ext_AP413_ge_real
#print axioms Erdos787Analytic.Sub413HsmallTest.pairEnergy_AP413_eq
#print axioms Erdos787Analytic.Sub413HsmallTest.gt_ext_AP413_of_mem_good_one
#print axioms Erdos787Analytic.Sub413HsmallTest.smallMass_AP413_zero
#print axioms Erdos787Analytic.Sub413HsmallTest.hsmall_false_AP413
#print axioms Erdos787Analytic.Sub413HsmallTest.exists_AP413_params
#print axioms Erdos787Analytic.Sub413HsmallTest.weighted_bound413_of_density
#print axioms Erdos787Analytic.Sub413HsmallTest.weighted_bound413_of_tau_le
#print axioms Erdos787Analytic.Sub413HsmallTest.weighted_bound413_of_tau_or_density
#print axioms Erdos787Analytic.Sub413HsmallTest.weightedAt413_of_midpointDensity
#print axioms Erdos787Analytic.Sub413HsmallTest.weighted_bound_AP413_one

