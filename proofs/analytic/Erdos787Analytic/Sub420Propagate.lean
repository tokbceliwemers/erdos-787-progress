import Erdos787Analytic.Sub418TripleTau
import Erdos787Analytic.Sub402WeightedAt

/-!
# Sub419 (scratch): r=1 propagation for `AvgPairEighth220`, heredity audit,
and the exact loss factor

Scratch only: `C:\Temp\opencode\sub419_propagate.lean`. No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `lake build`.
Verify with `lake env lean C:\Temp\opencode\sub419_propagate.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verdict

* **Heredity audit (§1).** The *full* `MidAvg44 S τ₁ 1 Mdbl 2`
  (`Sub44Propagation.MidAvg44`, TuranConflict:14119) **does** imply the
  fibre bound `τ₁(E_y) ≥ |E_y|/(2·Mdbl²)` for *every* nonempty fibre
  `E_y = extSet38 S r y` (`tau1_fibre419_of_midAvg44`), by applying
  `MidAvg44` at a *large level* `ℓ = n+1` whose threshold
  `τ₁/(2·Mdbl²)^n` is `≤ |E_y|`; the conclusion of `MidAvg44` is
  level-independent. In-tree there is no lemma named for fibre
  heredity, but it is a 10-line consequence of the definition.
  The *restricted* in-tree package `MidAvgExtRep44`
  (`Sub59MidAvgExt`, TuranConflict:16685; the form assembled from the
  Roth interfaces at :25310) gives the same bound only for
  `Mdbl²`-scale good prefixes at successor levels
  (`tau1_fibre419_of_extRep`), **not** for the `F = 8·exp(363·kf)`-scale
  good prefixes of `AvgPairEighth220`: for `Mdbl² < F` and `r ≥ 2`,
  `tau44 τ₁ F r < tau44 τ₁ (Mdbl²) r` (`tau44_F_lt_tau44_Mdbl419`), so
  `F`-good ⊋ `Mdbl²`-good. The exact missing input, if only the
  restricted package is available at produced tuples, is therefore
  `FibreHeredity419` below (or full `MidAvg44`).

* **Propagation (§2–§3).** Assume the scale-only `r = 1` bound
  `H1_419` (the `AvgPairEighth220` form at `r = 1` for *every* set
  `T`, with `α(T) = |T|/N`, `τ₁(T) = tau1Canon T`) and heredity
  `τ₁(E_y) ≥ |E_y|/(2·Mdbl²)`. Then, with the counting bound improved
  over the sketch (each `pair_{E_y}(E'_z) ≤ pair_S(E_y)` pointwise, so
  `Σ_{z∈G₁(E_y)} pair_{E_y}(E'_z) ≤ |G₁(E_y)|·pair_S(E_y)`, no extra
  `|E_y|` factor and no `|G₁(E_y)| ≥ τ₁(E_y)` needed — only
  `|G₁(E_y)| ≥ 1`, from `goodPrefixes_card_pos227` at odd `N`):
  `pair(E_y) ≥ (|E_y|/N)·τ₁(E_y)²/8 ≥ |E_y|³/(32·N·Mdbl⁴)`, hence
  (`avgPair419_of_r1`, `α`-form)
  ```
  Σ_{y∈G_r} pair(E_y)/|E_y| ≥ τ(r)²·|G_r| / (32·N·Mdbl⁴),
  ```
  and in the `1/F` coefficient form (`weighted419_of_r1F`, from the
  `H1F_419` hypothesis `τ₁(T)·|G₁(T)|/F ≤ Σ`)
  ```
  Σ_{y∈G_r} pair(E_y)/|E_y| ≥ τ(r)·|G_r| / (4·Mdbl⁴·F),
  i.e. c419F := 1/(4·Mdbl⁴·F).
  ```
  The sketch's `Mdbl⁶`/`τ₁³` chain is improved to `Mdbl⁴`/`τ₁²`, but
  the loss is still fatal:

* **Loss (§4, proved).** `c419F·F = 1/(4·Mdbl⁴) < 1` for `Mdbl ≥ 1`
  (`c419F_mul_F_lt_one419`), i.e. `c419F < 1/F` (`c419F_lt_inv_F419`):
  the obtained `τ|G|/(4·Mdbl⁴·F)` is weaker than the `WeightedAt`
  target `τ|G|/F` by the factor `4·Mdbl⁴`, independently of how large
  `F` is. In-tree `Mdbl kf = 2·Dd kf` (`Sub69MdblBound.Mdbl`, not
  `(Dd kf)^4`), so at produced tuples (`kf ≥ 1`, `Dd ≥ 1`) the loss is
  `4·Mdbl⁴ ≥ 64`, i.e. `c419F·F ≤ 1/64` (`loss419_produced`), and this
  persists alongside `(Dd kf)^200 ≤ 8·exp(363·kf)`
  (`Sub402WeightedAt.Dd_pow200_le_K287`): `loss419_no_absorb419`.
  The `(Dd)^200 ≤ F` budget absorbs the loss only against a weaker
  target of the form `τ|G|/F²`; against the exact `τ|G|/F` target it
  does not. The `α`-form obtained bound is likewise strictly below
  the `AvgPairEighth220` target `(α/8)·τ(r)·|G_r|`
  (`obtained_lt_target419_alpha`, using `τ(r) ≤ |S|`): the ratio is
  `τ(r)/(4·Mdbl⁴·|S|) ≤ 1/(4·Mdbl⁴)`.

**Conclusion:** `r = 1`-per-fibre propagation (even with full
`MidAvg44` heredity and the improved counting) loses the factor
`4·Mdbl⁴` (at produced scale `≥ 64`, in `Dd`-terms `64·(Dd kf)^4`
against the `1/F` form). It cannot close `AvgPairEighth220` /
`WeightedAt`; a direct general-`r` Fourier/density argument (the
Sub413 midpoint-density target `pair(E_y) ≥ |E_y|²/F`, or Sub220's
`TripleTau218`) is still needed. No `sorry` is used.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub227ProducedScale
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub420Propagate

set_option maxRecDepth 8192

/-! ## §0. The two hypotheses of the propagation -/

/-- **Scale-only `r = 1` hypothesis `H1_419`** (the
`AvgPairEighth220` form at `r = 1`, for every set `T ⊆ ZMod N`):
`(1/8)·(|T|/N)·τ₁(T)·|G₁(T)| ≤ Σ_{z∈G₁(T)} pair_T(E'_z)/|E'_z|`, where
`τ₁(T) = tau1Canon T` and `G₁(T) = goodPrefixes T (tau44 τ₁(T) F) 1`
(the threshold at level `1` is `τ₁(T)` whatever `F` is). This is the
form a sibling `r = 1` proof (Sub419's `sub419_avgpair1`) would have
to supply for arbitrary sets `T`, in particular for the fibres
`T = E_y`, which are not produced tuples. -/
def H1_419 (F : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (T : Finset (ZMod N)), 0 < T.card →
    (1 / 8) * ((T.card : ℝ) / (N : ℝ)) * Sub57FinalAssembly.tau1Canon T
        * ((goodPrefixes T
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon T) F) 1).card : ℝ)
      ≤ ∑ z ∈ goodPrefixes T
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon T) F) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 T 1 z : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 T 1 z).card : ℝ)

/-- **`1/F`-coefficient `r = 1` hypothesis `H1F_419`** (the
`WeightedAt`-shape form at `r = 1`, for every set `T`):
`τ₁(T)·|G₁(T)|/F ≤ Σ_{z∈G₁(T)} pair_T(E'_z)/|E'_z|`. -/
def H1F_419 (F : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (T : Finset (ZMod N)), 0 < T.card →
    Sub57FinalAssembly.tau1Canon T
        * ((goodPrefixes T
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon T) F) 1).card : ℝ)
        / F
      ≤ ∑ z ∈ goodPrefixes T
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon T) F) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 T 1 z : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 T 1 z).card : ℝ)

/-- **Fibre heredity `FibreHeredity419`**: for every `F`-scale good
prefix `y`, `τ₁(E_y) ≥ |E_y|/(2·Mdbl²)`. This is the exact missing
input if only the restricted `MidAvgExtRep44` package is available
(see §1: full `MidAvg44` implies it for every `F`). -/
def FibreHeredity419 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ F Mdbl : ℝ) :
    Prop :=
  ∀ (r : ℕ) (y : Fin r → ZMod N),
    y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r →
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (2 * Mdbl ^ 2)
      ≤ Sub57FinalAssembly.tau1Canon (Sub38ExtensionEnergy.extSet38 S r y)

/-- The exact constant of the `1/F`-form propagation:
`Σ_{G_r} pair/|E| ≥ τ(r)·|G_r|·c419F`, `c419F = 1/(4·Mdbl⁴·F)`. -/
noncomputable def c419F (Mdbl F : ℝ) : ℝ := 1 / (4 * Mdbl ^ 4 * F)

/-! ## §1. Heredity audit -/

/-- **Level-1 bound ⇒ canonical `τ₁` bound** (the argument of
`Sub70FinalExt.tau1Canon_ge_card_div_of_level1`, TuranConflict:19466,
reproved here to avoid the copy-name): from
`|T|²/Mdbl² ≤ midRepSum44 T` conclude `|T|/(2·Mdbl²) ≤ tau1Canon T`. -/
theorem tau1_ge_of_midRep419 {N : ℕ} [NeZero N] {T : Finset (ZMod N)}
    {Mdbl : ℝ} (hT : 0 < T.card) (hM : 0 < Mdbl)
    (hLevel1 : ((T.card : ℝ) ^ 2 / Mdbl ^ 2)
      ≤ Sub44Propagation.midRepSum44 T) :
    (T.card : ℝ) / (2 * Mdbl ^ 2) ≤ Sub57FinalAssembly.tau1Canon T := by
  have hcardpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT
  have hM2pos : (0 : ℝ) < Mdbl ^ 2 := pow_pos hM 2
  have hAge : (T.card : ℝ) ^ 2
      ≤ Sub44Propagation.midRepSum44 T * Mdbl ^ 2 :=
    (div_le_iff₀ hM2pos).mp hLevel1
  show (T.card : ℝ) / (2 * Mdbl ^ 2)
    ≤ Sub44Propagation.midRepSum44 T / (2 * (T.card : ℝ))
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hM2pos)
    (mul_pos (by norm_num) hcardpos)]
  nlinarith [hAge]

/-- **Fibre heredity from full `MidAvg44`** (`tau1_fibre419`): if
`MidAvg44 S τ₁S 1 Mdbl 2` with `1 ≤ Mdbl` and `0 < τ₁S`, then for
*every* prefix `y` (any level, good or not) with `E_y` nonempty,
`τ₁(E_y) ≥ |E_y|/(2·Mdbl²)`. Proof: apply `MidAvg44` to `T = E_y` at
the large level `ℓ = n + 1` with `(2·Mdbl²)^n > τ₁S/|E_y|`
(`pow_unbounded_of_one_lt`); the `MidAvg44` threshold at level `ℓ`
is then `≤ |E_y|`, and its conclusion `|E_y|²/Mdbl² ≤ midRepSum44(E_y)`
is level-independent. No in-tree lemma states this fibre heredity;
it is extracted here directly from the definition. -/
theorem tau1_fibre419_of_midAvg44 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁S Mdbl : ℝ} (hMdbl1 : 1 ≤ Mdbl) (hτpos : 0 < τ₁S)
    (hMid : Sub44Propagation.MidAvg44 S τ₁S 1 Mdbl 2)
    {r : ℕ} {y : Fin r → ZMod N}
    (hEpos : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card) :
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (2 * Mdbl ^ 2)
      ≤ Sub57FinalAssembly.tau1Canon (Sub38ExtensionEnergy.extSet38 S r y) := by
  classical
  set E : Finset (ZMod N) := Sub38ExtensionEnergy.extSet38 S r y with hEdef
  have hMdblpos : (0 : ℝ) < Mdbl := lt_of_lt_of_le one_pos hMdbl1
  have heposR : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEpos
  have hMdbl2 : (1 : ℝ) ≤ Mdbl ^ 2 := one_le_pow₀ hMdbl1
  have hbase : (1 : ℝ) < 2 * (1 * Mdbl ^ 2) := by
    rw [one_mul]
    linarith [hMdbl2]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (τ₁S / (E.card : ℝ)) hbase
  have hτle : Sub44Propagation.tau44 τ₁S (1 * Mdbl ^ 2) (n + 1)
      ≤ (E.card : ℝ) := by
    have hpos : (0 : ℝ) < (2 * (1 * Mdbl ^ 2)) ^ n :=
      pow_pos (by rw [one_mul]; positivity) n
    have hgoal : τ₁S / (2 * (1 * Mdbl ^ 2)) ^ n ≤ (E.card : ℝ) := by
      rw [div_le_iff₀ hpos]
      have hn' := (div_lt_iff₀ heposR).mp hn
      rw [mul_comm]
      exact hn'.le
    have htau : Sub44Propagation.tau44 τ₁S (1 * Mdbl ^ 2) (n + 1)
        = τ₁S / (2 * (1 * Mdbl ^ 2)) ^ n := rfl
    rw [htau]
    exact hgoal
  have hmid := hMid E (Sub38ExtensionEnergy.extSet38_subset S r y) (n + 1) hτle
  rw [one_mul] at hmid
  exact tau1_ge_of_midRep419 hEpos hMdblpos hmid

/-- **Full `MidAvg44` ⇒ `FibreHeredity419` at every level `r` and
every scale `F`** (for `0 < F`): on good prefixes `E_y` is nonempty
(`τ_F(r) ≤ |E_y|`, `τ_F(r) > 0`; at `r = 0`, `E_y = S`). -/
theorem fibreHeredity419_of_midAvg44 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ F Mdbl : ℝ}
    (hSpos : 0 < S.card) (hτpos : 0 < τ₁) (hFpos : 0 < F) (hMdbl1 : 1 ≤ Mdbl)
    (hMid : Sub44Propagation.MidAvg44 S τ₁ 1 Mdbl 2) :
    FibreHeredity419 S τ₁ F Mdbl := by
  intro r y hy
  apply tau1_fibre419_of_midAvg44 hMdbl1 hτpos hMid
  cases r with
  | zero =>
      rw [Sub38ExtensionEnergy.extSet38_zero]
      exact hSpos
  | succ s =>
      have hτle : Sub44Propagation.tau44 τ₁ F (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) :=
        Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes
          (by norm_num) hy
      have heR : (0 : ℝ)
          < ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) :=
        lt_of_lt_of_le (Sub44Propagation.tau44_pos hτpos hFpos (s + 1)) hτle
      exact_mod_cast heR

/-- **Restricted-package heredity**: `MidAvgExtRep44 S τ₁S 1 Mdbl 2`
gives the fibre bound only at successor levels on
`Mdbl²`-scale good prefixes
(`y ∈ goodPrefixes S (tau44 τ₁S (1·Mdbl²)) (s+1)`), which is exactly
its defining quantification. -/
theorem tau1_fibre419_of_extRep {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁S Mdbl : ℝ} (hMdblpos : 0 < Mdbl)
    (hRep : Sub59MidAvgExt.MidAvgExtRep44 S τ₁S 1 Mdbl 2)
    {s : ℕ} {y : Fin (s + 1) → ZMod N}
    (hy : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁S (1 * Mdbl ^ 2)) (s + 1))
    (hEpos : 0 < (Sub38ExtensionEnergy.extSet38 S (s + 1) y).card) :
    ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) / (2 * Mdbl ^ 2)
      ≤ Sub57FinalAssembly.tau1Canon (Sub38ExtensionEnergy.extSet38 S (s + 1) y) := by
  have hmid := hRep s y hy
  rw [one_mul] at hmid
  exact tau1_ge_of_midRep419 hEpos hMdblpos hmid

/-- **Threshold-scale gap** (the obstruction for the restricted
package): for `Mdbl² < F` and `r ≥ 2`,
`tau44 τ₁ F r < tau44 τ₁ (Mdbl²) r`. Hence `F`-scale good prefixes
(the `AvgPairEighth220`/`WeightedAt` scale `F = 8·exp(363·kf)`) are a
strictly weaker condition than the `Mdbl²`-scale good prefixes at
which `MidAvgExtRep44` applies; `MidAvgExtRep44` alone does not
yield `FibreHeredity419`. -/
theorem tau44_F_lt_tau44_Mdbl419 {τ₁ Mdbl F : ℝ} (hτpos : 0 < τ₁)
    (hMdblpos : 0 < Mdbl) (hlt : Mdbl ^ 2 < F) {r : ℕ} (hr : 2 ≤ r) :
    Sub44Propagation.tau44 τ₁ F r < Sub44Propagation.tau44 τ₁ (Mdbl ^ 2) r := by
  have hpow : (2 * Mdbl ^ 2) ^ (r - 1) < (2 * F) ^ (r - 1) :=
    pow_lt_pow_left₀ (show 2 * Mdbl ^ 2 < 2 * F by linarith [hlt])
      (by positivity) (show r - 1 ≠ 0 by omega)
  show τ₁ / (2 * F) ^ (r - 1) < τ₁ / (2 * Mdbl ^ 2) ^ (r - 1)
  exact div_lt_div_of_pos_left hτpos (pow_pos (by positivity) _) hpow

/-! ## §2. Per-fibre counting and the coefficient lemma -/

/-- **Pointwise fibre counting bound**: for `E = E_y` and any
level-1 tuple `z` over `E`,
`pairEnergy38 E 1 z ≤ pairEnergy38 S r y`.
Proof: `pairEnergy38 E 1 z` counts pairs in `E'_z × E'_z` with
midpoint in `E`; `E'_z ⊆ E` and `E ⊆ S`, so this filtered product
injects (identity map) into the filtered product defining
`pairEnergy38 S r y`. This is the improved counting step: summed
over `z ∈ G₁(E)` it gives `≤ |G₁(E)|·pair(E_y)` with no `|E|` factor. -/
theorem pairEnergy38_fibre_le419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {r : ℕ} {y : Fin r → ZMod N} {z : Fin 1 → ZMod N} :
    Sub38ExtensionEnergy.pairEnergy38 (Sub38ExtensionEnergy.extSet38 S r y) 1 z
      ≤ Sub38ExtensionEnergy.pairEnergy38 S r y := by
  classical
  set E : Finset (ZMod N) := Sub38ExtensionEnergy.extSet38 S r y with hEdef
  have hES : E ⊆ S := Sub38ExtensionEnergy.extSet38_subset S r y
  have hsub : Sub38ExtensionEnergy.extSet38 E 1 z ⊆ E :=
    Sub38ExtensionEnergy.extSet38_subset E 1 z
  unfold Sub38ExtensionEnergy.pairEnergy38
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  obtain ⟨⟨hp1, hp2⟩, w, hwE, hsum⟩ := hp
  exact ⟨⟨hsub hp1, hsub hp2⟩, w, hES hwE, hsum⟩

/-- **Per-fibre coefficient lemma**: if for a coefficient `c ≥ 0` the
level-1 average bound `c·τ₁(E)·|G₁(E)| ≤ Σ_{z∈G₁(E)} pair_E(E'_z)/|E'_z|`
holds for the fibre `E = E_y` (this is `H1_419`/`H1F_419` applied to
`T = E`), then `c·τ₁(E)² ≤ pair_S(E_y)`.
Proof: each summand is `≤ pair_S(E_y)/τ₁(E)` (pointwise counting
bound above, and `|E'_z| ≥ τ₁(E)` on `G₁(E)`), so
`c·τ₁(E)·|G₁(E)| ≤ |G₁(E)|·pair_S(E_y)/τ₁(E)`; cancel
`|G₁(E)| > 0` (`goodPrefixes_card_pos227` at odd `N`, `1 ≤ 2F` — only
nonemptiness is needed, not `|G₁(E)| ≥ τ₁(E)`) and multiply by
`τ₁(E)`. -/
theorem pair_ge419_of_coeff {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {F : ℝ} (hFpos : 0 < F) (h2F : 1 ≤ 2 * F)
    {r : ℕ} {y : Fin r → ZMod N}
    (hEpos : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card)
    {c : ℝ} (_hc : 0 ≤ c)
    (hH : c * Sub57FinalAssembly.tau1Canon (Sub38ExtensionEnergy.extSet38 S r y)
          * ((goodPrefixes (Sub38ExtensionEnergy.extSet38 S r y)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon
                  (Sub38ExtensionEnergy.extSet38 S r y)) F) 1).card : ℝ)
        ≤ ∑ z ∈ goodPrefixes (Sub38ExtensionEnergy.extSet38 S r y)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon
                  (Sub38ExtensionEnergy.extSet38 S r y)) F) 1,
            ((Sub38ExtensionEnergy.pairEnergy38
                (Sub38ExtensionEnergy.extSet38 S r y) 1 z : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38
                  (Sub38ExtensionEnergy.extSet38 S r y) 1 z).card : ℝ)) :
    c * (Sub57FinalAssembly.tau1Canon (Sub38ExtensionEnergy.extSet38 S r y)) ^ 2
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  set E : Finset (ZMod N) := Sub38ExtensionEnergy.extSet38 S r y with hEdef
  set τE : ℝ := Sub57FinalAssembly.tau1Canon E with hτEdef
  set G : Finset (Fin 1 → ZMod N) :=
    goodPrefixes E (Sub44Propagation.tau44 τE F) 1 with hGdef
  have hτEpos : 0 < τE := Sub57FinalAssembly.tau1Canon_pos hEpos
  have hGpos : 0 < G.card :=
    Erdos787Analytic.Sub227ProducedScale.goodPrefixes_card_pos227
      hNodd hEpos hFpos h2F 1 le_rfl
  have hGposR : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hGpos
  have hterm : ∀ z ∈ G,
      ((Sub38ExtensionEnergy.pairEnergy38 E 1 z : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE := by
    intro z hz
    have hpairle : ((Sub38ExtensionEnergy.pairEnergy38 E 1 z : ℕ) : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
      exact_mod_cast pairEnergy38_fibre_le419 (S := S) (r := r) (y := y) (z := z)
    have hτle : τE ≤ ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ) := by
      have h := Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes
        (τ₁ := τE) (K := F) le_rfl hz
      rwa [Sub44Propagation.tau44_one] at h
    have hcardpos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ) :=
      lt_of_lt_of_le hτEpos hτle
    calc ((Sub38ExtensionEnergy.pairEnergy38 E 1 z : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ) :=
          (div_le_div_iff_of_pos_right hcardpos).mpr hpairle
      _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hτEpos hτle
  have hsumle : (∑ z ∈ G, ((Sub38ExtensionEnergy.pairEnergy38 E 1 z : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ))
      ≤ (G.card : ℝ) * (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE) := by
    calc (∑ z ∈ G, ((Sub38ExtensionEnergy.pairEnergy38 E 1 z : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ))
        ≤ ∑ _z ∈ G, ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE :=
          Finset.sum_le_sum hterm
      _ = (G.card : ℝ)
            * (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle : (c * τE) * (G.card : ℝ)
      ≤ (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE) * (G.card : ℝ) := by
    calc (c * τE) * (G.card : ℝ) = c * τE * (G.card : ℝ) := by ring
      _ ≤ ∑ z ∈ G, ((Sub38ExtensionEnergy.pairEnergy38 E 1 z : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ) := hH
      _ ≤ (G.card : ℝ)
            * (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE) := hsumle
      _ = (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE)
            * (G.card : ℝ) := by ring
  have h3 : c * τE
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE :=
    le_of_mul_le_mul_right hle hGposR
  calc c * τE ^ 2 = (c * τE) * τE := by ring
    _ ≤ (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) / τE) * τE :=
        mul_le_mul_of_nonneg_right h3 hτEpos.le
    _ = ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
        div_mul_cancel₀ _ hτEpos.ne'

/-- **Per-fibre `α`-form bound**: from `H1_419` at `T = E_y` and
heredity `τ₁(E_y) ≥ |E_y|/(2·Mdbl²)`,
`pair(E_y) ≥ |E_y|³/(32·N·Mdbl⁴)`. -/
theorem pair_ge419_alpha {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {F Mdbl : ℝ} (hFpos : 0 < F) (h2F : 1 ≤ 2 * F)
    (hMdblpos : 0 < Mdbl) (hH1 : H1_419 F)
    {r : ℕ} {y : Fin r → ZMod N}
    (hEpos : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card)
    (hhered : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (2 * Mdbl ^ 2)
      ≤ Sub57FinalAssembly.tau1Canon (Sub38ExtensionEnergy.extSet38 S r y)) :
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 3
        / (32 * (N : ℝ) * Mdbl ^ 4)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  set E : Finset (ZMod N) := Sub38ExtensionEnergy.extSet38 S r y with hEdef
  set e : ℝ := (E.card : ℝ) with hedef
  set τE : ℝ := Sub57FinalAssembly.tau1Canon E with hτEdef
  have heposR : (0 : ℝ) < e := by
    rw [hedef]
    exact_mod_cast hEpos
  have hnposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hH := hH1 E hEpos
  have hcoeff := pair_ge419_of_coeff hNodd hFpos h2F hEpos (c := (1 / 8) * (e / (N : ℝ)))
    (by positivity) hH
  have ht2 : e ^ 2 / (4 * Mdbl ^ 4) ≤ τE ^ 2 := by
    have hpow := pow_le_pow_left₀
      (div_nonneg heposR.le (by positivity)) hhered 2
    have heq : (e / (2 * Mdbl ^ 2)) ^ 2 = e ^ 2 / (4 * Mdbl ^ 4) := by
      rw [div_pow]
      congr 2
      ring
    rw [heq] at hpow
    exact hpow
  have hmul := mul_le_mul_of_nonneg_left ht2
    (show (0 : ℝ) ≤ (1 / 8) * (e / (N : ℝ)) by positivity)
  have heq2 : ((1 / 8) * (e / (N : ℝ))) * (e ^ 2 / (4 * Mdbl ^ 4))
      = e ^ 3 / (32 * (N : ℝ) * Mdbl ^ 4) := by
    field_simp [hnposR.ne', hMdblpos.ne']
    norm_num
  calc e ^ 3 / (32 * (N : ℝ) * Mdbl ^ 4)
      = ((1 / 8) * (e / (N : ℝ))) * (e ^ 2 / (4 * Mdbl ^ 4)) := heq2.symm
    _ ≤ ((1 / 8) * (e / (N : ℝ))) * τE ^ 2 := hmul
    _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := hcoeff

/-- **Per-fibre `1/F`-form bound**: from `H1F_419` at `T = E_y` and
heredity, `pair(E_y) ≥ |E_y|²/(4·Mdbl⁴·F)`. -/
theorem pair_ge419_F {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {F Mdbl : ℝ} (hFpos : 0 < F) (h2F : 1 ≤ 2 * F)
    (hMdblpos : 0 < Mdbl) (hHF : H1F_419 F)
    {r : ℕ} {y : Fin r → ZMod N}
    (hEpos : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card)
    (hhered : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (2 * Mdbl ^ 2)
      ≤ Sub57FinalAssembly.tau1Canon (Sub38ExtensionEnergy.extSet38 S r y)) :
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
        / (4 * Mdbl ^ 4 * F)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  set E : Finset (ZMod N) := Sub38ExtensionEnergy.extSet38 S r y with hEdef
  set e : ℝ := (E.card : ℝ) with hedef
  set τE : ℝ := Sub57FinalAssembly.tau1Canon E with hτEdef
  have heposR : (0 : ℝ) < e := by
    rw [hedef]
    exact_mod_cast hEpos
  have hH := hHF E hEpos
  have hH' : (1 / F) * τE
        * ((goodPrefixes E (Sub44Propagation.tau44 τE F) 1).card : ℝ)
      ≤ ∑ z ∈ goodPrefixes E (Sub44Propagation.tau44 τE F) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 E 1 z : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 E 1 z).card : ℝ) := by
    have heq : (1 / F) * τE
          * ((goodPrefixes E (Sub44Propagation.tau44 τE F) 1).card : ℝ)
        = τE * ((goodPrefixes E (Sub44Propagation.tau44 τE F) 1).card : ℝ) / F := by
      ring
    rw [heq]
    exact hH
  have hcoeff := pair_ge419_of_coeff hNodd hFpos h2F hEpos (c := 1 / F)
    (by positivity) hH'
  have ht2 : e ^ 2 / (4 * Mdbl ^ 4) ≤ τE ^ 2 := by
    have hpow := pow_le_pow_left₀
      (div_nonneg heposR.le (by positivity)) hhered 2
    have heq : (e / (2 * Mdbl ^ 2)) ^ 2 = e ^ 2 / (4 * Mdbl ^ 4) := by
      rw [div_pow]
      congr 2
      ring
    rw [heq] at hpow
    exact hpow
  have hmul := mul_le_mul_of_nonneg_left ht2
    (show (0 : ℝ) ≤ 1 / F by positivity)
  have heq2 : (1 / F) * (e ^ 2 / (4 * Mdbl ^ 4))
      = e ^ 2 / (4 * Mdbl ^ 4 * F) := by
    field_simp [hFpos.ne', hMdblpos.ne']
  calc e ^ 2 / (4 * Mdbl ^ 4 * F)
      = (1 / F) * (e ^ 2 / (4 * Mdbl ^ 4)) := heq2.symm
    _ ≤ (1 / F) * τE ^ 2 := hmul
    _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := hcoeff

/-! ## §3. Propagation to general `r` -/

/-- **Propagation, `α`-form** (`avgPair419_of_r1`): from `H1_419`
(the scale-only `r = 1` bound for every set) and
`FibreHeredity419`, at every `1 ≤ r`,
`τ(r)²·|G_r|/(32·N·Mdbl⁴) ≤ Σ_{y∈G_r} pair(E_y)/|E_y|`
(`τ = tau44 τ₁ F`). Per term `pair/|E| ≥ |E|²/(32·N·Mdbl⁴)`
(`pair_ge419_alpha` divided by `|E|`), and `|E_y| ≥ τ(r)` on `G_r`. -/
theorem avgPair419_of_r1 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ F Mdbl : ℝ}
    (hτpos : 0 < τ₁) (hFpos : 0 < F) (h2F : 1 ≤ 2 * F) (hMdblpos : 0 < Mdbl)
    (hH1 : H1_419 F) (hhered : FibreHeredity419 S τ₁ F Mdbl)
    {r : ℕ} (hr : 1 ≤ r) :
    (Sub44Propagation.tau44 τ₁ F r) ^ 2
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
        / (32 * (N : ℝ) * Mdbl ^ 4)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hnposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hdenpos : (0 : ℝ) < 32 * (N : ℝ) * Mdbl ^ 4 := by positivity
  have hτrpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ F r :=
    Sub44Propagation.tau44_pos hτpos hFpos r
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
          / (32 * (N : ℝ) * Mdbl ^ 4)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτle : Sub44Propagation.tau44 τ₁ F r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have heposR : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτrpos hτle
    have hEpos : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card := by
      exact_mod_cast heposR
    have hpair := pair_ge419_alpha hNodd hFpos h2F hMdblpos hH1 hEpos
      (hhered r y hy)
    rw [le_div_iff₀ heposR]
    have heq : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
          / (32 * (N : ℝ) * Mdbl ^ 4)
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 3
          / (32 * (N : ℝ) * Mdbl ^ 4) := by
      rw [div_mul_eq_mul_div, ← pow_succ]
    rw [heq]
    exact hpair
  calc (Sub44Propagation.tau44 τ₁ F r) ^ 2
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
          / (32 * (N : ℝ) * Mdbl ^ 4)
      = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          (Sub44Propagation.tau44 τ₁ F r) ^ 2 / (32 * (N : ℝ) * Mdbl ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
            / (32 * (N : ℝ) * Mdbl ^ 4) :=
        Finset.sum_le_sum (fun y hy =>
          (div_le_div_iff_of_pos_right hdenpos).mpr
            (pow_le_pow_left₀ hτrpos.le
              (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy) 2))
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum hterm

/-- **Propagation, `1/F`-form** (`weighted419_of_r1F`): from
`H1F_419` and `FibreHeredity419`, at every `1 ≤ r`,
`τ(r)·|G_r|·c419F ≤ Σ_{y∈G_r} pair(E_y)/|E_y|` with
`c419F = 1/(4·Mdbl⁴·F)`. Per term `pair/|E| ≥ |E|/(4·Mdbl⁴·F)`
(`pair_ge419_F` divided by `|E|`), and `|E_y| ≥ τ(r)` on `G_r`. -/
theorem weighted419_of_r1F {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ F Mdbl : ℝ}
    (hτpos : 0 < τ₁) (hFpos : 0 < F) (h2F : 1 ≤ 2 * F) (hMdblpos : 0 < Mdbl)
    (hHF : H1F_419 F) (hhered : FibreHeredity419 S τ₁ F Mdbl)
    {r : ℕ} (hr : 1 ≤ r) :
    Sub44Propagation.tau44 τ₁ F r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
        * c419F Mdbl F
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hdenpos : (0 : ℝ) < 4 * Mdbl ^ 4 * F := by positivity
  have hτrpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ F r :=
    Sub44Propagation.tau44_pos hτpos hFpos r
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (4 * Mdbl ^ 4 * F)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτle : Sub44Propagation.tau44 τ₁ F r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have heposR : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτrpos hτle
    have hEpos : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card := by
      exact_mod_cast heposR
    have hpair := pair_ge419_F hNodd hFpos h2F hMdblpos hHF hEpos
      (hhered r y hy)
    rw [le_div_iff₀ heposR]
    have heq : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          / (4 * Mdbl ^ 4 * F)
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
          / (4 * Mdbl ^ 4 * F) := by
      rw [div_mul_eq_mul_div, ← pow_two]
    rw [heq]
    exact hpair
  have hc419 : c419F Mdbl F = 1 / (4 * Mdbl ^ 4 * F) := rfl
  calc Sub44Propagation.tau44 τ₁ F r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
          * c419F Mdbl F
      = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          Sub44Propagation.tau44 τ₁ F r / (4 * Mdbl ^ 4 * F) := by
        rw [Finset.sum_const, nsmul_eq_mul, hc419]
        field_simp [hdenpos.ne']
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
            / (4 * Mdbl ^ 4 * F) :=
        Finset.sum_le_sum (fun y hy =>
          (div_le_div_iff_of_pos_right hdenpos).mpr
            (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy))
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum hterm

/-- **Propagation from full `MidAvg44` + `H1_419`** (heredity
discharged by §1): the `α`-form bound
`τ(r)²·|G_r|/(32·N·Mdbl⁴) ≤ Σ_{G_r} pair/|E|` needs only
`MidAvg44 S τ₁ 1 Mdbl 2` (`1 ≤ Mdbl`), odd `N`, `1 ≤ 2F`, and the
scale-only `r = 1` hypothesis `H1_419 F`. -/
theorem avgPair419_of_midAvg44_and_r1 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ F Mdbl : ℝ}
    (hSpos : 0 < S.card) (hτpos : 0 < τ₁) (hFpos : 0 < F) (h2F : 1 ≤ 2 * F)
    (hMdbl1 : 1 ≤ Mdbl)
    (hMid : Sub44Propagation.MidAvg44 S τ₁ 1 Mdbl 2)
    (hH1 : H1_419 F) {r : ℕ} (hr : 1 ≤ r) :
    (Sub44Propagation.tau44 τ₁ F r) ^ 2
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
        / (32 * (N : ℝ) * Mdbl ^ 4)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
  avgPair419_of_r1 hNodd hτpos hFpos h2F (lt_of_lt_of_le one_pos hMdbl1) hH1
    (fibreHeredity419_of_midAvg44 hSpos hτpos hFpos hMdbl1 hMid) hr

/-! ## §4. The exact loss -/

/-- `c419F·F = 1/(4·Mdbl⁴)`. -/
theorem c419F_mul419 {Mdbl F : ℝ} (hF : 0 < F) :
    c419F Mdbl F * F = 1 / (4 * Mdbl ^ 4) := by
  have heq : c419F Mdbl F = (1 / (4 * Mdbl ^ 4)) / F := by
    unfold c419F
    rw [div_div]
  rw [heq, div_mul_cancel₀ _ hF.ne']

/-- **Loss, `1/F`-form**: `c419F·F < 1` for `Mdbl ≥ 1`, i.e.
`c419F < 1/F`. The propagated bound `τ|G|·c419F` is weaker than the
`WeightedAt` target `τ|G|/F` by the factor `4·Mdbl⁴ ≥ 4`. -/
theorem c419F_mul_F_lt_one419 {Mdbl F : ℝ} (hMdbl1 : 1 ≤ Mdbl) (hF : 0 < F) :
    c419F Mdbl F * F < 1 := by
  rw [c419F_mul419 hF]
  rw [div_lt_one (by positivity : (0 : ℝ) < 4 * Mdbl ^ 4)]
  have h4 : (1 : ℝ) ≤ Mdbl ^ 4 := one_le_pow₀ hMdbl1
  linarith

theorem c419F_lt_inv_F419 {Mdbl F : ℝ} (hMdbl1 : 1 ≤ Mdbl) (hF : 0 < F) :
    c419F Mdbl F < 1 / F := by
  have h4 : (1 : ℝ) < 4 * Mdbl ^ 4 := by
    have h1 : (1 : ℝ) ≤ Mdbl ^ 4 := one_le_pow₀ hMdbl1
    linarith
  have hlt : F < (4 * Mdbl ^ 4) * F := lt_mul_of_one_lt_left hF h4
  unfold c419F
  exact one_div_lt_one_div_of_lt hF hlt

/-- **Loss at produced scale**: in-tree `Mdbl kf = 2·Dd kf`
(`Sub69MdblBound.Mdbl`, TuranConflict:19662 — *not* `(Dd kf)^4`), and
for `kf ≥ 1`, `Dd kf ≥ 1`, so `Mdbl kf ≥ 2` and
`c419F (Mdbl kf) F · F = 1/(4·Mdbl⁴) ≤ 1/64`: the propagation loses
at least the factor `64` (in `Dd`-terms `4·(2·Dd)^4 = 64·Dd^4`). -/
theorem loss419_produced {kf : ℕ} (hk1 : 1 ≤ kf) {F : ℝ} (hF : 0 < F) :
    c419F (Sub69MdblBound.Mdbl kf) F * F ≤ 1 / 64 := by
  rw [c419F_mul419 hF]
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hMdbl2 : (2 : ℝ) ≤ Sub69MdblBound.Mdbl kf := by
    have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [heq]
    linarith [hDd1]
  have hpow : (16 : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hMdbl2 4
    norm_num at h ⊢
    exact h
  have h64 : (64 : ℝ) ≤ 4 * (Sub69MdblBound.Mdbl kf) ^ 4 := by linarith [hpow]
  exact one_div_le_one_div_of_le (by norm_num) h64

/-- **The `(Dd)^200 ≤ F` budget does not absorb the loss**: alongside
Sub402's `(Dd kf)^200 ≤ 8·exp(363·kf)` (at `(2:ℝ)^88 ≤ kf`, `2 ≤ kf`),
the propagation constant still satisfies
`c419F (Mdbl kf) F · F ≤ 1/64 < 1` for `F = 8·exp(363·kf)`. The budget
would absorb the factor `4·Mdbl⁴` only against a target of the weaker
shape `τ|G|/F²`; against the exact `WeightedAt` target `τ|G|/F` the
relative loss `1/(4·Mdbl⁴)` is `F`-independent. -/
theorem loss419_no_absorb419 {kf : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ))
    (hk2 : 2 ≤ kf) :
    (Sub69MdblBound.Dd kf) ^ 200 ≤ 8 * Real.exp (363 * (kf : ℝ))
      ∧ c419F (Sub69MdblBound.Mdbl kf) (8 * Real.exp (363 * (kf : ℝ)))
          * (8 * Real.exp (363 * (kf : ℝ))) ≤ 1 / 64 := by
  refine ⟨Erdos787Analytic.Sub402WeightedAt.Dd_pow200_le_K287 hk88 hk2, ?_⟩
  exact loss419_produced (by omega) (by positivity)

/-- **Loss, `α`-form**: the obtained bound
`τ²·|G|/(32·N·Mdbl⁴)` is strictly below the `AvgPairEighth220`
target `(1/8)·(|S|/N)·τ·|G|` whenever `0 < τ ≤ |S|`, `|G| > 0`,
`Mdbl ≥ 1` (ratio `τ/(4·Mdbl⁴·|S|) ≤ 1/(4·Mdbl⁴) ≤ 1/4`). So the
`r = 1`-per-fibre propagation bound does not imply
`AvgPairEighth220`; the missing factor `4·Mdbl⁴·|S|/τ(r)` is exactly
the heredity loss. -/
theorem obtained_lt_target419_alpha {τr Scard N Mdbl Gcard : ℝ}
    (hτ : 0 < τr) (hτS : τr ≤ Scard) (hS : 0 < Scard) (hN : 0 < N)
    (hG : 0 < Gcard) (hMdbl1 : 1 ≤ Mdbl) :
    τr ^ 2 * Gcard / (32 * N * Mdbl ^ 4)
      < (1 / 8) * (Scard / N) * τr * Gcard := by
  have hMdblpos : (0 : ℝ) < Mdbl := lt_of_lt_of_le one_pos hMdbl1
  have htarget : (0 : ℝ) < (1 / 8) * (Scard / N) * τr * Gcard := by positivity
  have heq : τr ^ 2 * Gcard / (32 * N * Mdbl ^ 4)
      = ((1 / 8) * (Scard / N) * τr * Gcard) * (τr / (4 * Mdbl ^ 4 * Scard)) := by
    field_simp [hN.ne', hS.ne', hMdblpos.ne']
    norm_num
  rw [heq]
  have hfactor : τr / (4 * Mdbl ^ 4 * Scard) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < 4 * Mdbl ^ 4 * Scard)]
    have h1 : (1 : ℝ) ≤ Mdbl ^ 4 := one_le_pow₀ hMdbl1
    nlinarith [hτS, hS, h1, hτ]
  calc ((1 / 8) * (Scard / N) * τr * Gcard) * (τr / (4 * Mdbl ^ 4 * Scard))
      < ((1 / 8) * (Scard / N) * τr * Gcard) * 1 :=
        mul_lt_mul_of_pos_left hfactor htarget
    _ = (1 / 8) * (Scard / N) * τr * Gcard := by ring

end Erdos787Analytic.Sub420Propagate

#print axioms Erdos787Analytic.Sub420Propagate.tau1_ge_of_midRep419
#print axioms Erdos787Analytic.Sub420Propagate.tau1_fibre419_of_midAvg44
#print axioms Erdos787Analytic.Sub420Propagate.fibreHeredity419_of_midAvg44
#print axioms Erdos787Analytic.Sub420Propagate.tau1_fibre419_of_extRep
#print axioms Erdos787Analytic.Sub420Propagate.tau44_F_lt_tau44_Mdbl419
#print axioms Erdos787Analytic.Sub420Propagate.pairEnergy38_fibre_le419
#print axioms Erdos787Analytic.Sub420Propagate.pair_ge419_of_coeff
#print axioms Erdos787Analytic.Sub420Propagate.pair_ge419_alpha
#print axioms Erdos787Analytic.Sub420Propagate.pair_ge419_F
#print axioms Erdos787Analytic.Sub420Propagate.avgPair419_of_r1
#print axioms Erdos787Analytic.Sub420Propagate.weighted419_of_r1F
#print axioms Erdos787Analytic.Sub420Propagate.avgPair419_of_midAvg44_and_r1
#print axioms Erdos787Analytic.Sub420Propagate.c419F_mul419
#print axioms Erdos787Analytic.Sub420Propagate.c419F_mul_F_lt_one419
#print axioms Erdos787Analytic.Sub420Propagate.c419F_lt_inv_F419
#print axioms Erdos787Analytic.Sub420Propagate.loss419_produced
#print axioms Erdos787Analytic.Sub420Propagate.loss419_no_absorb419
#print axioms Erdos787Analytic.Sub420Propagate.obtained_lt_target419_alpha
