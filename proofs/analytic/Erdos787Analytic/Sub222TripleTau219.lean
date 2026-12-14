import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub218SignedMain

/-!
# Sub222: `TripleTau219` — Sub218's `TripleTau218` at the tiny-η Chang set `D219`

Scratch only: `C:\Temp\opencode\sub222_tripletau219.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub222_tripletau219.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports `Sub219ModelSq` (tiny-η `D219`, `tailGain217_at_produced219`) and
`Sub218SignedMain` (exact triple rewrite of `Part216`, sufficiency hierarchy).

## Definitions (219 names, defeq to the Sub215/216/218 ones)
Sub219 has no separate `mainSet219`: its `D219` is the existential Chang set of
`exists_eta_D219`/`tailGain217_at_produced219`, and the main set is
`mainSet215 D219 = {ψ : 2ψ ∈ closure(D219)}`. Accordingly
`mainSet219 D := mainSet215 D`, `Part219 := part216 … D`,
`tripleCount219 := tripleCount218`, `weightedTriple219 := weightedTriple218`.

## Verdict
* **Not proved unconditionally.** What is proved:
  - (§1) `Part219 = (|M_{D219}|/N)·Σ_{good} Triple219_y/|E_y|` and the kf-bounded
    `TripleTau219` ⇔ `Part219`-form (`tripleTau219_iff_part219`).
  - (§2) **Sufficiency**: `TripleTau219` at `D219` + `TailGain217` at `D219`
    (from Sub219 `tailGain217_at_produced219`) ⇒ `OffDiagPair214` at produced
    tuples, levels `r < kf` (`offDiagPair_levels_of_tripleTau219_tailGain217219`,
    packaged as `exists_D219_tripleTau219_offDiagPair219`).
  - (§3) Two unconditional special cases of `TripleTau219`:
    (a) `|M_D| = 1` (i.e. `M_D = {0}`, `ann(M_D)` = whole group):
        `Triple219_y = |S|·|E_y|²`, `Part219 = α·Σ|E_y| ≥ ατ#good`
        (`tripleTau219_of_mainSet_card_eq_one`);
    (b) diagonal bound: if `(3/4)·α·τ(r) ≤ |M_D|/N` at level `r` (e.g. `M_D` = all
        characters and `ατ(r) ≤ 4/3`), then `Triple219_y ≥ pair(E_y) ≥ |E_y|`
        closes (`tripleTau219_of_alphaTau_le_mainCard`).
  - (§3) Sufficient conditions ported from Sub218: per-fibre
    `TriplePerFibre219` ⇒ `TripleTau219`, and `SignedMain216(D)` ⇒
    `TripleTau219` (both **not** claimed for `D219`).
  - (§4) Exact reformulation: `TripleTau219 ⇔ WeightedTripleTau219`, i.e.
    `(3/4)·τ(r)·#good_r ≤ Σ_{y∈good_r} |E_y|·R_y` with per-fibre ratio
    `R_y = |M_D|·Triple219_y / (|S|·|E_y|²)`. Per-fibre `R_y ≥ 3/4` on good
    fibres is sufficient (`tripleTau219_of_ratio_ge`).

* **Exact remaining inequality**: `WeightedTripleTau219` at `D219`
  (equivalently `TripleTau219`) at produced tuples, levels `1 ≤ r < kf`.
  The per-fibre strengthening `R_y ≥ 3/4` is **false for arbitrary subgroups**
  (counterexample found numerically: `N=135`, `S` of size 8,
  `|M|=3`, a singleton good fibre with `τ₁=1/2` and `R_y=0.375`;
  `sub222_perfibre_search.py`), so any proof must use that `D219` is the
  tiny-η Chang set (its span contains the `η219`-large spectrum), not just
  that `M_D` is a subgroup. For arbitrary `T ⊆ S` the per-fibre form is also
  false already in Sub218's terms (coset-concentrated `T`).

* **Numerics** (`sub222_numeric.py`, `sub222_search.py`; FFT, `K=20` analogues,
  `η219² = min_{1≤r<kf} τ(r)³#good_r/(16(r+1)N²|S|^{r+1})`, `M` = span of the
  `η219`-large spectrum doubled, as in Sub218/219):
  `Part/(ατ(r)#good)` at tiny η (needed `≥3/4`): interval50 `40.4` (r=1),
  `1614` (r=2); random50 `29.0`; random500 `6.33`; interval500 `40.0`;
  subgroup945 `18.0` (`|M|=9`); periodic9999 `6.0` (`|M|=9`);
  periodic999 mod3∈{0,1} `3.0` (`|M|=3`); two-interval `20.0`.
  At tiny η, `M_{D219}` is the whole dual for interval/random cases
  (random: `|M|={0}` at `η=1/2` jumps to all at `η219`, since
  `|μ̂(1)| ≫ η219`), and a proper subgroup for periodic/subgroup cases
  (unchanged from `η=1/2`). Minimum per-fibre `R_y` over good fibres at tiny η:
  `20.2, 7.8, 3.0, 9.0, 3.0, 20.0, 2.1, 10.0` in the cases above.
  Broad small-case search (80 random + structured `S`, `N ≤ 1009`, `r ≤ 2`,
  `sub222_search.py`): worst summed ratio at tiny η `≈2.00` (no failures),
  worst good-fibre `R_y ≈0.95` (still `>3/4`), whereas arbitrary subgroups
  give `R_y = 0.375` (above). So the summed inequality appears to hold with
  margin `≈2.7×` at tiny η in all computed cases; the missing step is a proof
  that the `|E_y|`-weighted average of `R_y` over good fibres is `≥3/4`,
  using the Chang property of `D219` (equivalently `WeightedTripleTau219`).
  Mechanism in the computed cases: `M={0}` gives ratio `Σ|E|/(τ#good)≥1`
  exactly; `M`=all gives `Σ pair(E_y)/|E_y|` (diagonal `pair≥|E_y|` plus
  midpoint pairs); proper `M` (periodic `S`) gives the `ann(M)`-smoothed
  triple count with `|2S∩c| ≈ |S|/|M|` supplying the factor.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub214OffDiag
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub222TripleTau219

set_option maxRecDepth 8192

/-! ## §0. 219 definitions (defeq to Sub215/216/218) -/

/-- Main set at `D219`: `M_D = {ψ : 2ψ ∈ closure(D)}` (Sub215 `mainSet215`). -/
noncomputable def mainSet219 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    Finset (AddChar (ZMod N) ℂ) :=
  mainSet215 D

/-- Triple count at `D219` (Sub218 `tripleCount218`):
`#{t∈2S, a,b∈E : a+b−t ∈ ann(M_D)}`. -/
noncomputable def tripleCount219 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  tripleCount218 S T D

/-- Weighted triple sum over good fibres (Sub218 `weightedTriple218`). -/
noncomputable def weightedTriple219 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  weightedTriple218 S τ₁ K r D

/-- Smoothed main partial sum at `D219` (Sub216 `part216 … D`). -/
noncomputable def Part219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  part216 S τ₁ K r D

/-- **Target inequality `TripleTau219`** (kf-bounded form consumed downstream):
`(3/4)·α·τ(r)·#good_r ≤ (|M_D|/N)·Σ_{y∈good_r} Triple219_y/|E_y|`
for `1 ≤ r < kf`. -/
def TripleTau219 {kf : ℕ} {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((mainSet219 D).card : ℝ) / (N : ℝ) * weightedTriple219 S τ₁ K r D

/-- Per-fibre strengthening (sufficient, not claimed in general):
`|M_D|·Triple219_y ≥ (3/4)·|S|·|E_y|²` for every good `y` (all levels `r ≥ 1`,
as in Sub218 `TriplePerFibre218`). -/
def TriplePerFibre219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    (3 / 4) * (S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
      ≤ ((mainSet219 D).card : ℝ)
        * tripleCount219 S (Sub38ExtensionEnergy.extSet38 S r y) D

/-! ## §1. Exact triple rewrite and `Part219` form -/

/-- **Exact rewrite**: `Part219 = (|M_D|/N)·Σ_{good} Triple219_y/|E_y|`
(Sub218 `part216_eq_weightedTriple218`). -/
theorem part219_eq_weightedTriple219 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    Part219 S τ₁ K r D
      = ((mainSet219 D).card : ℝ) / (N : ℝ) * weightedTriple219 S τ₁ K r D :=
  part216_eq_weightedTriple218 hNodd S τ₁ K r D

/-- `TripleTau219` in `Part219` form. -/
theorem tripleTau219_iff_part219 {kf : ℕ} {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) :
    TripleTau219 (kf := kf) S τ₁ K D
      ↔ ∀ r : ℕ, 1 ≤ r → r < kf →
          (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            ≤ Part219 S τ₁ K r D := by
  classical
  constructor
  · intro h r hr hrkf
    rw [part219_eq_weightedTriple219 hNodd S τ₁ K r D]
    exact h r hr hrkf
  · intro h r hr hrkf
    rw [← part219_eq_weightedTriple219 hNodd S τ₁ K r D]
    exact h r hr hrkf

/-- **`SignedMain216(D) ⇒ TripleTau219`** (ported from Sub218
`tripleTau218_of_signedMain218`; so `TripleTau219` is strictly weaker than (B)). -/
theorem tripleTau219_of_signedMain216 {kf : ℕ} {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ))
    (hB : SignedMain216 S τ₁ K D) :
    TripleTau219 (kf := kf) S τ₁ K D := by
  rw [tripleTau219_iff_part219 hNodd S τ₁ K D]
  intro r hr _hrkf
  exact (tripleTau218_iff_part218 hNodd S τ₁ K D).mp
    (tripleTau218_of_signedMain218 hNodd S τ₁ K D hB) r hr

/-- **`TriplePerFibre219 ⇒ TripleTau219`** (ported from Sub218
`tripleTau218_of_triplePerFibre218`). -/
theorem tripleTau219_of_triplePerFibre219 {kf : ℕ} {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ))
    (hper : TriplePerFibre219 S τ₁ K D) :
    TripleTau219 (kf := kf) S τ₁ K D := by
  rw [tripleTau219_iff_part219 hNodd S τ₁ K D]
  intro r hr _hrkf
  exact (tripleTau218_iff_part218 hNodd S τ₁ K D).mp
    (tripleTau218_of_triplePerFibre218 hNodd S τ₁ K D hper) r hr

/-! ## §2. Sufficiency at produced tuples: `TripleTau219` + `TailGain217`
⇒ `OffDiagPair214` (the `D219` from Sub219) -/

/-- **Sufficiency at level `r`**: `TripleTau219` (level form) + tail gain
`TailGain217` level bound under `2 ≤ αK` imply `Rem216` at level `r`
(via Sub218 `rem216_level_of_tripleTau_tailGain218`). -/
theorem rem216_level_of_tripleTau219_tailGain217219 {N : ℕ} [NeZero N] (_hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (D : Finset (AddChar (ZMod N) ℂ))
    (hαK : (2 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hTriple : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ Part219 S τ₁ K r D)
    (hA : tailCS216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        + tail216 S τ₁ K r D ≤ Part219 S τ₁ K r D :=
  rem216_level_of_tripleTau_tailGain218 hτ₁pos hK hr D hαK hTriple hA

/-- **Produced-tuple assembly**: `TripleTau219` at `D` + `TailGain217` at `D`
(Sub219 `tailGain217_at_produced219` supplies the latter for `D219`, together
with `hDtail`) imply `OffDiagPair214` at produced tuples, levels `r < kf`,
via `Rem216` and Sub216 `offDiagPair_levels_of_rem216` (with `αK ≥ 8` proved
as in Sub218 §6). -/
theorem offDiagPair_levels_of_tripleTau219_tailGain217219 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 (X''.image f)) ψ‖
        ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
    (hTriple : TripleTau219 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) D)
    (hTail : TailGain217 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) D) :
    ∀ r : ℕ, r < kf →
      (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (r + 1) - 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r,
            (((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                - ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ))
              / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  classical
  apply offDiagPair_levels_of_rem216 hprod D hDtail
  intro r hr1 hrkf
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTriplePart := (tripleTau219_iff_part219 hNodd _ _ _ D).mp hTriple r hr1 hrkf
  exact rem216_level_of_tripleTau219_tailGain217219 hNodd hτpos hKpos hr1 D
    (by linarith [hαK8]) hTriplePart (hTail r hr1 hrkf)

/-- **Packaged produced statement**: at a produced tuple there is a single
tiny-η Chang set `D219` (Sub219 `tailGain217_at_produced219`: dissociated,
`‖Ŝ‖ ≤ α·η219 ≤ α/2` outside its closure, `SumSqB217` levels,
`TailGain217`) such that `TripleTau219` at `D219` implies `OffDiagPair214`
at levels `r < kf`. This is the exact remaining input split: Sub219 closed
the tail; `TripleTau219(219)` is all that remains. -/
theorem exists_D219_tripleTau219_offDiagPair219 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η)
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
      ∧ (∀ r : ℕ, 1 ≤ r → r < kf →
          (∑ ψ ∈ outSet216 D,
              (specB215 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r ψ) ^ 2)
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)
                * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2
                * ((goodPrefixes (X''.image f)
                    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                      (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) ^ 2)
              / (16 * (N : ℝ) ^ 4))
      ∧ TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D
      ∧ (TripleTau219 (kf := kf) (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) D
          → ∀ r : ℕ, r < kf →
            (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ))) (r + 1) - 1)
                * ((goodPrefixes (X''.image f)
                    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                      (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
              ≤ ∑ y ∈ goodPrefixes (X''.image f)
                  (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ)))) r,
                  (((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                      - ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ))
                    / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)) := by
  classical
  obtain ⟨η, D, hηnn, hηle, hDdis, hηout, hDtail, hSumSq, hTail⟩ :=
    tailGain217_at_produced219 hprod
  refine ⟨η, D, hηnn, hηle, hDdis, hηout, hDtail, hSumSq, hTail, ?_⟩
  intro hTriple
  exact offDiagPair_levels_of_tripleTau219_tailGain217219 hprod D hDtail hTriple hTail

/-! ## §3. Two unconditional special cases of `TripleTau219` -/

/-- If `|M_D| = 1` then `M_D = {0}` and `ann(M_D)` is the whole group. -/
theorem annihilator216_eq_univ_of_mainSet_card_eq_one {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) (hM : (mainSet215 D).card = 1) :
    annihilator216 D = Finset.univ := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hM
  have ha0 : a = 0 := by
    have h0 := zero_mem_mainSet215 (N := N) D
    rw [ha] at h0
    exact (Finset.mem_singleton.mp h0).symm
  ext x
  simp only [Finset.mem_univ, iff_true]
  unfold annihilator216
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ x, fun ψ hψ => ?_⟩
  rw [ha, ha0] at hψ
  rw [Finset.mem_singleton.mp hψ]
  simp

/-- **`M_D = {0}` case**: `Triple219_y = |S|·|E_y|²` (annihilator = whole group,
`|2S| = |S|` for odd `N`). -/
theorem tripleCount219_of_mainSet_card_eq_one {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ))
    (hM : (mainSet215 D).card = 1) :
    tripleCount219 S T D = (S.card : ℝ) * ((T.card : ℝ)) ^ 2 := by
  classical
  have hann := annihilator216_eq_univ_of_mainSet_card_eq_one D hM
  have htwo : ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast twoS38_card214 hNodd S
  unfold tripleCount219 tripleCount218
  rw [hann]
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul]
  rw [htwo]
  ring

/-- **`TripleTau219` when `|M_D| = 1`**: `Part219 = α·Σ_{good}|E_y| ≥ ατ#good`
(hence `≥ (3/4)ατ#good`). This covers the case where the `η219`-large spectrum
is `{0}`; numerically at tiny η this is typically *not* the `D219` case
(random/interval `S` give `M_D` = all characters), see header. -/
theorem tripleTau219_of_mainSet_card_eq_one {kf : ℕ} {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (D : Finset (AddChar (ZMod N) ℂ))
    (hM : (mainSet215 D).card = 1) :
    TripleTau219 (kf := kf) S τ₁ K D := by
  classical
  intro r hr _hrkf
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hEpos : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := fun y hy =>
    by exact_mod_cast
      (Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
        hSpos hτ₁pos hKpos hy).ne'
  have hPart : ((mainSet219 D).card : ℝ) / (N : ℝ) * weightedTriple219 S τ₁ K r D
      = ((S.card : ℝ) / (N : ℝ))
        * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          = (S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      intro y hy
      have ht := tripleCount219_of_mainSet_card_eq_one hNodd S
        (Sub38ExtensionEnergy.extSet38 S r y) D hM
      unfold tripleCount219 at ht
      rw [ht]
      field_simp [hEpos y hy]
    unfold weightedTriple219 weightedTriple218 mainSet219
    rw [hM]
    have hsum : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹)
        = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            (S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Finset.sum_congr rfl (fun y hy => hterm y hy)
    rw [hsum, ← Finset.mul_sum]
    push_cast
    field_simp
  have hmain := alpha_tau_card_le_main0216 S τ₁ K hr
  rw [hPart]
  have h34 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  have hle : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)
        (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le) (Nat.cast_nonneg _)
    nlinarith [hnn, h34]
  exact le_trans hle (le_trans hmain (le_of_eq (Finset.mul_sum _ _ _).symm))

/-- **Diagonal case of `TripleTau219`**: if `(3/4)·α·τ(r) ≤ |M_D|/N` at level
`r`, then `Triple219_y ≥ pair(E_y) ≥ |E_y|` (Sub218
`pairEnergy_le_tripleCount218` + `card_extSet38_le_pairEnergy38`) gives
`Part219 ≥ (|M_D|/N)·#good_r ≥ (3/4)·α·τ(r)·#good_r`. -/
theorem tripleTau219_of_alphaTau_le_mainCard {kf : ℕ} {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (D : Finset (AddChar (ZMod N) ℂ))
    (hdiag : ∀ r : ℕ, 1 ≤ r → r < kf →
      (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        ≤ ((mainSet219 D).card : ℝ) / (N : ℝ)) :
    TripleTau219 (kf := kf) S τ₁ K D := by
  classical
  intro r hr hrkf
  have hEpos : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := fun y hy =>
    by exact_mod_cast
      (Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
        hSpos hτ₁pos hKpos hy).ne'
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (1 : ℝ) ≤ tripleCount219 S (Sub38ExtensionEnergy.extSet38 S r y) D
        * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
    intro y hy
    have hpairE : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ tripleCount219 S (Sub38ExtensionEnergy.extSet38 S r y) D :=
      le_trans (by exact_mod_cast
        Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S r y)
        (pairEnergy_le_tripleCount218 S r y D)
    have h1 : (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ ≥ 0 :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hpairE h1
    rwa [mul_inv_cancel₀ (hEpos y hy)] at h2
  have hweighted : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ weightedTriple219 S τ₁ K r D := by
    unfold weightedTriple219 weightedTriple218
    calc ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ :=
          Finset.sum_le_sum hterm
  calc (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = ((3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring
    _ ≤ (((mainSet219 D).card : ℝ) / (N : ℝ))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
        mul_le_mul_of_nonneg_right (hdiag r hr hrkf) (Nat.cast_nonneg _)
    _ ≤ ((mainSet219 D).card : ℝ) / (N : ℝ) * weightedTriple219 S τ₁ K r D :=
        mul_le_mul_of_nonneg_left hweighted
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-! ## §4. Exact remaining inequality in per-fibre ratio form -/

/-- Per-fibre ratio `R_y = |M_D|·Triple219_y / (|S|·|E_y|²)`
(the expected value is `≈1` for equidistributed fibres; numerics at tiny η
give min `R_y ≥ 0.95` over good fibres in the broad search, but `R_y = 0.375`
occurs for arbitrary subgroups — see header). -/
noncomputable def tripleRatio219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) (y : Fin r → ZMod N) : ℝ :=
  ((mainSet219 D).card : ℝ)
    * tripleCount219 S (Sub38ExtensionEnergy.extSet38 S r y) D
    / ((S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)

theorem tripleRatio219_nonneg {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) (y : Fin r → ZMod N) :
    0 ≤ tripleRatio219 S r D y := by
  unfold tripleRatio219 tripleCount219
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (tripleCount218_nonneg S _ D)) (by positivity)

/-- **Exact remaining inequality (weighted ratio form)**:
`(3/4)·τ(r)·#good_r ≤ Σ_{y∈good_r} |E_y|·R_y` for `1 ≤ r < kf`. -/
def WeightedTripleTau219 {kf : ℕ} {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (3 / 4) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * tripleRatio219 S r D y

/-- `TripleTau219 ⇔ WeightedTripleTau219`: per good fibre,
`(|M_D|/N)·Triple_y/|E_y| = α·(|E_y|·R_y)`. -/
theorem tripleTau219_iff_weightedTripleTau219 {kf : ℕ} {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (D : Finset (AddChar (ZMod N) ℂ)) :
    TripleTau219 (kf := kf) S τ₁ K D ↔ WeightedTripleTau219 (kf := kf) S τ₁ K D := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hαpos : (0 : ℝ) < (S.card : ℝ) / (N : ℝ) := div_pos hSposR hNpos
  have hterm : ∀ (r : ℕ) (y : Fin r → ZMod N),
      y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r →
      (((mainSet219 D).card : ℝ) / (N : ℝ))
          * (tripleCount219 S (Sub38ExtensionEnergy.extSet38 S r y) D
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹)
        = ((S.card : ℝ) / (N : ℝ))
          * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * tripleRatio219 S r D y) := by
    intro r y hy
    have hEne : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := by
      exact_mod_cast
        (Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
          hSpos hτ₁pos hKpos hy).ne'
    unfold tripleRatio219
    field_simp
  constructor
  · intro h r hr hrkf
    have hlev := h r hr hrkf
    have hsum : ((mainSet219 D).card : ℝ) / (N : ℝ)
          * weightedTriple219 S τ₁ K r D
        = ((S.card : ℝ) / (N : ℝ))
          * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
                * tripleRatio219 S r D y := by
      unfold weightedTriple219 weightedTriple218
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y hy => hterm r y hy)
    rw [hsum] at hlev
    have hlev' : ((S.card : ℝ) / (N : ℝ))
          * ((3 / 4) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
        ≤ ((S.card : ℝ) / (N : ℝ))
          * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
                * tripleRatio219 S r D y := by
      have heq : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          = ((S.card : ℝ) / (N : ℝ))
            * ((3 / 4) * Sub44Propagation.tau44 τ₁ K r
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
      rwa [heq] at hlev
    exact le_of_mul_le_mul_left hlev' hαpos
  · intro h r hr hrkf
    have hsum : ((mainSet219 D).card : ℝ) / (N : ℝ)
          * weightedTriple219 S τ₁ K r D
        = ((S.card : ℝ) / (N : ℝ))
          * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
                * tripleRatio219 S r D y := by
      unfold weightedTriple219 weightedTriple218
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y hy => hterm r y hy)
    rw [hsum]
    have hlev := h r hr hrkf
    have hmul := mul_le_mul_of_nonneg_left hlev hαpos.le
    have heq : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = ((S.card : ℝ) / (N : ℝ))
          * ((3 / 4) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    rw [heq]
    exact hmul

/-- **Per-fibre ratio bound ⇒ `TripleTau219`**: if `R_y ≥ 3/4` for every good
fibre at levels `1 ≤ r < kf`, then `WeightedTripleTau219` (using
`Σ_{good}|E_y| ≥ τ(r)·#good_r`), hence `TripleTau219`. This per-fibre bound is
the cleanest sufficient form of the remaining inequality; it is false for
arbitrary subgroups (header counterexample) and must use the tiny-η Chang
property of `D219`. -/
theorem tripleTau219_of_ratio_ge {kf : ℕ} {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (D : Finset (AddChar (ZMod N) ℂ))
    (hratio : ∀ r : ℕ, 1 ≤ r → r < kf →
      ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (3 / 4 : ℝ) ≤ tripleRatio219 S r D y) :
    TripleTau219 (kf := kf) S τ₁ K D := by
  classical
  rw [tripleTau219_iff_weightedTripleTau219 hSpos hτ₁pos hKpos D]
  intro r hr hrkf
  have hsumE : Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.tau44 τ₁ K r)
        = Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    exact Finset.sum_le_sum (fun y hy =>
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (3 / 4) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * tripleRatio219 S r D y :=
    fun y hy => by
      have hE : (0 : ℝ) ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Nat.cast_nonneg _
      have h := mul_le_mul_of_nonneg_left (hratio r hr hrkf y hy) hE
      rw [show (3 / 4 : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * (3 / 4) from mul_comm _ _]
      exact h
  calc (3 / 4) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = (3 / 4) * (Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    _ ≤ (3 / 4) * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsumE (by norm_num)
    _ = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (3 / 4) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * tripleRatio219 S r D y :=
        Finset.sum_le_sum hterm

end Erdos787Analytic.Sub222TripleTau219

#print axioms Erdos787Analytic.Sub222TripleTau219.part219_eq_weightedTriple219
#print axioms Erdos787Analytic.Sub222TripleTau219.tripleTau219_iff_part219
#print axioms Erdos787Analytic.Sub222TripleTau219.tripleTau219_of_signedMain216
#print axioms Erdos787Analytic.Sub222TripleTau219.tripleTau219_of_triplePerFibre219
#print axioms Erdos787Analytic.Sub222TripleTau219.offDiagPair_levels_of_tripleTau219_tailGain217219
#print axioms Erdos787Analytic.Sub222TripleTau219.exists_D219_tripleTau219_offDiagPair219
#print axioms Erdos787Analytic.Sub222TripleTau219.tripleTau219_of_mainSet_card_eq_one
#print axioms Erdos787Analytic.Sub222TripleTau219.tripleTau219_of_alphaTau_le_mainCard
#print axioms Erdos787Analytic.Sub222TripleTau219.tripleTau219_iff_weightedTripleTau219
#print axioms Erdos787Analytic.Sub222TripleTau219.tripleTau219_of_ratio_ge
