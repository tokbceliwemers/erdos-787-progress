import Erdos787Analytic.Sub538Dens489
import Erdos787Analytic.Sub529Dens490

/-!
# Sub494 — Truth of `MargUpper493` and `RowCountGe493`; averaged replacement

Scratch only: `C:\Temp\opencode\sub494_marg.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub542Marg`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub494_marg.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Verdict (exact)

* **`MargUpper493` for all `c ∈ C2` is FALSE as a universal statement.**
  §A1: a halved piece `(c+P)/2` can be entirely contained in `X0`
  (density `1`), or have density `δ` for any subset `P1 ⊆ P`; then
  `hits_P(c,W0) = |P1|` while `γ0 = |P1|/N` (carrier `B = univ`), so
  MargUpper fails whenever `|P|(1+εu) < N`
  (`not_margUpper_midImage494`, `not_margUpper_fullPiece494`).
  Densities `δ ≫ γ0(1+εu)` are the obstruction; at produced scale
  `γ0 ≈ α` tiny, so even `δ = 1/2` violates MargUpper whenever
  `γ0(1+εu) < 1/2` (`gamma0_mul_lt_half494`).  What produced scale
  *does* exclude is density `1` (a full Bohr piece would contain an
  `AP_{2k}` by Meshalkin, Sub535/Sub536; see `.md`): the `δ = 1`
  model is not produced-compatible, but `δ = 1/2` models are not
  excluded by counting, and no in-tree regularity theorem bounds
  `dens_{X0}` in halved pieces at *every* centre (Sub538 §B(ii):
  Sub511 `DefectAvg486` is `L²`-averaged over a spectral sub-Bohr
  set; Sub515 first moment gives existence/most centres, not `∀c`).
  Averaging over `C2` does not refute MargUpper (average
  `≈ γ0|P|·|B|/|C2| ≤ γ0|P|`), so the refutation is genuinely via
  max ≫ average, formalised above.

* **`RowCountGe493` for all `x ∈ X0` is Row489 pointwise; it is FALSE
  as a universal statement and is not implied by averaged/kept-mass
  information.**  §A2: any `x` with `rowCount(x) = 1` violates it as
  soon as `γ0(1-εr)|X0| > 1` (`not_rowCountGe493_of_rowCount_eq_one494`);
  concrete finite model in `ZMod 3` with `X0 = {0,1}`, `B = univ`,
  `γ0 = 2/3` (`not_rowCountGe_pair494`).  At produced scale a point
  whose midpoints with every other point of `X0` leave `X0`
  (isolated point far from an AP-free cluster; see `.md`) has
  `rowCount = 1 ≪ γ0|X0| ≈ α²|B0|`.  Sub537 kept-mass gives the bound
  only on the kept set `kept491` (mass `1-η` from a variance budget),
  not for all `x`.

## What is proved instead (§B, unconditional counting)

* **Markov centres:** from `Σ_{c∈C2} hits(c) ≤ |P||W0|`
  (`sum_hits493_le494`), most centres are good for the upper marg:
  `BadCentres494` has `|Bad|·γ0(1+εu)|P| ≤ |P||W0|`, hence
  `|Bad| ≤ |B|/(1+εu)` when `γ0 = |W0|/|B|` (`badCentres_card_le494`).
* **Centre-kept rows:** `KeptCentres494 X0 BadC θ` = rows `x` with at
  most `θ|X0|` bad centres among `x+y`, `y ∈ X0`; Markov on pairs
  gives `(keptCentres494_card_ge494)`
  `|kept| ≥ |X0| - |BadC|/θ`.
* **Averaged corr on the kept set** (`corr_of_margUpperAvg494`, the
  Dens489 corr form restricted to kept rows, error
  `εu + εr + θ/γ0`): MargUpper on good centres + RowCountGe on kept
  rows + bad-pair fraction `≤ θ` for kept rows imply
  `Σ_{t∈P} rowCount(x+t) ≤ |P|(rowCount(x) + (εu+εr+θ/γ0)γ0|X0|)`
  for `x` kept.  Instantiated at the Markov good/bad centres:
  `corr_on_keptCentres494`.
* **Converse kept RowCountGe** (`rowCountGeOn_kept_of_margLowerAvg_corr494`):
  MargLower on good centres + bad-pair fraction + corr on kept rows
  imply `γ0(1-εl-θ-εc)|X0| ≤ rowCount(x)` for kept `x`, i.e.
  `RowCountGeOn494` with `εr = εl+θ+εc`; at `εr = 1/(9216k²)` this
  kept set lies inside Sub529 `kept491`
  (`subset_kept491_of_rowCountGeOn494`).

## Honest quantitative flag

The Markov kept bound is **vacuous at produced scale**: it gives
kept fraction `≥ 1 - |BadC|/(θ|X0|)`, and with
`|BadC| ≤ |B|/(1+εu)`, `|X0| = γ0|B|` this is
`≥ 1 - 1/(θγ0(1+εu))`, which is `≤ 0` whenever
`θγ0(1+εu) ≤ 1` (`one_sub_inv_le_zero494`).  Since the corr error
needs `θ/γ0` small (`θ ≪ γ0 ≪ 1`), first-moment Markov on centres
does **not** produce a large centre-kept set with small `θ` at
produced scales; that step needs second-moment/defect input
(Sub511 `L²` defect, or a representation bound
`r(c) = |X0 ∩ (c-X0)| ≲ γ0|X0|`), exactly as Sub537 needs variance
for kept mass.  The conditional theorems above isolate the exact
interfaces (`RowCountGeOn494` on kept rows, bad-pair fraction `θ`)
that such input must supply.  See `.md` for scale numerics.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub538Dens489
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub529Dens490

namespace Erdos787Analytic.Sub542Marg

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §A1. MargUpper493 ∀c is false: halved-piece models -/

/-- Hit counts are at most `|P|`. -/
theorem hits493_le_card494 {N : ℕ} {P W0 : Finset (ZMod N)} (c : ZMod N) :
    hits493 P W0 c ≤ (P.card : ℝ) := by
  unfold hits493
  exact_mod_cast Finset.card_filter_le _ _

/-- Hit counts are nonnegative (cast card). -/
theorem hits493_nonneg494 {N : ℕ} {P W0 : Finset (ZMod N)} (c : ZMod N) :
    0 ≤ hits493 P W0 c := by
  unfold hits493
  exact Nat.cast_nonneg _

/-- If every `c+t` lies in `W0`, the hit count is all of `P` (density 1). -/
theorem hits493_eq_card_of_forall494 {N : ℕ} {P W0 : Finset (ZMod N)} {c : ZMod N}
    (h : ∀ t ∈ P, c + t ∈ W0) :
    hits493 P W0 c = (P.card : ℝ) := by
  unfold hits493
  rw [Finset.filter_true_of_mem h]

/-- One centre with hit count above the MargUpper threshold refutes
`MargUpper493` (all-centres form). -/
theorem not_margUpper493_of_lt494 {N : ℕ} {W0 P C2 : Finset (ZMod N)}
    {γ0 εu : ℝ} {c : ZMod N} (hc : c ∈ C2)
    (hlt : γ0 * (1 + εu) * (P.card : ℝ) < hits493 P W0 c) :
    ¬ MargUpper493 W0 P C2 γ0 εu :=
  fun h => absurd (h c hc) (not_le.mpr hlt)

/-- Density form: a centre whose `W0`-density in `c+P` is `≥ δ` with
`δ > γ0(1+εu)` refutes `MargUpper493`. -/
theorem not_margUpper493_of_density494 {N : ℕ} {W0 P C2 : Finset (ZMod N)}
    {γ0 εu δ : ℝ} {c : ZMod N} (hc : c ∈ C2) (hPpos : 0 < (P.card : ℝ))
    (hδhits : δ * (P.card : ℝ) ≤ hits493 P W0 c) (hδgt : γ0 * (1 + εu) < δ) :
    ¬ MargUpper493 W0 P C2 γ0 εu := by
  apply not_margUpper493_of_lt494 hc
  calc γ0 * (1 + εu) * (P.card : ℝ) < δ * (P.card : ℝ) :=
        mul_lt_mul_of_pos_right hδgt hPpos
    _ ≤ hits493 P W0 c := hδhits

/-- Halving is injective in the second argument (`N` odd). -/
theorem midZ490_injective494 {N : ℕ} [NeZero N] (hNodd : Odd N) (c : ZMod N) :
    Function.Injective (fun t => midZ490 hNodd c t) := by
  intro a b h
  have h2 := congrArg (fun z => z + z) h
  rw [midZ490_add_self hNodd c a, midZ490_add_self hNodd c b] at h2
  exact add_left_cancel h2

/-- The halved piece `(c+P1)/2` as `X0`: images of `P1` under halving
at centre `c`. -/
noncomputable def midImage494 {N : ℕ} [NeZero N] (hNodd : Odd N) (c : ZMod N)
    (P1 : Finset (ZMod N)) : Finset (ZMod N) :=
  P1.image (fun t => midZ490 hNodd c t)

theorem card_midImage494 {N : ℕ} [NeZero N] (hNodd : Odd N) (c : ZMod N)
    (P1 : Finset (ZMod N)) :
    (midImage494 hNodd c P1).card = P1.card :=
  Finset.card_image_of_injective _ (midZ490_injective494 hNodd c)

/-- **Halved-piece hits:** for `X0 = (c+P1)/2` with `P1 ⊆ P`, the hit
count at `c` for `W0of X0` is exactly `|P1|` (density `|P1|/|P|` in
the halved piece). -/
theorem hits_midImage494 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {P P1 : Finset (ZMod N)} {c : ZMod N} (hsub : P1 ⊆ P) :
    hits493 P (W0of (midImage494 hNodd c P1)) c = (P1.card : ℝ) := by
  classical
  rw [hits_W0of_eq493 hNodd]
  have hfilter : (midImage494 hNodd c P1).filter (fun z => z + z - c ∈ P) =
      midImage494 hNodd c P1 := by
    apply Finset.filter_true_of_mem
    intro z hz
    unfold midImage494 at hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have e : midZ490 hNodd c t + midZ490 hNodd c t - c = t := by
      rw [midZ490_add_self hNodd c t]; abel
    rw [e]; exact hsub ht
  rw [hfilter, card_midImage494]

/-- With carrier `B = univ` (Bohr set of the empty character family),
`γ0of univ ((c+P1)/2) = |P1|/N`. -/
theorem gamma0of_univ_midImage494 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (c : ZMod N) (P1 : Finset (ZMod N)) :
    gamma0of Finset.univ (midImage494 hNodd c P1) =
      (P1.card : ℝ) / (N : ℝ) := by
  have h1 : (W0of (midImage494 hNodd c P1)).card = P1.card := by
    rw [W0of_card489 hNodd, card_midImage494]
  have h2 : ((Finset.univ : Finset (ZMod N)).card : ℝ) = (N : ℝ) := by
    rw [Finset.card_univ, ZMod.card]
  unfold gamma0of
  rw [h1, h2]

/-- **Refutation of MargUpper493 ∀c (density `|P1|/|P|` model):**
for `X0 = (c+P1)/2`, `P1 ⊆ P` nonempty, `c ∈ C2`, if
`|P|(1+εu) < N` then MargUpper493 fails at `c` (hit count `|P1|`
exceeds `γ0(1+εu)|P| = |P1|·|P|(1+εu)/N`).  The condition
`|P|(1+εu) < N` is the exact scale hypothesis: it says the piece
`P` is not almost the whole group. -/
theorem not_margUpper_midImage494 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {P P1 C2 : Finset (ZMod N)} {c : ZMod N} {εu : ℝ}
    (hsub : P1 ⊆ P) (hP1ne : P1.Nonempty) (hc : c ∈ C2)
    (hcard : (P.card : ℝ) * (1 + εu) < (N : ℝ)) :
    ¬ MargUpper493 (W0of (midImage494 hNodd c P1)) P C2
      (gamma0of Finset.univ (midImage494 hNodd c P1)) εu := by
  classical
  intro hMarg
  have hhit := hMarg c hc
  rw [hits_midImage494 hNodd hsub, gamma0of_univ_midImage494] at hhit
  have ha : (0 : ℝ) < (P1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP1ne
  have hNposN : 0 < N := by
    rcases hNodd with ⟨k, hk⟩; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposN
  have hfac : (P.card : ℝ) * (1 + εu) / (N : ℝ) < 1 :=
    (div_lt_one hNpos).mpr hcard
  have heq : (P1.card : ℝ) / (N : ℝ) * (1 + εu) * (P.card : ℝ) =
      (P1.card : ℝ) * ((P.card : ℝ) * (1 + εu) / (N : ℝ)) := by ring
  rw [heq] at hhit
  have hlt : (P1.card : ℝ) * ((P.card : ℝ) * (1 + εu) / (N : ℝ)) <
      (P1.card : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hfac ha
    simpa using hmul
  linarith [hhit, hlt]

/-- Density-`δ` packaging: any `P1 ⊆ P` with `|P1| ≥ δ|P|` gives a
model whose hit density at `c` is `≥ δ`, and MargUpper fails under
the same scale condition `|P|(1+εu) < N` (no largeness of `δ`
needed beyond `P1` nonempty: the point is `hits/|P| = |P1|/|P| ≫ γ0`
whenever `|P| ≪ N`). -/
theorem not_margUpper_midImage_density494 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {P P1 C2 : Finset (ZMod N)} {c : ZMod N} {εu δ : ℝ}
    (hsub : P1 ⊆ P) (hP1ne : P1.Nonempty) (hc : c ∈ C2)
    (hcard : (P.card : ℝ) * (1 + εu) < (N : ℝ))
    (hδ : δ * (P.card : ℝ) ≤ (P1.card : ℝ)) :
    δ * (P.card : ℝ) ≤ hits493 P (W0of (midImage494 hNodd c P1)) c ∧
      ¬ MargUpper493 (W0of (midImage494 hNodd c P1)) P C2
        (gamma0of Finset.univ (midImage494 hNodd c P1)) εu := by
  refine ⟨?_, not_margUpper_midImage494 hNodd hsub hP1ne hc hcard⟩
  rw [hits_midImage494 hNodd hsub]
  exact hδ

/-- **Full-piece model** (`P1 = P`, density `1`): `X0 = (c+P)/2`
itself is a Bohr piece at half scale; MargUpper fails at `c`
whenever `|P|(1+εu) < N`.  (At produced scale density `1` is
excluded by Meshalkin — see `.md` — but the implication
"density-`δ` piece with `δ > γ0(1+εu)` refutes MargUpper" is
unconditional; `δ = 1/2` suffices when `γ0(1+εu) < 1/2`.) -/
theorem not_margUpper_fullPiece494 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {P : Finset (ZMod N)} {c : ZMod N} {εu : ℝ}
    (hPne : P.Nonempty) (hcard : (P.card : ℝ) * (1 + εu) < (N : ℝ)) :
    ¬ MargUpper493 (W0of (midImage494 hNodd c P)) P {c}
      (gamma0of Finset.univ (midImage494 hNodd c P)) εu :=
  not_margUpper_midImage494 hNodd (Finset.Subset.refl P) hPne
    (Finset.mem_singleton_self c) hcard

/-- Numeric bridge: `γ0 < 1/4` and `0 ≤ εu ≤ 1` give
`γ0(1+εu) < 1/2`, so a density-`1/2` halved piece refutes MargUpper
(by `not_margUpper493_of_density494`).  At produced scale
`γ0 ≈ α ≪ 1/4`, so `δ = 1/2 ≫ γ0(1+εu)`. -/
theorem gamma0_mul_lt_half494 {γ0 εu : ℝ}
    (hγ0nn : 0 ≤ γ0) (hγ : γ0 < 1 / 4) (hε0 : 0 ≤ εu) (hε1 : εu ≤ 1) :
    γ0 * (1 + εu) < 1 / 2 := by
  have h1 : γ0 * (1 + εu) ≤ γ0 * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hγ0nn
  have h2 : γ0 * 2 < (1 / 4 : ℝ) * 2 := mul_lt_mul_of_pos_right hγ (by norm_num)
  linarith [h1, h2]

/-! ## §A2. RowCountGe493 ∀x is false in general -/

/-- Every `x ∈ X0` has `rowCount(x) ≥ 1` (the term `y = x`:
`x+x ∈ 2X0`).  So RowCountGe can only fail through
`γ0(1-εr)|X0| > rowCount(x)`. -/
theorem rowCount489_ge_one494 {N : ℕ} {X0 : Finset (ZMod N)} {x : ZMod N}
    (hx : x ∈ X0) :
    1 ≤ rowCount489 X0 (W0of X0) x := by
  unfold rowCount489
  apply Finset.card_pos.mpr
  refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

/-- One row below the threshold refutes `RowCountGe493`. -/
theorem not_rowCountGe493_of_lt494 {N : ℕ} {X0 W0 : Finset (ZMod N)}
    {γ0 εr : ℝ} {x : ZMod N} (hx : x ∈ X0)
    (hlt : (rowCount489 X0 W0 x : ℝ) < γ0 * (1 - εr) * (X0.card : ℝ)) :
    ¬ RowCountGe493 X0 W0 γ0 εr :=
  fun h => absurd (h x hx) (not_le.mpr hlt)

/-- **Isolated-row obstruction:** a row with `rowCount(x) = 1`
refutes RowCountGe493 as soon as `γ0(1-εr)|X0| > 1`.  (At produced
scale `γ0|X0| ≈ α²|B0| ≫ 1`; an isolated point far from an AP-free
cluster has row count `1` — see `.md`.) -/
theorem not_rowCountGe493_of_rowCount_eq_one494 {N : ℕ}
    {X0 : Finset (ZMod N)} {γ0 εr : ℝ} {x : ZMod N} (hx : x ∈ X0)
    (hrow : rowCount489 X0 (W0of X0) x = 1)
    (hgt : (1 : ℝ) < γ0 * (1 - εr) * (X0.card : ℝ)) :
    ¬ RowCountGe493 X0 (W0of X0) γ0 εr := by
  apply not_rowCountGe493_of_lt494 hx
  rw [hrow]; exact_mod_cast hgt

/-- Concrete pair in `ZMod 3`: `X0 = {0,1}`. -/
def pairZ3_494 : Finset (ZMod 3) := {0, 1}

theorem pairZ3_494_card494 : pairZ3_494.card = 2 := by
  have hne : (0 : ZMod 3) ≠ 1 := by decide
  simp [pairZ3_494, Finset.card_pair hne]

theorem pairZ3_494_W0of494 : W0of pairZ3_494 = {0, 2} := by
  ext w
  simp only [W0of, pairZ3_494, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨z, (rfl | rfl), hz⟩
    · left; rw [← hz]; simp
    · right; rw [← hz]; decide
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inr rfl, by decide⟩

theorem pairZ3_494_rowCount494 : rowCount489 pairZ3_494 (W0of pairZ3_494) 0 = 1 := by
  have hfilter : pairZ3_494.filter (fun y => (0 : ZMod 3) + y ∈ W0of pairZ3_494) =
      {0} := by
    rw [pairZ3_494_W0of494]
    ext y
    simp only [pairZ3_494, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl), h⟩
      · rfl
      · exfalso
        rcases h with h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
    · intro hy
      subst hy
      exact ⟨Or.inl rfl, Or.inl (by simp)⟩
  unfold rowCount489
  rw [hfilter]
  simp

theorem pairZ3_494_gamma0of494 :
    gamma0of Finset.univ pairZ3_494 = 2 / 3 := by
  have h1 : (W0of pairZ3_494).card = 2 := by
    rw [pairZ3_494_W0of494]
    have hne : (0 : ZMod 3) ≠ 2 := by decide
    simp [Finset.card_pair hne]
  have h2 : ((Finset.univ : Finset (ZMod 3)).card : ℝ) = 3 := by
    rw [Finset.card_univ, ZMod.card]
    norm_num
  unfold gamma0of
  rw [h1, h2]
  norm_num

/-- **Finite refutation of RowCountGe493:** `X0 = {0,1} ⊆ ZMod 3`,
`B = univ` (empty character family), `γ0 = 2/3`: row `0` has count
`1`, but the RowCountGe bound is `(4/3)(1-εr) > 1` for `εr < 1/4`.
So RowCountGe493 ∀x is not a formal consequence of the definitions;
at produced scale the analogous isolated row has
`γ0(1-εr)|X0| ≈ α²|B0| ≫ 1`. -/
theorem not_rowCountGe_pair494 {εr : ℝ} (hε : εr < 1 / 4) :
    ¬ RowCountGe493 pairZ3_494 (W0of pairZ3_494)
      (gamma0of Finset.univ pairZ3_494) εr := by
  apply not_rowCountGe493_of_rowCount_eq_one494 (x := (0 : ZMod 3))
  · simp [pairZ3_494]
  · exact pairZ3_494_rowCount494
  · rw [pairZ3_494_gamma0of494, pairZ3_494_card494]
    push_cast
    linarith [hε]

/-! ## §B1. Markov centres: most centres are good for MargUpper -/

/-- `Σ_{c∈C2} hits_P(c,W0) ≤ |P||W0|` (double counting; the swap step
of Sub538 `marg_implies_card_le493`, as a standalone bound). -/
theorem sum_hits493_le494 {N : ℕ} [NeZero N]
    {W0 P C2 : Finset (ZMod N)} :
    (∑ c ∈ C2, hits493 P W0 c) ≤ (P.card : ℝ) * (W0.card : ℝ) := by
  classical
  have hstep : ∀ c ∈ C2, hits493 P W0 c =
      ∑ t ∈ P, (if c + t ∈ W0 then (1 : ℝ) else 0) := by
    intro c _
    unfold hits493
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : c + t ∈ W0 <;> simp [h]
  have hswap : (∑ c ∈ C2, hits493 P W0 c) =
      ∑ t ∈ P, ((C2.filter (fun c => c + t ∈ W0)).card : ℝ) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : c + t ∈ W0 <;> simp [h]
  rw [hswap]
  calc (∑ t ∈ P, ((C2.filter (fun c => c + t ∈ W0)).card : ℝ))
      ≤ ∑ _t ∈ P, (W0.card : ℝ) :=
        Finset.sum_le_sum fun t _ => by
          exact_mod_cast Finset.card_le_card_of_injOn (fun c => c + t)
            (fun c hc => (Finset.mem_filter.mp hc).2)
            (fun a _ b _ hab => add_right_cancel hab)
    _ = (P.card : ℝ) * (W0.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Bad centres for the upper marg at threshold `γ0(1+εu)|P|`. -/
noncomputable def BadCentres494 {N : ℕ} (W0 P C2 : Finset (ZMod N))
    (γ0 εu : ℝ) : Finset (ZMod N) :=
  C2.filter (fun c => γ0 * (1 + εu) * (P.card : ℝ) < hits493 P W0 c)

/-- Good centres: the complement filter in `C2`. -/
noncomputable def GoodCentres494 {N : ℕ} (W0 P C2 : Finset (ZMod N))
    (γ0 εu : ℝ) : Finset (ZMod N) :=
  C2.filter (fun c => ¬γ0 * (1 + εu) * (P.card : ℝ) < hits493 P W0 c)

theorem mem_goodCentres494 {N : ℕ} {W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ}
    {c : ZMod N} :
    c ∈ GoodCentres494 W0 P C2 γ0 εu ↔
      c ∈ C2 ∧ hits493 P W0 c ≤ γ0 * (1 + εu) * (P.card : ℝ) := by
  simp [GoodCentres494, not_lt]

theorem mem_badCentres494 {N : ℕ} {W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ}
    {c : ZMod N} :
    c ∈ BadCentres494 W0 P C2 γ0 εu ↔
      c ∈ C2 ∧ γ0 * (1 + εu) * (P.card : ℝ) < hits493 P W0 c := by
  simp [BadCentres494]

theorem goodCentres_subset494 {N : ℕ} {W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ} :
    GoodCentres494 W0 P C2 γ0 εu ⊆ C2 :=
  Finset.filter_subset _ _

theorem badCentres_subset494 {N : ℕ} {W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ} :
    BadCentres494 W0 P C2 γ0 εu ⊆ C2 :=
  Finset.filter_subset _ _

/-- MargUpper holds on the good centres by construction. -/
theorem margUpper_goodCentres494 {N : ℕ} {W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ} :
    MargUpper493 W0 P (GoodCentres494 W0 P C2 γ0 εu) γ0 εu :=
  fun c hc => (mem_goodCentres494.mp hc).2

/-- Good + bad centres partition `C2`. -/
theorem good_add_bad_card494 {N : ℕ} {W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ} :
    (GoodCentres494 W0 P C2 γ0 εu).card +
      (BadCentres494 W0 P C2 γ0 εu).card = C2.card := by
  have h := Finset.card_filter_add_card_filter_not (s := C2)
    (p := fun c => ¬γ0 * (1 + εu) * (P.card : ℝ) < hits493 P W0 c)
  unfold GoodCentres494 BadCentres494
  simpa using h

/-- **Markov bound on bad centres:** `|Bad|·γ0(1+εu)|P| ≤ |P||W0|`. -/
theorem badCentres_card_mul_le494 {N : ℕ} [NeZero N]
    {W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ} :
    ((BadCentres494 W0 P C2 γ0 εu).card : ℝ) *
        (γ0 * (1 + εu) * (P.card : ℝ)) ≤
      (P.card : ℝ) * (W0.card : ℝ) := by
  classical
  calc ((BadCentres494 W0 P C2 γ0 εu).card : ℝ) *
          (γ0 * (1 + εu) * (P.card : ℝ))
      = ∑ _c ∈ BadCentres494 W0 P C2 γ0 εu,
          γ0 * (1 + εu) * (P.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ BadCentres494 W0 P C2 γ0 εu, hits493 P W0 c :=
        Finset.sum_le_sum fun c hc =>
          (mem_badCentres494.mp hc).2.le
    _ ≤ ∑ c ∈ C2, hits493 P W0 c :=
        Finset.sum_le_sum_of_subset_of_nonneg badCentres_subset494
          (fun c _ _ => hits493_nonneg494 c)
    _ ≤ (P.card : ℝ) * (W0.card : ℝ) := sum_hits493_le494

/-- **Most centres are good, quantified:** if `γ0 = |W0|/|B|` then
`|Bad| ≤ |B|/(1+εu)`, so the good fraction is
`≥ 1 - |B|/((1+εu)|C2|)` (small bad fraction when the centre region
`C2` is much larger than the carrier `B`, e.g. doubling ratio
`|C2|/|B| ≈ 2^{|Γ|}`). -/
theorem badCentres_card_le494 {N : ℕ} [NeZero N]
    {B W0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ} (hP : P.Nonempty)
    (hγ0eq : γ0 = (W0.card : ℝ) / (B.card : ℝ)) (hγ0 : 0 < γ0)
    (hB : B.Nonempty) (hεu : 0 ≤ εu) :
    ((BadCentres494 W0 P C2 γ0 εu).card : ℝ) ≤ (B.card : ℝ) / (1 + εu) := by
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB
  have hmul := badCentres_card_mul_le494 (W0 := W0) (P := P) (C2 := C2)
    (γ0 := γ0) (εu := εu)
  have hle : ((BadCentres494 W0 P C2 γ0 εu).card : ℝ) * (γ0 * (1 + εu)) ≤
      (W0.card : ℝ) := by
    by_contra hc
    push_neg at hc
    have hlt := mul_lt_mul_of_pos_right hc hPposR
    have e1 : ((BadCentres494 W0 P C2 γ0 εu).card : ℝ) *
        (γ0 * (1 + εu) * (P.card : ℝ)) =
        (((BadCentres494 W0 P C2 γ0 εu).card : ℝ) * (γ0 * (1 + εu))) *
          (P.card : ℝ) := by ring
    have e2 : (P.card : ℝ) * (W0.card : ℝ) = (W0.card : ℝ) * (P.card : ℝ) := by
      ring
    rw [e1, e2] at hmul
    linarith [hmul, hlt]
  have hγB : γ0 * (B.card : ℝ) = (W0.card : ℝ) := by
    rw [hγ0eq]; exact div_mul_cancel₀ _ hBposR.ne'
  have hprod : ((BadCentres494 W0 P C2 γ0 εu).card : ℝ) * (1 + εu) ≤
      (B.card : ℝ) := by
    by_contra hc
    push_neg at hc
    have hlt := mul_lt_mul_of_pos_left hc hγ0
    have e1 : γ0 * (((BadCentres494 W0 P C2 γ0 εu).card : ℝ) * (1 + εu)) =
        ((BadCentres494 W0 P C2 γ0 εu).card : ℝ) * (γ0 * (1 + εu)) := by ring
    rw [e1, hγB] at hlt
    linarith [hle, hlt]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + εu)]
  exact hprod

/-! ## §B2. Centre-kept rows (Markov on pairs) -/

/-- Number (real) of `y ∈ X0` with `x+y` a bad centre. -/
noncomputable def BadPairCard494 {N : ℕ} (X0 BadC : Finset (ZMod N))
    (x : ZMod N) : ℝ :=
  ((X0.filter (fun y => x + y ∈ BadC)).card : ℝ)

theorem badPairCard494_nonneg {N : ℕ} {X0 BadC : Finset (ZMod N)} (x : ZMod N) :
    0 ≤ BadPairCard494 X0 BadC x := by
  unfold BadPairCard494
  exact Nat.cast_nonneg _

/-- Kept rows for the centre-badness budget `θ`: at most `θ|X0|` of
the centres `x+y` (`y ∈ X0`) are bad. -/
noncomputable def KeptCentres494 {N : ℕ} (X0 BadC : Finset (ZMod N)) (θ : ℝ) :
    Finset (ZMod N) :=
  X0.filter (fun x => BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ))

theorem mem_keptCentres494 {N : ℕ} {X0 BadC : Finset (ZMod N)} {θ : ℝ}
    {x : ZMod N} :
    x ∈ KeptCentres494 X0 BadC θ ↔
      x ∈ X0 ∧ BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ) := by
  simp [KeptCentres494]

theorem badPairCard494_eq_sum494 {N : ℕ} {X0 BadC : Finset (ZMod N)}
    (x : ZMod N) :
    BadPairCard494 X0 BadC x =
      ∑ y ∈ X0, (if x + y ∈ BadC then (1 : ℝ) else 0) := by
  unfold BadPairCard494
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Total bad pairs `Σ_x #{y : x+y ∈ BadC} ≤ |X0||BadC|` (swap sums;
for fixed `y` the map `x ↦ x+y` is injective into `BadC`). -/
theorem sum_badPairCard494_le {N : ℕ} {X0 BadC : Finset (ZMod N)} :
    (∑ x ∈ X0, BadPairCard494 X0 BadC x) ≤
      (X0.card : ℝ) * (BadC.card : ℝ) := by
  classical
  have hstep : ∀ x ∈ X0, BadPairCard494 X0 BadC x =
      ∑ y ∈ X0, (if x + y ∈ BadC then (1 : ℝ) else 0) :=
    fun x _ => badPairCard494_eq_sum494 x
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  calc (∑ y ∈ X0, ∑ x ∈ X0, (if x + y ∈ BadC then (1 : ℝ) else 0))
      ≤ ∑ _y ∈ X0, (BadC.card : ℝ) :=
        Finset.sum_le_sum fun y _ => by
          have hinner : (∑ x ∈ X0, (if x + y ∈ BadC then (1 : ℝ) else 0)) =
              ((X0.filter (fun x => x + y ∈ BadC)).card : ℝ) := by
            rw [Finset.card_filter]
            push_cast
            apply Finset.sum_congr rfl
            intro x _
            by_cases h : x + y ∈ BadC <;> simp [h]
          rw [hinner]
          exact_mod_cast Finset.card_le_card_of_injOn (fun x => x + y)
            (fun x hx => (Finset.mem_filter.mp hx).2)
            (fun a _ b _ hab => add_right_cancel hab)
    _ = (X0.card : ℝ) * (BadC.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Kept-centre mass (Markov on pairs):**
`|KeptCentres494 X0 BadC θ| ≥ |X0| - |BadC|/θ` for `θ > 0`.
(Quantitative flag: with `|BadC| ≤ |B|/(1+εu)` and
`|X0| = γ0|B|` this lower bound is `|X0|(1 - 1/(θγ0(1+εu)))`,
vacuous when `θγ0(1+εu) ≤ 1` — see `one_sub_inv_le_zero494`.) -/
theorem keptCentres494_card_ge494 {N : ℕ} {X0 BadC : Finset (ZMod N)}
    {θ : ℝ} (hθ : 0 < θ) :
    (X0.card : ℝ) - (BadC.card : ℝ) / θ ≤
      ((KeptCentres494 X0 BadC θ).card : ℝ) := by
  classical
  by_cases hX0 : X0.Nonempty
  · have hX0posR : (0 : ℝ) < (X0.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hX0
    set BadX : Finset (ZMod N) :=
      X0.filter (fun x => ¬BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ)) with hBadXdef
    have hpart : (KeptCentres494 X0 BadC θ).card + BadX.card = X0.card := by
      have h := Finset.card_filter_add_card_filter_not (s := X0)
        (p := fun x => BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ))
      unfold KeptCentres494
      rw [← hBadXdef] at h
      exact h
    have hsumBad : (BadX.card : ℝ) * (θ * (X0.card : ℝ)) ≤
        (X0.card : ℝ) * (BadC.card : ℝ) := by
      calc (BadX.card : ℝ) * (θ * (X0.card : ℝ))
          = ∑ _x ∈ BadX, θ * (X0.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ BadX, BadPairCard494 X0 BadC x :=
            Finset.sum_le_sum fun x hx =>
              (not_le.mp (Finset.mem_filter.mp hx).2).le
        _ ≤ ∑ x ∈ X0, BadPairCard494 X0 BadC x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => badPairCard494_nonneg x)
        _ ≤ (X0.card : ℝ) * (BadC.card : ℝ) := sum_badPairCard494_le
    have hBadXle : (BadX.card : ℝ) * θ ≤ (BadC.card : ℝ) := by
      by_contra hc
      push_neg at hc
      have hlt := mul_lt_mul_of_pos_right hc hX0posR
      have e1 : (BadX.card : ℝ) * (θ * (X0.card : ℝ)) =
          ((BadX.card : ℝ) * θ) * (X0.card : ℝ) := by ring
      have e2 : (X0.card : ℝ) * (BadC.card : ℝ) =
          (BadC.card : ℝ) * (X0.card : ℝ) := by ring
      rw [e1, e2] at hsumBad
      linarith [hsumBad, hlt]
    have hBadXcard : (BadX.card : ℝ) ≤ (BadC.card : ℝ) / θ := by
      rw [le_div_iff₀ hθ]
      exact hBadXle
    have hpartR : ((KeptCentres494 X0 BadC θ).card : ℝ) + (BadX.card : ℝ) =
        (X0.card : ℝ) := by exact_mod_cast hpart
    linarith [hpartR, hBadXcard]
  · have hX0empty : X0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX0
    have hKeptempty : KeptCentres494 X0 BadC θ = ∅ := by
      unfold KeptCentres494
      rw [hX0empty]
      simp
    rw [hKeptempty, hX0empty]
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
    have hnn : (0 : ℝ) ≤ (BadC.card : ℝ) / θ :=
      div_nonneg (Nat.cast_nonneg _) hθ.le
    linarith [hnn]

/-- Vacuity numeric: if `θγ0(1+εu) ≤ 1` then
`1 - 1/(θγ0(1+εu)) ≤ 0`: the Markov kept fraction
`1 - 1/(θγ0(1+εu))` (from `|BadC| ≤ |B|/(1+εu)`, `|X0| = γ0|B|`)
guarantees nothing.  A useful centre-kept set with corr error
`θ/γ0` small needs extra (second-moment/defect) input. -/
theorem one_sub_inv_le_zero494 {θ γ0 εu : ℝ}
    (hθ : 0 < θ) (hγ0 : 0 < γ0) (hεu : 0 ≤ εu)
    (h : θ * γ0 * (1 + εu) ≤ 1) :
    1 - 1 / (θ * γ0 * (1 + εu)) ≤ 0 := by
  have hpos : (0 : ℝ) < θ * γ0 * (1 + εu) := by
    have h1 : (0 : ℝ) < 1 + εu := by linarith
    positivity
  have hle : (1 : ℝ) ≤ 1 / (θ * γ0 * (1 + εu)) := by
    rw [one_div, one_le_inv₀ hpos]
    exact h
  linarith [hle]

/-! ## §B3. Averaged corr on kept rows, and kept RowCountGe -/

/-- RowCountGe restricted to a kept set `K` (the `RowCountGe493`
bound for `x ∈ K` only). -/
def RowCountGeOn494 {N : ℕ} (X0 W0 K : Finset (ZMod N)) (γ0 εr : ℝ) : Prop :=
  ∀ x ∈ K, γ0 * (1 - εr) * (X0.card : ℝ) ≤ (rowCount489 X0 W0 x : ℝ)

/-- Rows `x` whose non-good centres are bad centres: the
`{y ∈ X0 : x+y ∉ GoodC}` filter is contained in the bad-pair filter
(whenever `x+y ∈ C2` and `C2 = GoodC ∪ BadC`). -/
theorem card_notGood_le_badPair494 {N : ℕ} {X0 C2 GoodC BadC : Finset (ZMod N)}
    {x : ZMod N}
    (hpart : ∀ c ∈ C2, c ∈ GoodC ∨ c ∈ BadC)
    (hcov : ∀ y ∈ X0, x + y ∈ C2) :
    ((X0.filter (fun y => x + y ∉ GoodC)).card : ℝ) ≤
      BadPairCard494 X0 BadC x := by
  unfold BadPairCard494
  exact_mod_cast Finset.card_le_card fun y hy => by
    have hyX0 : y ∈ X0 := (Finset.mem_filter.mp hy).1
    have hng : x + y ∉ GoodC := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨hyX0, ?_⟩
    exact (hpart (x + y) (hcov y hyX0)).resolve_left hng

/-- Indicator sum against a constant: `Σ_y (if p y then a else 0) =
(#{y : p y})·a`. -/
theorem sum_indicator_mul494 {ι : Type*} {s : Finset ι} {p : ι → Prop}
    [DecidablePred p] (a : ℝ) :
    (∑ y ∈ s, (if p y then a else 0)) =
      ((s.filter p).card : ℝ) * a := by
  classical
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : p y <;> simp [h]

/-- **Averaged upper row bound from MargUpper on good centres:**
for a row `x` with at most `θ|X0|` bad-pair centres,
`Σ_{t∈P} rowCount(x+t) ≤ |X0|·γ0(1+εu)|P| + θ|X0||P|`
(good centres contribute `γ0(1+εu)|P|` each, bad centres the
trivial `|P|` each). -/
theorem sum_rowCount_le_of_margUpperAvg494 {N : ℕ}
    {X0 W0 P C2 GoodC BadC : Finset (ZMod N)} {γ0 εu θ : ℝ}
    (hγbound : 0 ≤ γ0 * (1 + εu) * (P.card : ℝ))
    (hMargUp : MargUpper493 W0 P GoodC γ0 εu)
    (hpart : ∀ c ∈ C2, c ∈ GoodC ∨ c ∈ BadC)
    {x : ZMod N} (hcov : ∀ y ∈ X0, x + y ∈ C2)
    (hbad : BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ)) :
    (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) ≤
      (X0.card : ℝ) * (γ0 * (1 + εu) * (P.card : ℝ)) +
        θ * (X0.card : ℝ) * (P.card : ℝ) := by
  classical
  rw [sum_rowCount_translate_eq493]
  have hterm : ∀ y ∈ X0, hits493 P W0 (x + y) ≤
      γ0 * (1 + εu) * (P.card : ℝ) +
        (if x + y ∈ BadC then (P.card : ℝ) else 0) := by
    intro y hy
    by_cases hg : x + y ∈ GoodC
    · have h1 := hMargUp (x + y) hg
      have h2 : (0 : ℝ) ≤ (if x + y ∈ BadC then (P.card : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith [h1, h2]
    · have hb : x + y ∈ BadC :=
        (hpart (x + y) (hcov y hy)).resolve_left hg
      rw [if_pos hb]
      have hle := hits493_le_card494 (P := P) (W0 := W0) (x + y)
      linarith [hle, hγbound]
  have hind : (∑ y ∈ X0, (if x + y ∈ BadC then (P.card : ℝ) else 0)) =
      BadPairCard494 X0 BadC x * (P.card : ℝ) := by
    have h := sum_indicator_mul494 (s := X0)
      (p := fun y => x + y ∈ BadC) (P.card : ℝ)
    unfold BadPairCard494
    exact h
  calc (∑ y ∈ X0, hits493 P W0 (x + y))
      ≤ ∑ y ∈ X0, (γ0 * (1 + εu) * (P.card : ℝ) +
          (if x + y ∈ BadC then (P.card : ℝ) else 0)) :=
        Finset.sum_le_sum hterm
    _ = (X0.card : ℝ) * (γ0 * (1 + εu) * (P.card : ℝ)) +
          BadPairCard494 X0 BadC x * (P.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hind]
    _ ≤ (X0.card : ℝ) * (γ0 * (1 + εu) * (P.card : ℝ)) +
          θ * (X0.card : ℝ) * (P.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg (P.card))
        linarith [hmul]

/-- **Averaged corr on kept rows** (`corr_of_margUpperAvg494`):
MargUpper on good centres + RowCountGe on kept rows `K` + bad-pair
fraction `≤ θ` on `K` give the Dens489 corr inequality for `x ∈ K`
with error `εu + εr + θ/γ0`:
`Σ_{t∈P} rowCount(x+t) ≤ |P|(rowCount(x) + (εu+εr+θ/γ0)γ0|X0|)`.
(Compare Sub538 `corr_of_margUpper493`: error `εu+εr` when every
centre `x+y` is good, i.e. `θ = 0`.) -/
theorem corr_of_margUpperAvg494 {N : ℕ}
    {X0 W0 P C2 GoodC BadC K : Finset (ZMod N)} {γ0 εu εr θ : ℝ}
    (hγ0 : 0 < γ0) (hεu : 0 ≤ εu)
    (hMargUp : MargUpper493 W0 P GoodC γ0 εu)
    (hpart : ∀ c ∈ C2, c ∈ GoodC ∨ c ∈ BadC)
    (hcov : ∀ x ∈ K, ∀ y ∈ X0, x + y ∈ C2)
    (hbad : ∀ x ∈ K, BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ))
    (hRowGe : RowCountGeOn494 X0 W0 K γ0 εr) :
    ∀ x ∈ K, (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) ≤
      (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
        (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ)) := by
  intro x hxK
  have hγbound : 0 ≤ γ0 * (1 + εu) * (P.card : ℝ) :=
    mul_nonneg (mul_nonneg hγ0.le (by linarith)) (Nat.cast_nonneg _)
  have hsum := sum_rowCount_le_of_margUpperAvg494 hγbound hMargUp hpart
    (hcov x hxK) (hbad x hxK)
  have hrow : γ0 * (1 - εr) * (X0.card : ℝ) ≤ (rowCount489 X0 W0 x : ℝ) :=
    hRowGe x hxK
  calc (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ))
      ≤ (X0.card : ℝ) * (γ0 * (1 + εu) * (P.card : ℝ)) +
          θ * (X0.card : ℝ) * (P.card : ℝ) := hsum
    _ ≤ (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
          (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ)) := by
        have hinner : γ0 * (1 - εr) * (X0.card : ℝ) +
            (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ) ≤
            (rowCount489 X0 W0 x : ℝ) +
              (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ) := by linarith [hrow]
        have hge : (P.card : ℝ) *
            (γ0 * (1 - εr) * (X0.card : ℝ) +
              (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ)) ≤
            (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
              (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
        have heq : (P.card : ℝ) *
            (γ0 * (1 - εr) * (X0.card : ℝ) +
              (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ)) =
            (X0.card : ℝ) * (γ0 * (1 + εu) * (P.card : ℝ)) +
              θ * (X0.card : ℝ) * (P.card : ℝ) := by
          field_simp [hγ0.ne']
          ring
        rwa [heq] at hge

/-- Instantiation at the Markov good/bad centres:
corr holds on `KeptCentres494 X0 BadCentres494 θ` provided
RowCountGe holds there and kept centres land in `C2`. -/
theorem corr_on_keptCentres494 {N : ℕ}
    {X0 W0 P C2 : Finset (ZMod N)} {γ0 εu εr θ : ℝ}
    (hγ0 : 0 < γ0) (hεu : 0 ≤ εu)
    (hcov : ∀ x ∈ KeptCentres494 X0 (BadCentres494 W0 P C2 γ0 εu) θ,
      ∀ y ∈ X0, x + y ∈ C2)
    (hRowGe : RowCountGeOn494 X0 W0
      (KeptCentres494 X0 (BadCentres494 W0 P C2 γ0 εu) θ) γ0 εr) :
    ∀ x ∈ KeptCentres494 X0 (BadCentres494 W0 P C2 γ0 εu) θ,
      (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) ≤
        (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
          (εu + εr + θ / γ0) * γ0 * (X0.card : ℝ)) := by
  classical
  refine corr_of_margUpperAvg494
    (GoodC := GoodCentres494 W0 P C2 γ0 εu)
    (BadC := BadCentres494 W0 P C2 γ0 εu)
    (K := KeptCentres494 X0 (BadCentres494 W0 P C2 γ0 εu) θ)
    hγ0 hεu margUpper_goodCentres494 ?_ hcov ?_ hRowGe
  · intro c hc
    by_cases h : γ0 * (1 + εu) * (P.card : ℝ) < hits493 P W0 c
    · exact Or.inr (mem_badCentres494.mpr ⟨hc, h⟩)
    · exact Or.inl (mem_goodCentres494.mpr ⟨hc, not_lt.mp h⟩)
  · intro x hx
    exact (mem_keptCentres494.mp hx).2

/-- **Averaged lower row bound from MargLower on good centres:**
for a row `x` with at most `θ|X0|` bad-pair centres,
`|P|·γ0(1-εl-θ)|X0| ≤ Σ_{t∈P} rowCount(x+t)`
(good centres contribute `≥ γ0(1-εl)|P|` each; bad centres are
dropped). -/
theorem sum_rowCount_ge_of_margLowerAvg494 {N : ℕ}
    {X0 W0 P C2 GoodC BadC : Finset (ZMod N)} {γ0 εl θ : ℝ}
    (hγ0nn : 0 ≤ γ0) (hεl0 : 0 ≤ εl) (hεl1 : εl ≤ 1) (hθ0 : 0 ≤ θ)
    (hMargLow : ∀ c ∈ GoodC,
      γ0 * (1 - εl) * (P.card : ℝ) ≤ hits493 P W0 c)
    (hpart : ∀ c ∈ C2, c ∈ GoodC ∨ c ∈ BadC)
    {x : ZMod N} (hcov : ∀ y ∈ X0, x + y ∈ C2)
    (hbad : BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ)) :
    (P.card : ℝ) * (γ0 * (1 - εl - θ) * (X0.card : ℝ)) ≤
      ∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ) := by
  classical
  rw [sum_rowCount_translate_eq493]
  have hAnn : 0 ≤ γ0 * (1 - εl) * (P.card : ℝ) :=
    mul_nonneg (mul_nonneg hγ0nn (by linarith)) (Nat.cast_nonneg _)
  have hterm : ∀ y ∈ X0,
      (if x + y ∈ GoodC then γ0 * (1 - εl) * (P.card : ℝ) else 0) ≤
        hits493 P W0 (x + y) := by
    intro y hy
    by_cases hg : x + y ∈ GoodC
    · rw [if_pos hg]; exact hMargLow (x + y) hg
    · rw [if_neg hg]; exact hits493_nonneg494 _
  have hsumge : (∑ y ∈ X0,
        (if x + y ∈ GoodC then γ0 * (1 - εl) * (P.card : ℝ) else 0)) ≤
      ∑ y ∈ X0, hits493 P W0 (x + y) :=
    Finset.sum_le_sum hterm
  have hsumInd : (∑ y ∈ X0,
        (if x + y ∈ GoodC then γ0 * (1 - εl) * (P.card : ℝ) else 0)) =
      ((X0.filter (fun y => x + y ∈ GoodC)).card : ℝ) *
        (γ0 * (1 - εl) * (P.card : ℝ)) :=
    sum_indicator_mul494 _
  have hpartCard : (X0.filter (fun y => x + y ∈ GoodC)).card +
      (X0.filter (fun y => x + y ∉ GoodC)).card = X0.card :=
    Finset.card_filter_add_card_filter_not (s := X0)
      (p := fun y => x + y ∈ GoodC)
  have hnotle : ((X0.filter (fun y => x + y ∉ GoodC)).card : ℝ) ≤
      θ * (X0.card : ℝ) :=
    le_trans (card_notGood_le_badPair494 hpart hcov) hbad
  have hgoodCard : (X0.card : ℝ) - θ * (X0.card : ℝ) ≤
      ((X0.filter (fun y => x + y ∈ GoodC)).card : ℝ) := by
    have hpartR : ((X0.filter (fun y => x + y ∈ GoodC)).card : ℝ) +
        ((X0.filter (fun y => x + y ∉ GoodC)).card : ℝ) = (X0.card : ℝ) := by
      exact_mod_cast hpartCard
    linarith [hpartR, hnotle]
  have hprod : ((X0.card : ℝ) - θ * (X0.card : ℝ)) *
        (γ0 * (1 - εl) * (P.card : ℝ)) ≤
      ((X0.filter (fun y => x + y ∈ GoodC)).card : ℝ) *
        (γ0 * (1 - εl) * (P.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hgoodCard hAnn
  have hkey : (P.card : ℝ) * (γ0 * (1 - εl - θ) * (X0.card : ℝ)) ≤
      ((X0.card : ℝ) - θ * (X0.card : ℝ)) *
        (γ0 * (1 - εl) * (P.card : ℝ)) := by
    have hnn : (0 : ℝ) ≤ γ0 * (X0.card : ℝ) * (P.card : ℝ) * θ * εl :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ0nn
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hθ0) hεl0
    have e : ((X0.card : ℝ) - θ * (X0.card : ℝ)) *
          (γ0 * (1 - εl) * (P.card : ℝ)) =
        (P.card : ℝ) * (γ0 * (1 - εl - θ) * (X0.card : ℝ)) +
          γ0 * (X0.card : ℝ) * (P.card : ℝ) * θ * εl := by ring
    rw [e]
    linarith [hnn]
  calc (P.card : ℝ) * (γ0 * (1 - εl - θ) * (X0.card : ℝ))
      ≤ ((X0.filter (fun y => x + y ∈ GoodC)).card : ℝ) *
          (γ0 * (1 - εl) * (P.card : ℝ)) := le_trans hkey hprod
    _ = ∑ y ∈ X0,
          (if x + y ∈ GoodC then γ0 * (1 - εl) * (P.card : ℝ) else 0) :=
        hsumInd.symm
    _ ≤ ∑ y ∈ X0, hits493 P W0 (x + y) := hsumge

/-- **Kept RowCountGe from MargLowerAvg + corr on kept rows:**
if MargLower holds on good centres, kept rows have bad-pair
fraction `≤ θ`, and corr (error `εc`) holds on kept rows, then
`rowCount(x) ≥ γ0(1-εl-θ-εc)|X0|` for kept `x`
(the kept-set form of Sub538 `rowCount_ge_of_dens489493`).
Note the direction: corr here is an assumption; combined with
`corr_of_margUpperAvg494` it shows corr-on-kept and
RowCountGe-on-kept are equivalent up to `εl+θ+εc` vs `εu+εr+θ/γ0`
given the two-sided marg bounds on good centres. -/
theorem rowCountGeOn_kept_of_margLowerAvg_corr494 {N : ℕ}
    {X0 W0 P C2 GoodC BadC K : Finset (ZMod N)} {γ0 εl θ εc : ℝ}
    (hP : P.Nonempty) (hγ0nn : 0 ≤ γ0) (hεl0 : 0 ≤ εl) (hεl1 : εl ≤ 1)
    (hθ0 : 0 ≤ θ)
    (hMargLow : ∀ c ∈ GoodC,
      γ0 * (1 - εl) * (P.card : ℝ) ≤ hits493 P W0 c)
    (hpart : ∀ c ∈ C2, c ∈ GoodC ∨ c ∈ BadC)
    (hcov : ∀ x ∈ K, ∀ y ∈ X0, x + y ∈ C2)
    (hbad : ∀ x ∈ K, BadPairCard494 X0 BadC x ≤ θ * (X0.card : ℝ))
    (hcorr : ∀ x ∈ K, (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) ≤
      (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
        εc * γ0 * (X0.card : ℝ))) :
    RowCountGeOn494 X0 W0 K γ0 (εl + θ + εc) := by
  intro x hxK
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have hlow := sum_rowCount_ge_of_margLowerAvg494 hγ0nn hεl0 hεl1 hθ0
    hMargLow hpart (hcov x hxK) (hbad x hxK)
  have hup := hcorr x hxK
  have hcomb : (P.card : ℝ) * (γ0 * (1 - εl - θ) * (X0.card : ℝ)) ≤
      (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
        εc * γ0 * (X0.card : ℝ)) :=
    le_trans hlow hup
  have hcan : γ0 * (1 - εl - θ) * (X0.card : ℝ) ≤
      (rowCount489 X0 W0 x : ℝ) + εc * γ0 * (X0.card : ℝ) :=
    (mul_le_mul_iff_right₀ hPposR).mp hcomb
  have e : γ0 * (1 - (εl + θ + εc)) * (X0.card : ℝ) =
      γ0 * (1 - εl - θ) * (X0.card : ℝ) - εc * γ0 * (X0.card : ℝ) := by ring
  rw [e]
  linarith [hcan]

/-- **Bridge to Sub529 kept set:** RowCountGeOn at
`εr = 1/(9216k²)` on `K ⊆ X0` implies `K ⊆ kept491`
(`rowMean ≥ 1 - 1/(9216k²)`), so the kept RowCountGe form feeds
the Sub494_dom / Sub537 kept-mass interfaces directly. -/
theorem subset_kept491_of_rowCountGeOn494 {k N : ℕ} [NeZero N]
    {X0 K : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (hKsub : K ⊆ X0)
    (hRow : RowCountGeOn494 X0 (W0of X0) K γ0 (1 / (9216 * (k : ℝ) ^ 2))) :
    K ⊆ kept491 (k := k) X0 (W0of X0) γ0 := by
  intro x hxK
  have hcardR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  unfold kept491
  refine Finset.mem_filter.mpr ⟨hKsub hxK, ?_⟩
  unfold rowMeanZ491
  rw [le_div_iff₀ (mul_pos hcardR hγ0)]
  have h := hRow x hxK
  have e : (1 - 1 / (9216 * (k : ℝ) ^ 2)) * ((X0.card : ℝ) * γ0) =
      γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) := by ring
  rw [e]
  exact h

#print axioms not_margUpper_midImage494
#print axioms not_margUpper_fullPiece494
#print axioms not_rowCountGe_pair494
#print axioms badCentres_card_le494
#print axioms keptCentres494_card_ge494
#print axioms corr_of_margUpperAvg494
#print axioms corr_on_keptCentres494
#print axioms rowCountGeOn_kept_of_margLowerAvg_corr494
#print axioms subset_kept491_of_rowCountGeOn494

end
end Erdos787Analytic.Sub542Marg
