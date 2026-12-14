import Erdos787Analytic.Sub470Final
import Erdos787Analytic.Sub466Dichotomy
import Erdos787Analytic.Sub453Coset

/-!
# Sub471 — in-span coset claim: FALSE as stated; corrected centred version

Scratch only: `C:\Temp\opencode\sub471_coset.lean`.
Namespace `Erdos787Analytic.Sub473Coset`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub471_coset.lean`.

## Exact statements audited (tree)

* Sub470Final §8 `Sub470Dichotomy.InSumLargeImpliesCoset464`
  (`Sub470Final.lean:1040-1042`, = Sub466Dichotomy same def `:819-821`):
  `epss/2 < ‖inSum448 γ W X' T‖ → CosetGain464 γ ρ W γd` (gain existential).
* Sub470Final §9 `Sub470Dichotomy.InSpanCoset464` (`:1302-1306`):
  `∀ χ∈spanΓ∖{0}, ∀τin, 0<τin≤1/4 → τin≤‖rel_Wχ‖ →
   min(gain0*2,1/16)≤τin² → CosetGain464b γ ρ W γd gain0`, consumed by
  `dichotomy464b` (`:1334-1368`) at `gain0=min(Δ²αXδB,1/16)/2≤1/32`.
  Neither def links `γd` to `|W|/|B|`; `dichotomy464b` does not either.

## Verdict (proved below, no `sorry`)

Both are **false as stated**, even after fixing the intended
`γd=|W|/|B|`:

1. **`InSpanCoset464`**: take `W=B=Bohr(Γ,ρ)`, intended `γd=1`,
   `χ=γ_i≠0∈spanΓ`, `τin=1/4`, `0≤ρ≤3/4`.  Then `‖rel_B γ_i‖≥1-ρ≥1/4`
   (Sub453 `one_sub_le_norm_relCoeff_gamma452`), so for every
   `0<gain0≤1/32` the antecedent holds, but
   `dens127 W (cosetBohr γ ρ c) c≤1<1+gain0` for all `c`
   (`dens127_le_one471`).  Hence `¬InSpanCoset464` (§2).
   The flaw: `‖rel_Wχ‖` large for `χ=γ_i` is a property of `W⊆Bohr`,
   not a coset fluctuation — it is already present for the
   coset-uniform set `W=B` (centred quantity `rel_W-rel_B` is `0`).
2. **`InSumLargeImpliesCoset464`**: with `γd=1` the conclusion
   `CosetGain464` is impossible for *every* `W` (`dens≤1<1+gain`), so
   the def (which leaves `γd` free) is false whenever its premise
   holds.  Premise is realised at `W=X'=T={0}` (`inSum` norm `≥1`,
   §3; intended `γd=1` iff `B={0}`, realised e.g. `ZMod 2`,
   `Γ={nontrivial char}`, `ρ=1/2` — Pythonchecked, concrete
   instantiation not formalised here, flagged in §3).
   Same for Sub466's copy.

Secondary defect (Python, §C of report): `CosetGain464b` measures
`dens127 W piece c = density in coset through 2c`, not through `c`
(piece `=(c+H)∩Bohr(ρ/2)`, then translated by `c` again).  On
`ZMod 8`, `γ=[χ₁]`, `ρ=0.9`, `W={1}`: centred diff
`|rel_Wχ₁-rel_Bχ₁|=0.71`, max fibre density `1` vs `γd=1/3`, but
max `dens127`-piece `=0` (only `c=0∈Bohr(ρ/2)`, `2c=0∉W`).  So even a
centred single-`χ` claim in the *original piece form* fails; the
corrected conclusion below uses plain coset (fibre) density.

## Corrected version (§5–§6)

Centre by `B`, not by the constant `α_B`: with
`E := Σ_{χ∈spanΓ∖{0}}‖rel_Wχ-rel_Bχ‖²` (`centredEnergy471`),
`γd=|W|/|B|`, `α_B=|B|/|G|`, `W⊆B`:

  `∃c∈B, γd·(1+α_B·E) ≤ cosetDens471 γ W c`
  (density of `W` in the `coordKer`-coset/fibre through `c`; rank +0,
  no radius shrink needed for the fibre statement).

The max-fibre step (`Σd=|W|`, `Σd²≤max·Σd`) and the single-`χ`
corollary (gain `α_B·τ_diff²` for `τ_diff≤‖rel_Wχ-rel_Bχ‖`, no
`|spanΓ|` loss) are **proved** in §6 modulo exactly one named
hypothesis `ParsevalCentred471` (§5): the quotient-Parseval identity
`Σ_{c∈B}(d_c-γd)² = |B|·γd²·α_B·E`.  This identity is *not* proved
here; it is the standard `fourier_parseval` on `G⧸coordKerγ` for the
centred fibre-density function plus the pullback bijection
`AddChar(G⧸H)≃spanΓ` already used inside Sub314
`spanSum_eq_chiSq_add_one268` — isolated, not hidden.  In-tree
Jensen (`norm_fourierCoeff_sq_le_condMeanSq264`, upper direction) is
the wrong direction for this; Sub470 `fluctuation_parseval464`
(centred by constant `α_B`) likewise measures `rel_W`, not
`rel_W-rel_B`, and is large already for `W=B`.

Affordability: the only loss is `α_B≥exp(-C)` under
`log α_B⁻¹≤C` (`exp_neg_le471`); with the tree ledger
`log α⁻¹≤4000H` (Sub447 `log_alpha_inv_le442`) this is
`exp(-O(H))`, inside the allowed `exp(-O(k^5H))`.  A `|spanΓ|` loss
would *not* be justified: only `|spanΓ|≤|G|` is available in general
(`span_card_le471`; equality `|spanΓ|·|coordKer|=|G|` is Sub314's
internal pullback count), and rank `r≤11000H` (Sub450, a sampler/depth
parameter) does not bound `log|G|`.  The corrected proof needs no
`|spanΓ|` bound.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub449OutSpan

namespace Erdos787Analytic.Sub473Coset

set_option maxHeartbeats 800000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. `dens127 ≤ 1`: no gain at `γd ≥ 1` is ever possible -/

/-- `dens127 W B c = |W ∩ (c+B)|/|B| ≤ 1` for all finsets (empty `B`
gives `0` by Lean division). -/
theorem dens127_le_one471 (W B : Finset G) (c : G) : dens127 W B c ≤ 1 := by
  unfold dens127 d127
  by_cases hB : B.card = 0
  · simp [hB]
  · have hBpos : (0 : ℝ) < (B.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hB
    have hle : (W ∩ B.image (fun b => c + b)).card ≤ B.card :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_image_le
    rw [div_le_one hBpos]
    exact_mod_cast hle

/-- `CosetGain464b` (Sub470 §9) is impossible at `γd ≥ 1`, `gain0 > 0`. -/
theorem not_cosetGain464b471 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (W : Finset G) {γd gain0 : ℝ} (hγd : 1 ≤ γd) (hgain : 0 < gain0) :
    ¬ Erdos787Analytic.Sub470Dichotomy.CosetGain464b γ (ρ := ρ) W γd gain0 := by
  rintro ⟨c, hc⟩
  have hle := dens127_le_one471 W
    (Erdos787Analytic.Sub470Dichotomy.cosetBohr464 γ ρ c) c
  have h1 : (1 : ℝ) * (1 + gain0) ≤ γd * (1 + gain0) :=
    mul_le_mul_of_nonneg_right hγd (by linarith)
  linarith

/-- `CosetGain464` (Sub470 §8) is impossible at `γd ≥ 1` (any `W`). -/
theorem not_cosetGain464_470471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (W : Finset G) {γd : ℝ} (hγd : 1 ≤ γd) :
    ¬ Erdos787Analytic.Sub470Dichotomy.CosetGain464 γ ρ W γd := by
  rintro ⟨c, gain, hgain, hc⟩
  have hle := dens127_le_one471 W
    (Erdos787Analytic.Sub470Dichotomy.cosetBohr464 γ ρ c) c
  have h1 : (1 : ℝ) * (1 + gain) ≤ γd * (1 + gain) :=
    mul_le_mul_of_nonneg_right hγd (by linarith)
  linarith

/-- `CosetGain464` (Sub466 §8 copy) is impossible at `γd ≥ 1`. -/
theorem not_cosetGain464_466471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (W : Finset G) {γd : ℝ} (hγd : 1 ≤ γd) :
    ¬ Erdos787Analytic.Sub466Dichotomy.CosetGain464 γ ρ W γd := by
  rintro ⟨c, gain, hgain, hc⟩
  have hle := dens127_le_one471 W
    (Erdos787Analytic.Sub466Dichotomy.cosetBohr464 γ ρ c) c
  have h1 : (1 : ℝ) * (1 + gain) ≤ γd * (1 + gain) :=
    mul_le_mul_of_nonneg_right hγd (by linarith)
  linarith

/-! ## §2. Counterexample to `InSpanCoset464`: `W = B` -/

/-- For `W = B = Bohr(Γ,ρ)`, `‖rel_B (γ i)‖ ≥ 1-ρ` (Sub453). -/
theorem rel_B_gamma_ge471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (i : Fin r)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 / 4) :
    (1 : ℝ) / 4 ≤ ‖relCoeff264 (bohrSet (Finset.univ.image γ) ρ) (γ i)‖ := by
  have hB : (bohrSet (Finset.univ.image γ) ρ).Nonempty :=
    ⟨0, zero_mem_bohrSet hρ0⟩
  have h1 := Erdos787Analytic.Sub453Coset.one_sub_le_norm_relCoeff_gamma452
    hB (Finset.Subset.refl _) i
  linarith

/-- **Counterexample:** `InSpanCoset464 γ B γd gain0` is false for
`W=B`, every `γd≥1` (in particular the intended `γd=|W|/|B|=1`),
every `0<gain0≤1/32` (in particular `dichotomy464b`'s
`gain0=min(Δ²αXδB,1/16)/2`), provided some `γ i≠0` and `ρ≤3/4`. -/
theorem not_inSpanCoset464471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (i : Fin r)
    (hγi : γ i ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 / 4)
    {γd gain0 : ℝ} (hγd : 1 ≤ γd) (hgain : 0 < gain0) (hgain32 : gain0 ≤ 1 / 32) :
    ¬ Erdos787Analytic.Sub470Dichotomy.InSpanCoset464 γ (ρ := ρ)
      (bohrSet (Finset.univ.image γ) ρ) γd gain0 := by
  intro hInSpan
  have hmin : min (gain0 * 2) (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 := by
    calc min (gain0 * 2) (1 / 16 : ℝ) ≤ gain0 * 2 := min_le_left _ _
      _ ≤ 1 / 16 := by linarith
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num
  have hcos := hInSpan (χ := γ i) (τin := (1 / 4 : ℝ))
    (Erdos787Analytic.Sub453Coset.gamma_mem_spanChars452 γ i) hγi
    (by norm_num) le_rfl (rel_B_gamma_ge471 γ i hρ0 hρ) hmin
  exact not_cosetGain464b471 γ _ hγd hgain hcos

/-- Intended-density form: `γd = |B|/|B| = 1`. -/
theorem not_inSpanCoset464_intended471 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (i : Fin r) (hγi : γ i ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 / 4)
    {gain0 : ℝ} (hgain : 0 < gain0) (hgain32 : gain0 ≤ 1 / 32) :
    ¬ Erdos787Analytic.Sub470Dichotomy.InSpanCoset464 γ (ρ := ρ)
      (bohrSet (Finset.univ.image γ) ρ) 1 gain0 :=
  not_inSpanCoset464471 γ i hγi hρ0 hρ le_rfl hgain hgain32

/-! ## §3. Counterexample to `InSumLargeImpliesCoset464` at `γd=1`

Premise at `W=X'=T={0}`: every `relCoeff264 {0} χ = 1`, so
`inSum448 = Σ_{span∖{0}} 1` has norm `|span∖{0}| ≥ 1`.
Conclusion at `γd=1` is impossible by §1 for every `W`.
Intended `γd=|W|/|B|=1` iff `B={0}` (e.g. `ZMod 2` nontrivial char,
`ρ=1/2`, Pythonchecked; the concrete `ZMod 2` instantiation of
`bohrSet={0}` is **not** formalised in this file — the theorems
below are stated at the free parameter `γd=1` exactly as the tree
defs leave it, plus the `B={0}` corollary). -/

theorem relCoeff_singleton471 (χ : AddChar G ℂ) :
    relCoeff264 ({0} : Finset G) χ = 1 := by
  rw [relCoeff264_apply442 ⟨0, by simp⟩ χ]
  simp [χ.map_zero_eq_one]

/-- `‖inSum448 γ {0} {0} {0}‖ ≥ 1` when some `γ i≠0` (so `span∖{0}` nonempty). -/
theorem one_le_norm_inSum_singleton471 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (i : Fin r) (hγi : γ i ≠ 0) :
    (1 : ℝ) ≤ ‖inSum448 γ ({0} : Finset G) ({0} : Finset G) ({0} : Finset G)‖ := by
  have hterm : ∀ χ : AddChar G ℂ, term448 ({0} : Finset G) ({0} : Finset G)
      ({0} : Finset G) χ = 1 := by
    intro χ
    simp [term448, relCoeff_singleton471 χ]
  have hmem : γ i ∈ (spanChars268 γ).erase 0 :=
    Finset.mem_erase.mpr ⟨hγi,
      Erdos787Analytic.Sub453Coset.gamma_mem_spanChars452 γ i⟩
  have hcard : (1 : ℝ) ≤ (((spanChars268 γ).erase 0).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨γ i, hmem⟩
  have hsum : inSum448 γ ({0} : Finset G) ({0} : Finset G) ({0} : Finset G) =
      (((spanChars268 γ).erase 0).card : ℂ) := by
    unfold inSum448
    rw [Finset.sum_congr rfl (fun χ _ => hterm χ)]
    simp
  rw [hsum]
  simpa using hcard

/-- Sub470 `InSumLargeImpliesCoset464` at `γd=1`, `epss=1`, singletons: false. -/
theorem not_inSumLargeImpliesCoset464_470_singleton471 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (i : Fin r) (hγi : γ i ≠ 0) {ρ : ℝ} :
    ¬ Erdos787Analytic.Sub470Dichotomy.InSumLargeImpliesCoset464 γ
      (ρ := ρ) (epss := 1) (γd := 1) ({0} : Finset G) ({0} : Finset G) ({0} : Finset G) := by
  intro h
  have hlarge : (1 : ℝ) / 2 <
      ‖inSum448 γ ({0} : Finset G) ({0} : Finset G) ({0} : Finset G)‖ := by
    have h1 := one_le_norm_inSum_singleton471 γ i hγi
    linarith
  exact not_cosetGain464_470471 γ ρ _ le_rfl (h hlarge)

/-- Sub466 copy, same statement. -/
theorem not_inSumLargeImpliesCoset464_466_singleton471 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (i : Fin r) (hγi : γ i ≠ 0) {ρ : ℝ} :
    ¬ Erdos787Analytic.Sub466Dichotomy.InSumLargeImpliesCoset464 γ
      (ρ := ρ) (epss := 1) (γd := 1) ({0} : Finset G) ({0} : Finset G) ({0} : Finset G) := by
  intro h
  have hlarge : (1 : ℝ) / 2 <
      ‖inSum448 γ ({0} : Finset G) ({0} : Finset G) ({0} : Finset G)‖ := by
    have h1 := one_le_norm_inSum_singleton471 γ i hγi
    linarith
  exact not_cosetGain464_466471 γ ρ _ le_rfl (h hlarge)

/-- Intended `W=B` form under the (named, here hypothesis) regime `B={0}`:
then intended `γd=|B|/|B|=1` and `W=X'=T=B={0}`. -/
theorem not_inSumLargeImpliesCoset464_470_of_bohr_singleton471 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (i : Fin r) (hγi : γ i ≠ 0) {ρ : ℝ}
    (hB : bohrSet (Finset.univ.image γ) ρ = ({0} : Finset G)) :
    ¬ Erdos787Analytic.Sub470Dichotomy.InSumLargeImpliesCoset464 γ
      (ρ := ρ) (epss := 1) (γd := 1)
      (bohrSet (Finset.univ.image γ) ρ) (bohrSet (Finset.univ.image γ) ρ)
      (bohrSet (Finset.univ.image γ) ρ) := by
  rw [hB]
  exact not_inSumLargeImpliesCoset464_470_singleton471 γ i hγi

/-! ## §4. Centred energy, transversal, fluctuation (tree inputs, wrappers)

Transversal smoothing (Sub453) kills in-span terms *exactly*
(`ν̂=0` on `span∖{0}`), so it cannot detect the coset gain; it is an
out-of-span device.  Sub470 `fluctuation_parseval464` centres by the
constant `α_B` only — its in-span part is large already for `W=B`.
The corrected trigger must centre by `rel_B`. -/

/-- Centred in-span energy: `Σ_{χ∈spanΓ∖{0}}‖rel_Wχ-rel_Bχ‖²`. -/
noncomputable def centredEnergy471 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W B : Finset G) : ℝ :=
  ∑ χ ∈ (spanChars268 γ).erase 0, ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2

/-- `W=B` has zero centred energy (but `‖rel_B γ_i‖≥1-ρ`, §2): the
original single-`χ`/`ĝ` triggers fire, the corrected one does not. -/
theorem centredEnergy_self471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (B : Finset G) :
    centredEnergy471 γ B B = 0 := by
  simp [centredEnergy471]

/-- Single centred term `≤` total centred energy. -/
theorem sq_norm_sub_le_centredEnergy471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {W B : Finset G} {χ : AddChar G ℂ} (hχ : χ ∈ (spanChars268 γ).erase 0) :
    ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2 ≤ centredEnergy471 γ W B :=
  Finset.single_le_sum (f := fun χ : AddChar G ℂ =>
    ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2) (fun χ _ => sq_nonneg _) hχ

/-- Sub453 transversal: `ν̂(χ)=0` on `spanΓ∖{0}` (wrapper). -/
theorem transversal_kills_inspan471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : χ ∈ spanChars268 γ) (hχ0 : χ ≠ 0) :
    Erdos787Analytic.Sub453Coset.nuHat452
      (Erdos787Analytic.Sub453Coset.trans452 γ) χ = 0 :=
  Erdos787Analytic.Sub453Coset.nuHat_trans452_eq_zero452 hχ hχ0

/-- Sub470 fluctuation Parseval, centred by constant `α_B` only (wrapper). -/
theorem fluctuation_parseval471 {B W X' : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty) :
    (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
      ‖fourierCoeff (Sub463LayerCake.rowMeanFun460 B W X') χ‖ ^ 2) =
      ((Fintype.card G : ℝ))⁻¹ *
        ∑ x : G, (Sub463LayerCake.rowMean460 B W X' x -
          (B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 :=
  Erdos787Analytic.Sub470Dichotomy.fluctuation_parseval464 hB hW hX'

/-- Only general bound on `|spanΓ|` from tree data alone: `≤|G|`
(no `exp(O(k^5H))` bound follows from rank alone; see header). -/
theorem span_card_le471 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    (spanChars268 γ).card ≤ Fintype.card G := by
  calc (spanChars268 γ).card ≤ Finset.univ.card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (AddChar G ℂ) := Finset.card_univ
    _ = Fintype.card G := AddChar.card_eq

/-! ## §5. Corrected fibre density and the isolated Parseval core

`cosetDens471 γ W c` is the density of `W` in the `coordKerγ`-coset
through `c` (the corrected conclusion object; *not* the
`dens127`-translated piece of §9, see header).  `ParsevalCentred471`
is the **only unproved core** in §6: quotient Parseval for the
centred fibre-density function.  It is a named hypothesis, not a
primitive assumption and not `sorry`. -/

/-- Density of `W` in the `coordKer γ`-coset through `c`. -/
noncomputable def cosetDens471 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W : Finset G) (c : G) : ℝ :=
  ((W.filter (fun x => x - c ∈ coordKer γ)).card : ℝ) /
    ((coordKer γ).card : ℝ)

/-- **Isolated core (named hypothesis, NOT proved here):** centred
quotient Parseval identity
`Σ_{c∈B}(d_c-γd)² = |B|·γd²·α_B·E`, `B=Bohr(Γ,ρ)`, `γd=|W|/|B|`,
`α_B=|B|/|G|`, `E=centredEnergy471 γ W B`.  Provable in principle from
`fourier_parseval` on `G⧸coordKerSubgroup γ` + pullback bijection
(Sub314 internal proof) + `|H|`-fold overcounting over `B`; the
in-tree Jensen direction is the wrong inequality. -/
def ParsevalCentred471 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (W : Finset G) : Prop :=
  (∑ c ∈ bohrSet (Finset.univ.image γ) ρ,
      (cosetDens471 γ W c -
        (W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ^ 2) =
    ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) *
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ^ 2 *
      (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)) *
      centredEnergy471 γ W (bohrSet (Finset.univ.image γ) ρ)

theorem cosetDens471_nonneg {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W : Finset G) (c : G) : 0 ≤ cosetDens471 γ W c :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The coset through `c` has `|coordKer γ|` elements. -/
theorem card_coset_filter471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (c : G) :
    (Finset.univ.filter (fun x => x - c ∈ coordKer γ)).card =
      (coordKer γ).card := by
  have hset : Finset.univ.filter (fun x => x - c ∈ coordKer γ) =
      (coordKer γ).image (fun y => c + y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x - c, hx, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hset, Finset.card_image_of_injective]
  intro a b hab
  have h := congrArg (fun z : G => z - c) hab
  simpa using h

/-- `0 ≤ x-c ∈ coord filtration` helper: `x-c∈coordKer` finset iff subgroup. -/
theorem mem_coordKerSubgroup_iff471 {r : ℕ} {γ : Fin r → AddChar G ℂ} {x : G} :
    x ∈ coordKer γ ↔ x ∈ coordKerSubgroup γ :=
  mem_coordKer.trans mem_coordKerSubgroup.symm

/-- Sum of coset densities over representatives `c∈B` (each fibre met
`|H|` times) is `|W|`, for `W⊆B` (`B` is `H`-periodic). -/
theorem sum_cosetDens471 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W : Finset G}
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) :
    (∑ c ∈ bohrSet (Finset.univ.image γ) ρ, cosetDens471 γ W c) = (W.card : ℝ) := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hHpos : 0 < (coordKer γ).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_coordKer γ⟩
  have hHposR : (0 : ℝ) < ((coordKer γ).card : ℝ) := by exact_mod_cast hHpos
  -- Inner count: reps `c∈B` with `x-c∈H` are exactly the coset through `x`.
  have hinner : ∀ x ∈ W,
      (B.filter (fun c => x - c ∈ coordKer γ)) =
        Finset.univ.filter (fun c => c - x ∈ coordKer γ) := by
    intro x hx
    have hxB : x ∈ B := hWsub hx
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hc⟩
      have hsub : x - c ∈ coordKerSubgroup γ :=
        mem_coordKerSubgroup_iff471.mp hc
      have hneg : c - x ∈ coordKerSubgroup γ := by
        have h := (coordKerSubgroup γ).neg_mem hsub
        simpa [neg_sub] using h
      exact mem_coordKerSubgroup_iff471.mpr hneg
    · intro hc
      have hsub : c - x ∈ coordKerSubgroup γ :=
        mem_coordKerSubgroup_iff471.mp hc
      have hneg : x - c ∈ coordKerSubgroup γ := by
        have h := (coordKerSubgroup γ).neg_mem hsub
        simpa [neg_sub] using h
      refine ⟨?_, mem_coordKerSubgroup_iff471.mpr hneg⟩
      have heq : c = x + (c - x) := by abel
      rw [heq]
      exact (Erdos787Analytic.Sub453Coset.bohrSet_add_mem_iff452 hsub).mpr hxB
  have hsumNat : (∑ c ∈ B, (W.filter (fun x => x - c ∈ coordKer γ)).card) =
      W.card * (coordKer γ).card := by
    calc (∑ c ∈ B, (W.filter (fun x => x - c ∈ coordKer γ)).card)
        = ∑ c ∈ B, ∑ x ∈ W, (if x - c ∈ coordKer γ then 1 else 0) :=
          Finset.sum_congr rfl fun c _ => Finset.card_filter _ _
      _ = ∑ x ∈ W, ∑ c ∈ B, (if x - c ∈ coordKer γ then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ _x ∈ W, (coordKer γ).card := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.card_filter, hinner x hx, card_coset_filter471]
      _ = W.card * (coordKer γ).card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hsumR : (∑ c ∈ B, ((W.filter (fun x => x - c ∈ coordKer γ)).card : ℝ)) =
      (W.card : ℝ) * ((coordKer γ).card : ℝ) := by
    exact_mod_cast hsumNat
  calc (∑ c ∈ B, cosetDens471 γ W c)
      = (∑ c ∈ B, ((W.filter (fun x => x - c ∈ coordKer γ)).card : ℝ)) /
          ((coordKer γ).card : ℝ) := by
        simp only [cosetDens471, Finset.sum_div]
    _ = ((W.card : ℝ) * ((coordKer γ).card : ℝ)) / ((coordKer γ).card : ℝ) := by
        rw [hsumR]
    _ = (W.card : ℝ) := by field_simp

/-! ## §6. Corrected coset gain (proved modulo `ParsevalCentred471`) -/

/-- **Corrected in-span extraction:** centred energy `E` forces a
`coordKer`-coset (through some `c∈B`) with density
`≥ γd·(1+α_B·E)`, `γd=|W|/|B|`, `α_B=|B|/|G|`.  No `|spanΓ|` loss.
Modulo exactly `ParsevalCentred471` (§5). -/
theorem exists_cosetDens_ge471 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hParseval : ParsevalCentred471 γ (ρ := ρ) W) :
    ∃ c ∈ bohrSet (Finset.univ.image γ) ρ,
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
            (Fintype.card G : ℝ)) *
            centredEnergy471 γ W (bohrSet (Finset.univ.image γ) ρ)) ≤
        cosetDens471 γ W c := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  set γd : ℝ := (W.card : ℝ) / (B.card : ℝ) with hγddef
  set αβ : ℝ := (B.card : ℝ) / (Fintype.card G : ℝ) with hαβdef
  set E : ℝ := centredEnergy471 γ W B with hEdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW
  have hγdpos : 0 < γd := div_pos hWpos hBpos
  have hγdB : (B.card : ℝ) * γd = (W.card : ℝ) := by
    rw [hγddef]; field_simp
  have hsumd : (∑ c ∈ B, cosetDens471 γ W c) = (W.card : ℝ) :=
    sum_cosetDens471 γ hρ hWsub
  obtain ⟨c, hcB, hcmax⟩ := Finset.exists_max_image B
    (cosetDens471 γ W) hBne
  -- `Σ d² ≤ (max d)·Σd`
  have hsumd2le : (∑ x ∈ B, (cosetDens471 γ W x) ^ 2) ≤
      cosetDens471 γ W c * (W.card : ℝ) := by
    rw [← hsumd, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hcmax x hx) (cosetDens471_nonneg γ W x)
  -- Expansion: `Σ(d-γd)² = Σd² - |B|γd²`
  have hexpand : (∑ x ∈ B, (cosetDens471 γ W x - γd) ^ 2) =
      (∑ x ∈ B, (cosetDens471 γ W x) ^ 2) - (B.card : ℝ) * γd ^ 2 := by
    have hterm : ∀ x ∈ B, (cosetDens471 γ W x - γd) ^ 2 =
        (cosetDens471 γ W x) ^ 2 - 2 * γd * cosetDens471 γ W x + γd ^ 2 :=
      fun x _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsumd,
      Finset.sum_const, nsmul_eq_mul]
    have h2 : (2 : ℝ) * γd * (W.card : ℝ) = 2 * ((B.card : ℝ) * γd ^ 2) := by
      rw [← hγdB]; ring
    linarith [h2]
  -- Parseval core gives `Σd² = |B|γd²(1+α_B E)`
  have hsumd2 : (∑ x ∈ B, (cosetDens471 γ W x) ^ 2) =
      (B.card : ℝ) * γd ^ 2 * (1 + αβ * E) := by
    have hP : (∑ x ∈ B, (cosetDens471 γ W x - γd) ^ 2) =
        (B.card : ℝ) * γd ^ 2 * αβ * E := hParseval
    linarith [hexpand, hP]
  refine ⟨c, hcB, ?_⟩
  have htarget : γd * (1 + αβ * E) =
      ((B.card : ℝ) * γd ^ 2 * (1 + αβ * E)) / (W.card : ℝ) := by
    field_simp [hγdB]
    rw [← hγdB]; ring
  rw [htarget, ← hsumd2]
  exact (div_le_iff₀ hWpos).mpr hsumd2le

/-- Single centred character version: `τ_diff ≤ ‖rel_Wχ-rel_Bχ‖`
(`χ∈span∖{0}`) forces gain `α_B·τ_diff²` (modulo `ParsevalCentred471`).
This is the correct replacement of the false `‖rel_Wχ‖` hypothesis. -/
theorem exists_cosetDens_ge_of_single471 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hParseval : ParsevalCentred471 γ (ρ := ρ) W)
    {χ : AddChar G ℂ} (hχ : χ ∈ (spanChars268 γ).erase 0)
    {τdiff : ℝ} (hτnn : 0 ≤ τdiff)
    (hτ : τdiff ≤ ‖relCoeff264 W χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖) :
    ∃ c ∈ bohrSet (Finset.univ.image γ) ρ,
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
            (Fintype.card G : ℝ)) * τdiff ^ 2) ≤
        cosetDens471 γ W c := by
  obtain ⟨c, hcB, hc⟩ := exists_cosetDens_ge471 γ hρ hW hWsub hParseval
  refine ⟨c, hcB, le_trans ?_ hc⟩
  have hαnn : (0 : ℝ) ≤ ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
      (Fintype.card G : ℝ) := by positivity
  have hγnn : (0 : ℝ) ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by positivity
  have hE : τdiff ^ 2 ≤
      centredEnergy471 γ W (bohrSet (Finset.univ.image γ) ρ) :=
    le_trans (pow_le_pow_left₀ hτnn hτ 2) (sq_norm_sub_le_centredEnergy471 hχ)
  apply mul_le_mul_of_nonneg_left _ hγnn
  have hmul := mul_le_mul_of_nonneg_left hE hαnn
  linarith

/-! ## §7. Affordability of the `α_B` loss -/

/-- `log a⁻¹ ≤ C → exp(-C) ≤ a`. -/
theorem exp_neg_le_of_log_inv_le471 {a C : ℝ} (ha : 0 < a)
    (h : Real.log a⁻¹ ≤ C) : Real.exp (-C) ≤ a := by
  have hlog : -C ≤ Real.log a := by
    rw [Real.log_inv] at h
    linarith
  calc Real.exp (-C) ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr hlog
    _ = a := Real.exp_log ha

/-- Gain lower bound form `exp(-C)·E ≤ α_B·E` under `log α_B⁻¹≤C`, `0≤E`. -/
theorem gain_exp471 {a C E : ℝ} (ha : 0 < a) (hE : 0 ≤ E)
    (h : Real.log a⁻¹ ≤ C) : Real.exp (-C) * E ≤ a * E :=
  mul_le_mul_of_nonneg_right (exp_neg_le_of_log_inv_le471 ha h) hE

#print axioms dens127_le_one471
#print axioms not_inSpanCoset464471
#print axioms not_inSumLargeImpliesCoset464_470_singleton471
#print axioms sum_cosetDens471
#print axioms exists_cosetDens_ge471
#print axioms exists_cosetDens_ge_of_single471

end Erdos787Analytic.Sub473Coset
