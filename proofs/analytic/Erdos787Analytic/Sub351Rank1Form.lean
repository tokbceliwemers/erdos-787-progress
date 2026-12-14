import Erdos787Analytic.Sub342Capstone2
import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub340Rank1High
import Erdos787Analytic.Sub345Rank1Realize
import Erdos787Analytic.Sub333Rank1Succ
import Erdos787Analytic.Sub343D12Uncond

/-!
# Sub275: amended rank-1 form `Rank1Form275` for Sub342 `step270`

Scratch only: `C:\Temp\opencode\sub275_rank1form.lean` (+ report
`C:\Temp\opencode\sub275_rank1form.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub275_rank1form.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub351Rank1Form`.

## Verbatim consumption (Sub342 `step270`, lines 1511-1577)

`ManyProps270` (Sub342:137-140, κ = 1/4) and `StepProps270`
(Sub342:147-154):
```lean
def ManyProps270 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (1 / 4 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

def StepProps270 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (d0 : ℝ) (c c' : Cfg265) :
    Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)
```
Rank-1 branch (Sub342:1568-1577):
```lean
    by_cases hr1eq : r = 1
    · subst hr1eq
      by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · have hfield : Rank1Needed271 ... := hRank1Needed271_of_roth271 h.hRank1Needed270
        rcases hfield hd0 hsub hdens hμle with hm | hstep
        · exact Or.inl (manyProps270_rank1_iff.mpr hm)
        · exact Or.inr hstep
      · rcases h.hRank1High270 hd0 hsub hdens (not_le.mp hμle) with hm | hstep
        · exact Or.inl (manyProps270_rank1_iff.mpr hm)
        · exact Or.inr hstep
```
i.e. rank 1 needs `ManyPropsWeak (1/4) ∨ ∃ c', StepProps270`
(`manyProps270_rank1_iff`: `ManyProps270 ⟨1,Ns,A⟩ ↔
ManyPropsWeak (1/4) ⟨1,Ns,A⟩`), in both density regimes.

## The pinch and the amended field

Sub345 `rank1_weak_successor274` (proved, modulo sign hypotheses
`0 ≤ C10, Cd2, Cr`) gives, in a Bertrand prime box `p ∈ (2N, 4N]`,
density `≥ (μ/8)(1 + 1/64 − 1/160000)`, size retention
`2^{-loss269}·|A| ≤ |A'|`, `midCount261 A' ≤ midCount261 A`.  That is
**not** a `StepProps270` successor (density clause `(1+1/1024)μ`):
the prime-embedding β is `∈ [μ/8, μ/4]`, never `μ`
(Sub345 `beta_ne_mu274`).  The exported weak statement gives only
factor `1/8` in the successor box `box261 tt` (`|box tt| = p`).

Amended route (a) taken here: `StepProps275`/`Rank1Form275` below
amend only the density clause to the flat factor `1/4`
(`(1/4)·μ ≤ μ'`).  Factor `1/4` (not `1/8`) is recovered in
`exists_step275_of_config275` by the concrete `x'.2` case analysis
of Sub345's packaging: at the gained centre, `x'.2 = 1` would make
the translate-back piece empty (contradicting the positive gain),
so `x'.2 = 0`, the piece is all of `S`, `|A'| = |A|`, and
`density' = |A|/p = 2β ≥ 2·(μ/8) = μ/4` (Sub345 `beta_bounds274`).
The extra factor `(1 + 1/1024)` on top of `1/4` is **not** claimed:
it would need `p ≤ 4N·1024/1025`, which Bertrand does not give.
All other `StepProps275` fields are `StepProps270` verbatim
(`loss270 = loss269` definitionally, `loss270_eq_loss269275`).

Consequences for consumption (proved below):
* one amended step: `2^{-d0} ≤ μ ⟹ 2^{-(d0+2)} ≤ μ'`
  (`density_ge_two_rpow_neg_add_two275`) — exactly the
  `final_arith270` hypothesis `hμn : (2:ℝ)^(-(d0+2)) ≤ μn`, but
  **not** the `step270` hypothesis `hdens : 2^{-d0} ≤ μ`; an
  amended chain must therefore be run at the shifted parameter
  and the main agent must check the rank-1 branch is not re-applied
  indefinitely (see report);
* terminal predicate at uniform `κ = 1/18` (`ManyProps275`):
  `2^{-(5:ℝ)}`-form (`manyProps275_imp275`, Sub340) and
  `D + 5 ≤ 2·D^12` (`D_add_five_le275`, Sub340
  `D_add_five_le273`; cf. Sub329 `D_add_two_le271` at κ = 1/4),
  same `C0total` coefficient;
* exponent consumption at the shifted parameter:
  `kmExponent12_shift275` from Sub343
  `kmExponent12_uncond274` at `d0 + 2`.

## Assembly status

* `μ ≥ 3/4`: `ManyPropsWeak (1/18)`, unconditional
  (`many275_of_ge_three_quarter275`, Sub340
  `many18_of_density_ge_3q273` via Sub254).
* Diagonal `μ|A| ≤ 2`: `ManyPropsWeak (1/18)`, unconditional
  (`many275_of_small275`, Sub340 `many18_of_small273` /
  Sub329 `many14_of_small271` weakened).
* All remaining regimes (in particular non-diagonal, any μ):
  amended successor `∃ c', StepProps275`, proved modulo the
  record sign hypotheses `0 ≤ C10, Cd2, Cr` only
  (`exists_step275_of_config275`, Sub345 route generalised:
  Sub332 `dens_gain_of_iiiW271` at the explicit
  `c₀ = 1/64 − 1/160000`, Sub345 packaging + `x'.2` analysis).
  No normalised (iii-W270) and no β-exact realisation are needed
  for the **amended** (factor `1/4`) field.
* Strong route (original `StepProps269` density `(1+1/1024)μ`,
  hence also `StepProps275`): `hRank1Form275_of_strong275`,
  modulo `RothInput271` (Sub329, μ ≤ 1/2 non-diagonal dichotomy)
  and modulo normalised (iii-W270) `W270Span271` +
  `Rank1RealizePack273` (Sub340, μ > 1/2 case (b)).  Both inputs
  are stated verbatim in the report; neither is discharged here.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub340Rank1High
open Erdos787Analytic.Sub342Capstone2
open Erdos787Analytic.Sub345Rank1Realize

namespace Erdos787Analytic.Sub351Rank1Form

/-! ## §1. Amended step/terminal predicates -/

/-- `loss270` (Sub342) and `loss269` (Sub322) are the same formula:
definitionally equal. -/
theorem loss270_eq_loss269275 (Csize C10 Cd2 Cr d0 : ℝ) (r : ℕ) :
    Erdos787Analytic.Sub342Capstone2.loss270 Csize C10 Cd2 Cr d0 r
      = Erdos787Analytic.Sub322KmRecord2.loss269 Csize C10 Cd2 Cr d0 r :=
  rfl

/-- **Amended one-step props `StepProps275`**: `StepProps270`
(Sub342) verbatim except the density clause, amended to the flat
factor `1/4` (the prime-embedding β-scale, §0). -/
def StepProps275 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (d0 : ℝ) (c c' : Cfg265) :
    Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 / 4) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

/-- **Amended terminal predicate `ManyProps275`** at the uniform
`κ = 1/18` (Sub340 `ManyProps273` shape): absorbs both the
`κ = 1/4` branch (μ ≤ 1/2) and the `κ = 1/18` branch (μ > 1/2,
μ ≥ 3/4) by weakening. -/
def ManyProps275 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (1 / 18 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

/-- At rank 1, `ManyProps275` is exactly `ManyPropsWeak (1/18)`. -/
theorem manyProps275_rank1_iff275 {Cprog : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} :
    ManyProps275 (Cprog := Cprog) ⟨1, Ns, A⟩
      ↔ ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ := by
  constructor
  · intro hh
    simpa [ManyProps275, ManyPropsWeak, density265] using hh
  · intro hh
    simpa [ManyProps275, ManyPropsWeak, density265] using hh

/-- `ManyProps270` (κ = 1/4) implies `ManyProps275` (κ = 1/18):
weakening the coefficient. -/
theorem manyProps275_of_manyProps270275 {Cprog : ℝ} {c : Cfg265}
    (h : Erdos787Analytic.Sub342Capstone2.ManyProps270 (Cprog := Cprog) c) :
    ManyProps275 (Cprog := Cprog) c := by
  have hμnn : 0 ≤ density265 c := density261_nonneg _ _
  have hXnn : 0 ≤ (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
      * (c.2.2.card : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hμnn)
      (sq_nonneg _)
  have hprod : 0 ≤ ((1 / 4 : ℝ) - 1 / 18)
      * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
        * (c.2.2.card : ℝ) ^ 2) :=
    mul_nonneg (by norm_num) hXnn
  unfold Erdos787Analytic.Sub342Capstone2.ManyProps270 at h
  unfold ManyProps275
  linarith [h, hprod]

/-- A genuine `StepProps269` successor (density `(1+1/1024)μ`) is
in particular a `StepProps275` successor (density `(1/4)μ`). -/
theorem step275_of_step269275 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ}
    {c c' : Cfg265}
    (h : Erdos787Analytic.Sub322KmRecord2.StepProps269 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c') :
    StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 c c' := by
  obtain ⟨hsub, hdens, hrank, hsize, hmid⟩ := h
  refine ⟨hsub, ?_, hrank, ?_, hmid⟩
  · have hμnn : 0 ≤ density265 c := density261_nonneg _ _
    calc (1 / 4 : ℝ) * density265 c
        ≤ (1 + 1 / 1024 : ℝ) * density265 c :=
          mul_le_mul_of_nonneg_right (by norm_num) hμnn
      _ ≤ density265 c' := hdens
  · show (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
      ≤ (c'.2.2.card : ℝ)
    rw [loss270_eq_loss269275]
    exact hsize

/-! ## §2. Unconditional many bounds (regimes μ ≥ 3/4 and diagonal) -/

/-- **Diagonal regime, unconditional.** `μ|A| ≤ 2` gives
`ManyPropsWeak (1/18)` (Sub340 `many18_of_small273`, itself
Sub329 `many14_of_small271` at κ = 1/4 weakened). -/
theorem many275_of_small275 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2) :
    ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ :=
  Erdos787Analytic.Sub340Rank1High.many18_of_small273 hsmall

/-- **Case μ ≥ 3/4, unconditional.** `ManyPropsWeak (1/18)`
(Sub340 `many18_of_density_ge_3q273`, via Sub254
`interval_midpoint_density_ge_3q254`). -/
theorem many275_of_ge_three_quarter275 {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hμ : (3 / 4 : ℝ) ≤ density261 A (box261 Ns)) :
    ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ :=
  Erdos787Analytic.Sub340Rank1High.many18_of_density_ge_3q273 hsub hμ

/-! ## §3. Weak (β-scale) successor at factor 1/4, all regimes -/

/-- **Amended successor, proved modulo record signs.**
For every rank-1 configuration with `2^{-d0} ≤ μ` (any μ, diagonal
or not) and `0 ≤ C10, Cd2, Cr`, there is a `StepProps275`
successor: density `≥ (1/4)μ` in the successor box, full
`2^{-loss270}` size retention, rank step, midpoint monotonicity.

Proof: Sub345 prime realisation (`ZMod p × ZMod 2`, `p ∈ (2N,4N]`,
trivial Γ, sign χ, `τ₀ = 1/4`) + Sub332
`dens_gain_of_iiiW271` at the explicit
`c₀ = 1/64 − 1/160000` + Sub345 `packaging274`, followed by the
`x'.2` case analysis: `x'.2 = 1` makes the piece empty
(contradicting the positive gain), so `x'.2 = 0`, `|A'| = |A|`,
and `density' = |A|/p = 2β ≥ μ/4` by Sub345 `beta_bounds274`
(β ≥ μ/8).  This strengthens Sub345's exported
`rank1_weak_successor274` (factor `1/8` in `box261 tt`, and only
for `μ ≤ 1/2`) to factor `1/4` for all μ; the `(1+c₀)` factor on
top of `1/4` is not asserted (see §0). -/
theorem exists_step275_of_config275 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  obtain ⟨p, hpprime, hpgt, hple⟩ :=
    exists_prime_gt_two_mul_le_four_mul274 hNpos
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hSne : (S274 (p := p) A).Nonempty := hAne.image _
  have hXB : S274 A ⊆ bohrSet (Finset.univ.image (gamma274 p)) 2 := by
    rw [bohr_gamma274_two]
    exact Finset.subset_univ _
  obtain ⟨ρ', hρ'ge, hρ'le, hρ'pos, hρ'lt2, hreg'⟩ :=
    exists_floor_radius274 (p := p) hAne
  obtain ⟨x', hx'gain⟩ := dens_gain_of_iiiW271
    (γ := gamma274 p) (ρ := 2) (S := S274 A) (X := S274 A)
    (χ := chi274 p) (τ0 := 1 / 4)
    (by norm_num) (by norm_num) (hdpos_gamma274 p)
    (isRegularBohr_gamma274_two p) hSne hXB link274
    (chi274_active274 p) (by norm_num) (by norm_num)
    (tau_le_relCoeff274 hAne) ρ' hρ'ge hρ'le hreg'
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hc0eq : (1 / 4 : ℝ) ^ 2 *
        ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
        / (4 * (Fintype.card (ZMod p × ZMod 2) : ℝ))
      - (1 / 4) ^ 2 / (10000 *
        ((Finset.univ.image (gamma274 p)).card : ℝ))
      = 1 / 64 - 1 / 160000 := by
    rw [card_bohr_gamma274_two274, card_zmod_prod274, card_image_gamma274]
    field_simp [hpposR.ne'] <;> ring
  rw [hc0eq] at hx'gain
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hmid⟩ :=
    packaging274 hsub hpgt hρ'pos.le hρ'lt2 x'
  have hB'card : ((bohrSet (insert (chi274 p)
      (Finset.univ.image (gamma274 p))) ρ').card : ℝ) = (p : ℝ) := by
    rw [card_bohr_insert_chi274 hρ'pos.le hρ'lt2]
  have hβpos : (0 : ℝ) < ((S274 (p := p) A).card : ℝ)
      / ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ) := by
    apply div_pos
    · exact_mod_cast Finset.card_pos.mpr hSne
    · rw [card_bohr_gamma274_two274]
      linarith [hpposR]
  -- `x'.2` case analysis: the gained centre has `x'.2 = 0`.
  have hcardA' : (A'.card : ℝ) = (A.card : ℝ) := by
    rcases zmod2_eq_zero_or_one x'.2 with hx2 | hx2
    · have hinter : (S274 (p := p) A) ∩ (bohrSet (insert (chi274 p)
          (Finset.univ.image (gamma274 p))) ρ').image (fun b => x' + b)
          = S274 A := by
        apply Finset.inter_eq_left.mpr
        intro y hyS
        have hy2 : y.2 = 0 := snd_S274 y hyS
        refine Finset.mem_image.mpr ⟨(y.1 - x'.1, 0), ?_, ?_⟩
        · rw [bohr_insert_chi274_eq274 hρ'pos.le hρ'lt2]
          exact Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_singleton.mpr rfl⟩
        · apply Prod.ext
          · show x'.1 + (y.1 - x'.1) = y.1
            abel
          · show x'.2 + (0 : ZMod 2) = y.2
            rw [hx2, hy2, add_zero]
      rw [hAcard, card_translateBack272, hinter, card_S274 hsub hpgt]
    · exfalso
      have hinter : (S274 (p := p) A) ∩ (bohrSet (insert (chi274 p)
          (Finset.univ.image (gamma274 p))) ρ').image (fun b => x' + b)
          = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨hyS, hyim⟩ := Finset.mem_inter.mp hy
        obtain ⟨b, hbB, hby⟩ := Finset.mem_image.mp hyim
        have hb2 : b.2 = 0 := by
          rw [bohr_insert_chi274_eq274 hρ'pos.le hρ'lt2] at hbB
          exact Finset.mem_singleton.mp (Finset.mem_product.mp hbB).2
        have hy2 : y.2 = 0 := snd_S274 y hyS
        have hy2' : y.2 = 1 := by
          rw [← hby]
          show x'.2 + b.2 = 1
          rw [hx2, hb2, add_zero]
        rw [hy2] at hy2'
        exact one_ne_zero hy2'.symm
      have hdens0 : dens127 (S274 (p := p) A)
          (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p)))
            ρ') x' = 0 := by
        rw [dens127_eq_translateBack272, card_translateBack272, hinter]
        simp
      rw [hdens0] at hx'gain
      have hpos : (0 : ℝ) < (((S274 (p := p) A).card : ℝ)
          / ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ))
          * (1 + (1 / 64 - 1 / 160000)) :=
        mul_pos hβpos (by norm_num)
      linarith
  -- Density at factor 1/4: `density' = |A|/p = 2β ≥ μ/4`.
  have hβlo : density261 A (box261 Ns) / 8
      ≤ ((S274 (p := p) A).card : ℝ)
        / ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ) :=
    (beta_bounds274 hsub hNpos hpgt hple).1
  have hβeq : ((S274 (p := p) A).card : ℝ)
        / ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
      = (A.card : ℝ) / (2 * (p : ℝ)) := by
    rw [card_S274 hsub hpgt, card_bohr_gamma274_two274]
  have hdensA'eq : density261 A' (box261 tt) = (A.card : ℝ) / (p : ℝ) := by
    unfold density261
    rw [hcardA', hboxcard, hB'card]
  have hAp : (A.card : ℝ) / (p : ℝ)
      = 2 * ((A.card : ℝ) / (2 * (p : ℝ))) := by
    field_simp [hpposR.ne'] <;> ring
  have hgain4 : (1 / 4 : ℝ) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt) := by
    rw [hβeq] at hβlo
    rw [hdensA'eq, hAp]
    linarith [hβlo]
  -- Size retention (full `2^{-loss}` at r = 1; `|A'| = |A|`).
  have hloss1 := loss269_one_ge_one274 (Csize := Csize) hd0 hC10 hCd2 hCr
  have hlossle := two_rpow_neg_loss_le_half274 hloss1
  have hsize269 : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ) := by
    rw [hcardA']
    have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    calc (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
        ≤ (1 / 2) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right hlossle hAnn
      _ ≤ (A.card : ℝ) := by linarith [hAnn]
  refine ⟨⟨1, tt, A'⟩, hAsub, ?_, ?_, ?_, ?_⟩
  · show (1 / 4 : ℝ) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt)
    exact hgain4
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · show (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ)
    rw [loss270_eq_loss269275]
    exact hsize269
  · exact_mod_cast hmid

/-! ## §4. The amended rank-1 field and its assembly -/

/-- **Amended rank-1 field `Rank1Form275`** (all density regimes):
`ManyPropsWeak (1/18)` or a `StepProps275` successor.  This is the
rank-1 branch shape of Sub342 `step270` (lines 1570-1577) with
`ManyProps270` weakened to `κ = 1/18` and `StepProps270` amended
at the density clause only (`StepProps275`, §1); the terminal and
density-shift absorption are §5. -/
def Rank1Form275 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **`hRank1Form275` (main deliverable, weak route).**  Modulo
only the record sign hypotheses `0 ≤ C10, Cd2, Cr` (supplied by
`KmInputs272.hC10/hCd2/hCr` at the record).  Regimes: `μ ≥ 3/4`
unconditional many (§2); diagonal `μ|A| ≤ 2` unconditional many
(§2); everything else the β-scale successor of §3. -/
theorem hRank1Form275 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    Rank1Form275 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens
  by_cases h3q : (3 / 4 : ℝ) ≤ density261 A (box261 Ns)
  · exact Or.inl (many275_of_ge_three_quarter275 hsub h3q)
  · by_cases hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inl (many275_of_small275 hsmall)
    · exact Or.inr (exists_step275_of_config275 hC10 hCd2 hCr hd0 hsub hdens)

/-- **Strong route (original density), modulo named inputs.**
`Rank1Form275` also follows from the genuine `StepProps269`
successors: in the regime `μ ≤ 1/2` from Sub329
`RothInput271` (`hRank1Needed271_of_roth271`: diagonal
unconditional, non-diagonal = `RothInput271` verbatim); in the
regime `μ > 1/2` from Sub340 `hRank1High273`, modulo normalised
(iii-W270) `W270Span271` (`hW270`) and
`Rank1RealizePack273` (`hRealize`; μ ≥ 3/4 and diagonal are
unconditional there).  Conversion to `StepProps275` is
`step275_of_step269275`.  Neither named input is discharged
here; both are stated verbatim in the report. -/
theorem hRank1Form275_of_strong275 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G))
    (hRealize : Erdos787Analytic.Sub340Rank1High.Rank1RealizePack273
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)) :
    Rank1Form275 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens
  by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
  · have hfield : Erdos787Analytic.Sub329Rank1Fix.Rank1Needed271
        (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) :=
      hRank1Needed271_of_roth271 hroth
    rcases hfield hd0 hsub hdens hμle with hm | hstep
    · exact Or.inl (manyPropsWeak_mono271 (by norm_num) _ hm)
    · obtain ⟨c', hc'⟩ := hstep
      exact Or.inr ⟨c', step275_of_step269275 hc'⟩
  · have hhigh : Erdos787Analytic.Sub340Rank1High.Rank1High273
        (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) :=
      Erdos787Analytic.Sub340Rank1High.hRank1High273 hW270 hRealize
    rcases hhigh hd0 hsub hdens (not_le.mp hμle) with hm | hstep
    · exact Or.inl hm
    · obtain ⟨c', hc'⟩ := hstep
      exact Or.inr ⟨c', step275_of_step269275 hc'⟩

/-- **Rank-1 branch of `step270` at the amended predicates**:
`Rank1Form275` gives `ManyProps275 ∨ ∃ c', StepProps275` for a
rank-1 configuration — the exact consumption shape of Sub342
:1570-1577 with `ManyProps270`/`StepProps270` replaced by
`ManyProps275`/`StepProps275`. -/
theorem step270_rank1_275 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    (hfield : Rank1Form275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyProps275 (Cprog := Cprog) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  rcases hfield hd0 hsub hdens with hm | hstep
  · exact Or.inl (manyProps275_rank1_iff275.mpr hm)
  · exact Or.inr hstep

/-! ## §5. Density shift and terminal/exponent absorption -/

/-- `(2:ℝ)^{-(x+2)} = (1/4)·(2:ℝ)^{-x}`. -/
theorem two_rpow_neg_add_two275 (x : ℝ) :
    (2 : ℝ) ^ (-(x + 2)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-x) := by
  have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [show (-(x + 2)) = (-x) + (-(2 : ℝ)) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2]
  ring

/-- **One-step density shift.**  A `StepProps275` successor of a
configuration with `2^{-d0} ≤ μ` satisfies `2^{-(d0+2)} ≤ μ'`:
the `hμn` hypothesis shape of Sub342 `final_arith270`
(`(2:ℝ)^(-(d0+2)) ≤ μn`), at the same `d0`.  (It does not give
`2^{-d0} ≤ μ'`; see the report's iteration warning.) -/
theorem density_ge_two_rpow_neg_add_two275 {K63 : ℕ}
    {Csize C10 Cd2 Cr d0 : ℝ} {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    {c' : Cfg265}
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hstep : StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') :
    (2 : ℝ) ^ (-(d0 + 2)) ≤ density265 c' := by
  calc (2 : ℝ) ^ (-(d0 + 2)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-d0) :=
        two_rpow_neg_add_two275 d0
    _ ≤ (1 / 4 : ℝ) * density265 ⟨1, Ns, A⟩ :=
        mul_le_mul_of_nonneg_left hdens (by norm_num)
    _ ≤ density265 c' := hstep.2.1

/-- κ = 1/4 exponent term (Sub329 `D_add_two_le271`, for reference
at the unweakened terminal). -/
theorem D_add_two_le275 {D : ℝ} (hD : 2 ≤ D) : D + 2 ≤ 2 * D ^ 12 :=
  Erdos787Analytic.Sub329Rank1Fix.D_add_two_le271 hD

/-- κ = 1/18 exponent term (Sub340 `D_add_five_le273`): against
the same `+2` coefficient in `C0total270` that absorbed `D + 2`
at κ = 1/4 in `final_arith270` (`hterm2`), no change to
`C0total270`/`Cexpl270` constants is needed. -/
theorem D_add_five_le275 {D : ℝ} (hD : 2 ≤ D) : D + 5 ≤ 2 * D ^ 12 :=
  Erdos787Analytic.Sub340Rank1High.D_add_five_le273 hD

/-- `ManyProps275` in `2^{-5}` form (Sub340
`manyProps273_imp273`): the amended `final_arith270` consumes
this with `D + 5 ≤ 2·D^12` in place of `hhalf`/`hterm2`. -/
theorem manyProps275_imp275 {Cprog : ℝ} {c : Cfg265}
    (h : ManyProps275 (Cprog := Cprog) c)
    (hXnn : 0 ≤ (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
      * (c.2.2.card : ℝ) ^ 2) :
    (2 : ℝ) ^ (-(5 : ℝ))
      * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
        * (c.2.2.card : ℝ) ^ 2)
      ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := by
  have hle := mul_le_mul_of_nonneg_right
    Erdos787Analytic.Sub340Rank1High.two_rpow_neg_five_le273 hXnn
  unfold ManyProps275 at h
  calc (2 : ℝ) ^ (-(5 : ℝ))
        * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
          * (c.2.2.card : ℝ) ^ 2)
      ≤ (1 / 18 : ℝ)
        * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
          * (c.2.2.card : ℝ) ^ 2) := hle
    _ = (1 / 18 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
        * (c.2.2.card : ℝ) ^ 2 := by ring
    _ ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := h

/-- **Exponent consumption at the shifted parameter.**  Sub343
`kmExponent12_uncond274` specialised at `d0 + 2`: the amended
density shift `d0 → d0 + 2` is absorbed by the same unconditional
`C·(D)^12` exponent (with `D = d0 + 4` in the shifted instance). -/
theorem kmExponent12_shift275 {K63 : ℕ} :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      Erdos787Analytic.Sub335Exponent.totalLossS272 K63 40 (d0 + 2)
        ≤ C * ((d0 + 2) + 2) ^ 12 := by
  obtain ⟨C, hC⟩ :=
    Erdos787Analytic.Sub343D12Uncond.kmExponent12_uncond274 (K63 := K63)
  exact ⟨C, fun d0 hd0 => (hC (d0 + 2) (by linarith)).1⟩

end Erdos787Analytic.Sub351Rank1Form

#print axioms Erdos787Analytic.Sub351Rank1Form.loss270_eq_loss269275
#print axioms Erdos787Analytic.Sub351Rank1Form.step275_of_step269275
#print axioms Erdos787Analytic.Sub351Rank1Form.many275_of_small275
#print axioms Erdos787Analytic.Sub351Rank1Form.many275_of_ge_three_quarter275
#print axioms Erdos787Analytic.Sub351Rank1Form.exists_step275_of_config275
#print axioms Erdos787Analytic.Sub351Rank1Form.hRank1Form275
#print axioms Erdos787Analytic.Sub351Rank1Form.hRank1Form275_of_strong275
#print axioms Erdos787Analytic.Sub351Rank1Form.step270_rank1_275
#print axioms Erdos787Analytic.Sub351Rank1Form.density_ge_two_rpow_neg_add_two275
#print axioms Erdos787Analytic.Sub351Rank1Form.manyProps275_imp275
#print axioms Erdos787Analytic.Sub351Rank1Form.kmExponent12_shift275
