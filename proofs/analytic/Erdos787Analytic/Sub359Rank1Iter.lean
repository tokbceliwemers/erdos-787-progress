import Erdos787Analytic.Sub351Rank1Form
import Erdos787Analytic.Sub345Rank1Realize

/-!
# Sub277: rank-1 iteration lemma (successor facts + diagonal termination)

Scratch only: `C:\Temp\opencode\sub277_rank1iter.lean` (+ report
`C:\Temp\opencode\sub277_rank1iter.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub277_rank1iter.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`.
Namespace `Erdos787Analytic.Sub359Rank1Iter`.

## Target and consumption shape

Sub351 `Rank1Form275`/`hRank1Form275` gives a **one-step** amended
branch `ManyPropsWeak (1/18) ∨ ∃ c', StepProps275` (density clause
amended to `(1/4)μ ≤ μ'`). Its report warns this is insufficient for a
global `StepProps270 ↦ StepProps275` swap inside the greedy iteration
`seqCfg270` (Sub342:2215, driven by `nextCfg270`/`TerminalAt270`,
Sub342:2231): a `StepProps275` successor satisfies
`2^{-(d0+2)} ≤ μ'`, not the `step270` hypothesis `2^{-d0} ≤ μ'`, so the
branch cannot simply be re-applied at the same `d0`, and the weak
successor is not a `StepProps270` successor (density `(1+1/1024)μ`).
This file supplies the two missing pieces named there:

1. **Successor facts** (`exists_succFacts277`, §1): the concrete
   Sub351 successor, with the data its proof already constructs but
   does not export: a Bertrand prime `p ∈ (2N, 4N]`, successor box
   side `N' 0 = p ≤ 4N`, `|A'| = |A|` (via Sub351's `x'.2` analysis:
   `x'.2 = 1` makes the translate-back piece empty, contradicting the
   positive gain, so `x'.2 = 0` and the piece is all of `S`), and
   density `μ' ∈ [μ/4, μ/2)` (in fact `μ' = |A|/p`, `μ = |A|/N`).
   Extraction from an *abstract* `StepProps275` successor is
   `succFacts_of_step275277`: `StepProps275` alone gives only the
   lower bound `μ/4 ≤ μ'`; the upper bound and `|A'| = |A|` need the
   concrete `p`/card data, which is stated as hypotheses there.
   Note: in-tree `box261` for `Fin 1` has card `N` (`card_box261_one274`,
   `Sub345`), **not** `N+1`; the ratio is `N/p ∈ [1/4, 1/2)`.
2. **Iteration + diagonal termination** (`rank1_iter277`, §3): a weak
   chain (`WeakSucc277` steps, `Rank1Chain277 j`), along which
   `|A_j| = |A_0|`, `N_j ≤ 4^j·N_0`, `μ_0/4^j ≤ μ_j ≤ μ_0/2^j`,
   `midCount261 A_j ≤ midCount261 A_0`, and the shifted density bound
   `2^{-(d0+2j)} ≤ μ_j` holds (so the successor construction can be
   re-applied at `d0 + 2j`). After the minimal
   `J` with `μ_0|A_0|/2 ≤ 2^J` steps, the endpoint is diagonal
   (`μ_J|A_J| ≤ 2`), hence `ManyProps275` (κ = 1/18 form,
   `many275_of_small275`, Sub351/Sub340; `ManyProps275` is definitionally
   the Sub340 `ManyProps273` shape, `many275_eq_many273277`).
   Regimes `μ ≥ 3/4` and diagonal are terminal at `j = 0`, as in Sub351.

## Exponent accounting (conditional — read the report)

The number of weak steps is `(J:ℝ) ≤ logb₂(max (μ₀|A₀|/2) 1) + 1`
(proved). Absorbing the shifted density parameter `d0 + 2J` into
`C·(ℓ+2)^12` (`ℓ ≥ 0`, `d0 + 2 ≤ 3ℓ/log 2` as in Sub342
`final_arith270`) is proved **conditionally** on the explicit input
`(J:ℝ) ≤ ℓ + d0` (`exponent_absorb277`, `rank1_iter_exponent277`):
then `d0 + 2J + 2 ≤ (9/log 2 + 3)(ℓ + 2)`, hence
`(d0 + 2J + 2)^12 ≤ (9/log 2 + 3)^12 · (ℓ + 2)^12`.
This input is **not** discharged here, and the report gives a regime
(`μ₀ ∈ (1/2, 3/4)`, `|A₀| ≈ μ₀M` large) where it fails
(`J ≈ log₂|T|` while `ℓ, d0` stay bounded): there the weak iteration
alone does not absorb the exponent, and the strong route (§4) is
needed. No unconditional exponent absorption is claimed.

## Rank-1 branch replacement (§4)

`step270_rank1_iter277`: for a rank-1 configuration, either a genuine
`StepProps270` successor (strong route: `RothInput271`, Sub329, in the
regime `μ ≤ 1/2`), or `ManyProps275` **at the initial config**
(diagonal / `μ ≥ 3/4` / Roth many-branch), or an explicit weak chain
to a terminal config satisfying `ManyProps275` (the `μ > 1/2` output
of the iteration theorem; in the remaining `1/2 < μ < 3/4` regime the
strong companion input of Sub340 would replace this). The terminal
`ManyProps275` is at the *endpoint* config, not at the initial one:
it does **not** transfer back to `ManyProps270` of the initial config
(μ decreases along the chain while midCount is only monotone), so
consumption in the greedy chain requires the amended global iteration
(`TerminalAt275` form, shifted density `2^{-(d0+2j)} ≤ μ_j`), not a
one-step `step270` branch. `hRank1Branch277` (§4) is the one-step
branch `ManyProps275 ∨ ∃ StepProps270` modulo the strong inputs
`RothInput271` + normalised (iii-W270) `W270Span271` +
`Rank1RealizePack273` (the `hRank1Form275_of_strong275` inputs of
Sub351, with `StepProps269` converted to `StepProps270`).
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
open Erdos787Analytic.Sub351Rank1Form

namespace Erdos787Analytic.Sub359Rank1Iter

/-! ## §0. Notation and pure arithmetic helpers -/

/-- Rank-1 density shorthand: `μ = |A| / |box261 Ns|`. -/
noncomputable def mu277 (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) : ℝ :=
  density261 A (box261 Ns)

/-- For `Fin 1`, `|box261 Ns| = Ns 0`, so `μ = |A| / Ns 0`
(Sub345 `card_box261_one274`). -/
theorem mu277_eq_div277 (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) :
    mu277 Ns A = (A.card : ℝ) / (Ns 0 : ℝ) := by
  unfold mu277 density261
  rw [card_box261_one274]

/-- **Density ratio arithmetic.** If `p ∈ (2N, 4N]` and `a ≥ 0`, then
`a/p ∈ [ (1/4)(a/N), (1/2)(a/N) ]`, with strict upper bound if `a > 0`:
`N/p ∈ [1/4, 1/2)`. -/
theorem ratio_bounds277 {a N p : ℝ} (hN : 0 < N) (ha : 0 ≤ a)
    (hgt : 2 * N < p) (hle : p ≤ 4 * N) :
    (1 / 4 : ℝ) * (a / N) ≤ a / p ∧ a / p ≤ (1 / 2 : ℝ) * (a / N) ∧
      (0 < a → a / p < (1 / 2 : ℝ) * (a / N)) := by
  have hp : 0 < p := by linarith
  have hμnn : 0 ≤ a / N := div_nonneg ha hN.le
  have hratio_ge : (1 / 4 : ℝ) ≤ N / p := by
    rw [le_div_iff₀ hp]
    linarith [hle]
  have hratio_lt : N / p < (1 / 2 : ℝ) := by
    rw [div_lt_iff₀ hp]
    linarith [hgt]
  have heq : a / p = (a / N) * (N / p) := by
    field_simp [hN.ne', hp.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    calc (1 / 4 : ℝ) * (a / N) ≤ (N / p) * (a / N) :=
          mul_le_mul_of_nonneg_right hratio_ge hμnn
      _ = (a / N) * (N / p) := by ring
  · rw [heq]
    calc (a / N) * (N / p) ≤ (a / N) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hratio_lt.le hμnn
      _ = (1 / 2 : ℝ) * (a / N) := by ring
  · intro ha0
    have hμpos : 0 < a / N := div_pos ha0 hN
    rw [heq]
    calc (a / N) * (N / p) < (a / N) * (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left hratio_lt hμpos
      _ = (1 / 2 : ℝ) * (a / N) := by ring

/-- **Shifted density bound, iterated.** `2^{-(d0 + 2j)} = 2^{-d0} / 4^j`
(Sub351 `two_rpow_neg_add_two275`, iterated). -/
theorem two_rpow_neg_add_two_mul277 (d0 : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) = (2 : ℝ) ^ (-d0) / (4 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hexp : -(d0 + 2 * (((j + 1 : ℕ)) : ℝ)) = -((d0 + 2 * (j : ℝ)) + 2) := by
      push_cast
      ring
    rw [hexp, two_rpow_neg_add_two275, ih, pow_succ]
    have h4 : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp

/-! ## §1. Successor facts: extraction and strengthened existence -/

/-- **Extraction of successor facts from a concrete `StepProps275`
successor.** Given a `StepProps275` successor `⟨1, Ns', A'⟩` together
with the concrete prime-box data `Ns' 0 = p ∈ (2N, 4N]` and
`|A'| = |A|` (which `StepProps275` alone does not provide), conclude:
`N' ≤ 4N`, `|A'| = |A|`, and `μ' ∈ [μ/4, μ/2]` (strict `μ' < μ/2` if
`|A| > 0`). The lower bound `μ/4 ≤ μ'` is `StepProps275`'s density
clause; the rest is `ratio_bounds277`. -/
theorem succFacts_of_step275277 {K63 : ℕ} {Csize C10 Cd2 Cr d0 : ℝ}
    {Ns Ns' : Fin 1 → ℕ} {A A' : Finset (Fin 1 → ℤ)} {p : ℕ}
    (hstep : StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ ⟨1, Ns', A'⟩)
    (hNpos : 0 < Ns 0) (hpgt : 2 * Ns 0 < p) (hple : p ≤ 4 * Ns 0)
    (hp' : Ns' 0 = p) (hcard : A'.card = A.card) :
    Ns' 0 ≤ 4 * Ns 0 ∧ A'.card = A.card ∧
      (1 / 4 : ℝ) * mu277 Ns A ≤ mu277 Ns' A' ∧
      mu277 Ns' A' ≤ (1 / 2 : ℝ) * mu277 Ns A ∧
      (0 < A.card → mu277 Ns' A' < (1 / 2 : ℝ) * mu277 Ns A) := by
  have hcardR : (A'.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
  have hratio := ratio_bounds277 (a := (A.card : ℝ)) (N := (Ns 0 : ℝ))
    (p := (p : ℝ)) (by exact_mod_cast hNpos) (Nat.cast_nonneg _)
    (by exact_mod_cast hpgt) (by exact_mod_cast hple)
  have hμ' : mu277 Ns' A' = (A.card : ℝ) / (p : ℝ) := by
    rw [mu277_eq_div277, hp', hcardR]
  have hμ : mu277 Ns A = (A.card : ℝ) / (Ns 0 : ℝ) := mu277_eq_div277 Ns A
  refine ⟨by rw [hp']; exact hple, hcard, ?_, ?_, ?_⟩
  · show (1 / 4 : ℝ) * density261 A (box261 Ns)
      ≤ density261 A' (box261 Ns')
    exact hstep.2.1
  · rw [hμ', hμ]
    exact hratio.2.1
  · intro hA
    rw [hμ', hμ]
    exact hratio.2.2 (by exact_mod_cast hA)

/-- **Strengthened amended successor, with facts.** Sub351
`exists_step275_of_config275` (same proof: Sub345 prime realisation,
Sub332 gain, packaging, `x'.2` analysis), additionally exporting the
prime `p ∈ (2N, 4N]`, `Ns' 0 = p`, `|A'| = |A|`, and
`μ' ∈ [μ/4, μ/2)` (strict upper bound from `A` nonempty). Modulo the
record sign hypotheses `0 ≤ C10, Cd2, Cr` only; every density regime
(including diagonal and `μ ≥ 3/4`). -/
theorem exists_succFacts277 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ (p : ℕ) (Ns' : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
      p.Prime ∧ 2 * Ns 0 < p ∧ p ≤ 4 * Ns 0 ∧ Ns' 0 = p ∧
      A' ⊆ box261 Ns' ∧ A'.card = A.card ∧
      midCount261 A' ≤ midCount261 A ∧
      StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ ⟨1, Ns', A'⟩ ∧
      (1 / 4 : ℝ) * mu277 Ns A ≤ mu277 Ns' A' ∧
      mu277 Ns' A' ≤ (1 / 2 : ℝ) * mu277 Ns A ∧
      mu277 Ns' A' < (1 / 2 : ℝ) * mu277 Ns A := by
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
  -- `x'.2` case analysis (Sub351): the gained centre has `x'.2 = 0`.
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
  have hcardNat : A'.card = A.card := by exact_mod_cast hcardA'
  have hatt : tt 0 = p := by
    have hboxR : ((box261 tt).card : ℝ) = (p : ℝ) := by
      rw [hboxcard, hB'card]
    rw [card_box261_one274] at hboxR
    exact_mod_cast hboxR
  -- Density at factor 1/4: `density' = |A|/p = 2β ≥ μ/4` (Sub351).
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
  have hstep275 : StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ ⟨1, tt, A'⟩ := by
    refine ⟨hAsub, ?_, ?_, ?_, ?_⟩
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
  have hfact := succFacts_of_step275277 hstep275 hNpos hpgt hple hatt hcardNat
  exact ⟨p, tt, A', hpprime, hpgt, hple, hatt, hAsub, hcardNat, hmid,
    hstep275, hfact.2.2.1, hfact.2.2.2.1,
    hfact.2.2.2.2 (Finset.card_pos.mpr hAne)⟩

/-! ## §2. Weak chain predicate and its invariant bounds -/

/-- One weak (β-scale) rank-1 step, with successor facts: subset,
equal cardinality, box side in `(2N, 4N]`, midpoint monotonicity. -/
def WeakSucc277 (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ))
    (Ns' : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)) : Prop :=
  A ⊆ box261 Ns ∧ A' ⊆ box261 Ns' ∧ A'.card = A.card ∧
    2 * Ns 0 < Ns' 0 ∧ Ns' 0 ≤ 4 * Ns 0 ∧ midCount261 A' ≤ midCount261 A

/-- Density bounds along one weak step (`|A'| = |A|`, `N' ∈ (2N, 4N]`):
`μ/4 ≤ μ' ≤ μ/2`, strict upper bound if `|A| > 0`. -/
theorem weakSucc_mu_bounds277 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    {Ns' : Fin 1 → ℕ} {A' : Finset (Fin 1 → ℤ)}
    (h : WeakSucc277 Ns A Ns' A') (hN : 0 < Ns 0) :
    (1 / 4 : ℝ) * mu277 Ns A ≤ mu277 Ns' A' ∧
      mu277 Ns' A' ≤ (1 / 2 : ℝ) * mu277 Ns A ∧
      (0 < A.card → mu277 Ns' A' < (1 / 2 : ℝ) * mu277 Ns A) := by
  obtain ⟨_hsub, _hsub', hcard, hgt, hle, _hmid⟩ := h
  have hcardR : (A'.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
  have hratio := ratio_bounds277 (a := (A.card : ℝ)) (N := (Ns 0 : ℝ))
    (p := (Ns' 0 : ℝ)) (by exact_mod_cast hN) (Nat.cast_nonneg _)
    (by exact_mod_cast hgt) (by exact_mod_cast hle)
  rw [mu277_eq_div277 Ns A, mu277_eq_div277 Ns' A', hcardR]
  exact ⟨hratio.1, hratio.2.1, fun hA => hratio.2.2 (by exact_mod_cast hA)⟩

/-- A chain of `j` weak rank-1 steps from `(Ns0, A0)` to `(Nsj, Aj)`,
defined by recursion on `j`. -/
def Rank1Chain277 : ℕ → (Fin 1 → ℕ) → Finset (Fin 1 → ℤ) →
    (Fin 1 → ℕ) → Finset (Fin 1 → ℤ) → Prop
  | 0, Ns0, A0, Nsj, Aj => Nsj = Ns0 ∧ Aj = A0 ∧ A0 ⊆ box261 Ns0
  | (j + 1), Ns0, A0, Nsj, Aj =>
      ∃ Nsm Am, Rank1Chain277 j Ns0 A0 Nsm Am ∧ WeakSucc277 Nsm Am Nsj Aj

theorem chain277_zero {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)} :
    Rank1Chain277 0 Ns0 A0 Nsj Aj ↔
      Nsj = Ns0 ∧ Aj = A0 ∧ A0 ⊆ box261 Ns0 :=
  Iff.rfl

theorem chain277_succ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)} :
    Rank1Chain277 (j + 1) Ns0 A0 Nsj Aj ↔
      ∃ Nsm Am, Rank1Chain277 j Ns0 A0 Nsm Am ∧ WeakSucc277 Nsm Am Nsj Aj :=
  Iff.rfl

theorem chain_card277 : ∀ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
    Rank1Chain277 j Ns0 A0 Nsj Aj → Aj.card = A0.card := by
  intro j
  induction j with
  | zero =>
    intro Ns0 A0 Nsj Aj h
    rw [(chain277_zero.mp h).2.1]
  | succ j ih =>
    intro Ns0 A0 Nsj Aj h
    obtain ⟨Nsm, Am, hchain, hstep⟩ := chain277_succ.mp h
    rw [hstep.2.2.1, ih hchain]

theorem chain_sub277 : ∀ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
    Rank1Chain277 j Ns0 A0 Nsj Aj → Aj ⊆ box261 Nsj := by
  intro j
  induction j with
  | zero =>
    intro Ns0 A0 Nsj Aj h
    obtain ⟨hN, hA, hsub⟩ := chain277_zero.mp h
    rw [hN, hA]
    exact hsub
  | succ j _ih =>
    intro Ns0 A0 Nsj Aj h
    obtain ⟨_Nsm, _Am, _hchain, hstep⟩ := chain277_succ.mp h
    exact hstep.2.1

theorem chain_mid277 : ∀ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
    Rank1Chain277 j Ns0 A0 Nsj Aj → midCount261 Aj ≤ midCount261 A0 := by
  intro j
  induction j with
  | zero =>
    intro Ns0 A0 Nsj Aj h
    rw [(chain277_zero.mp h).2.1]
  | succ j ih =>
    intro Ns0 A0 Nsj Aj h
    obtain ⟨_Nsm, _Am, hchain, hstep⟩ := chain277_succ.mp h
    exact le_trans hstep.2.2.2.2.2 (ih hchain)

theorem chain_N_ge277 : ∀ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
    Rank1Chain277 j Ns0 A0 Nsj Aj →
      (2 : ℝ) ^ j * (Ns0 0 : ℝ) ≤ (Nsj 0 : ℝ) := by
  intro j
  induction j with
  | zero =>
    intro Ns0 A0 Nsj Aj h
    rw [(chain277_zero.mp h).1]
    simp
  | succ j ih =>
    intro Ns0 A0 Nsj Aj h
    obtain ⟨Nsm, _Am, hchain, hstep⟩ := chain277_succ.mp h
    have ihge := ih hchain
    have hgtR : (2 : ℝ) * (Nsm 0 : ℝ) < (Nsj 0 : ℝ) := by
      exact_mod_cast hstep.2.2.2.1
    calc (2 : ℝ) ^ (j + 1) * (Ns0 0 : ℝ)
        = 2 * ((2 : ℝ) ^ j * (Ns0 0 : ℝ)) := by rw [pow_succ]; ring
      _ ≤ 2 * (Nsm 0 : ℝ) := by linarith [ihge]
      _ ≤ (Nsj 0 : ℝ) := hgtR.le

theorem chain_N_le277 : ∀ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
    Rank1Chain277 j Ns0 A0 Nsj Aj →
      (Nsj 0 : ℝ) ≤ (4 : ℝ) ^ j * (Ns0 0 : ℝ) := by
  intro j
  induction j with
  | zero =>
    intro Ns0 A0 Nsj Aj h
    rw [(chain277_zero.mp h).1]
    simp
  | succ j ih =>
    intro Ns0 A0 Nsj Aj h
    obtain ⟨Nsm, _Am, hchain, hstep⟩ := chain277_succ.mp h
    have ihle := ih hchain
    have hleR : (Nsj 0 : ℝ) ≤ 4 * (Nsm 0 : ℝ) := by
      exact_mod_cast hstep.2.2.2.2.1
    calc (Nsj 0 : ℝ) ≤ 4 * (Nsm 0 : ℝ) := hleR
      _ ≤ 4 * ((4 : ℝ) ^ j * (Ns0 0 : ℝ)) := by linarith [ihle]
      _ = (4 : ℝ) ^ (j + 1) * (Ns0 0 : ℝ) := by rw [pow_succ]; ring

theorem chain_mu_ge277 : ∀ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
    0 < Ns0 0 → Rank1Chain277 j Ns0 A0 Nsj Aj →
      mu277 Ns0 A0 / (4 : ℝ) ^ j ≤ mu277 Nsj Aj := by
  intro j
  induction j with
  | zero =>
    intro Ns0 A0 Nsj Aj hN0 h
    obtain ⟨hN, hA, _hsub⟩ := chain277_zero.mp h
    rw [hN, hA]
    simp
  | succ j ih =>
    intro Ns0 A0 Nsj Aj hN0 h
    obtain ⟨Nsm, Am, hchain, hstep⟩ := chain277_succ.mp h
    have hNmid : 0 < Nsm 0 := by
      have hge := chain_N_ge277 hchain
      have hposR : (0 : ℝ) < (2 : ℝ) ^ j * (Ns0 0 : ℝ) :=
        mul_pos (pow_pos (by norm_num) j) (by exact_mod_cast hN0)
      have : (0 : ℝ) < (Nsm 0 : ℝ) := lt_of_lt_of_le hposR hge
      exact_mod_cast this
    have ihge := ih hN0 hchain
    have hstepg := (weakSucc_mu_bounds277 hstep hNmid).1
    have heq : mu277 Ns0 A0 / (4 : ℝ) ^ (j + 1)
        = (1 / 4 : ℝ) * (mu277 Ns0 A0 / (4 : ℝ) ^ j) := by
      rw [pow_succ]
      have h4 : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp
    rw [heq]
    calc (1 / 4 : ℝ) * (mu277 Ns0 A0 / (4 : ℝ) ^ j)
        ≤ (1 / 4 : ℝ) * mu277 Nsm Am :=
          mul_le_mul_of_nonneg_left ihge (by norm_num)
      _ ≤ mu277 Nsj Aj := hstepg

theorem chain_mu_le277 : ∀ {j : ℕ} {Ns0 : Fin 1 → ℕ} {A0 : Finset (Fin 1 → ℤ)}
    {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
    0 < Ns0 0 → Rank1Chain277 j Ns0 A0 Nsj Aj →
      mu277 Nsj Aj ≤ mu277 Ns0 A0 / (2 : ℝ) ^ j := by
  intro j
  induction j with
  | zero =>
    intro Ns0 A0 Nsj Aj hN0 h
    obtain ⟨hN, hA, _hsub⟩ := chain277_zero.mp h
    rw [hN, hA]
    simp
  | succ j ih =>
    intro Ns0 A0 Nsj Aj hN0 h
    obtain ⟨Nsm, Am, hchain, hstep⟩ := chain277_succ.mp h
    have hNmid : 0 < Nsm 0 := by
      have hge := chain_N_ge277 hchain
      have hposR : (0 : ℝ) < (2 : ℝ) ^ j * (Ns0 0 : ℝ) :=
        mul_pos (pow_pos (by norm_num) j) (by exact_mod_cast hN0)
      have : (0 : ℝ) < (Nsm 0 : ℝ) := lt_of_lt_of_le hposR hge
      exact_mod_cast this
    have ihle := ih hN0 hchain
    have hsteple := (weakSucc_mu_bounds277 hstep hNmid).2.1
    have heq : mu277 Ns0 A0 / (2 : ℝ) ^ (j + 1)
        = (1 / 2 : ℝ) * (mu277 Ns0 A0 / (2 : ℝ) ^ j) := by
      rw [pow_succ]
      have h2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp
    rw [heq]
    calc mu277 Nsj Aj ≤ (1 / 2 : ℝ) * mu277 Nsm Am := hsteple
      _ ≤ (1 / 2 : ℝ) * (mu277 Ns0 A0 / (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left ihle (by norm_num)

/-- Shifted density bound along a chain: `2^{-(d0+2j)} ≤ μ_j`
(from `2^{-d0} ≤ μ_0` and `μ_0/4^j ≤ μ_j`). -/
theorem chain_density_ge277 {d0 : ℝ} {j : ℕ} {Ns0 : Fin 1 → ℕ}
    {A0 : Finset (Fin 1 → ℤ)} {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)}
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ mu277 Ns0 A0)
    (hchain : Rank1Chain277 j Ns0 A0 Nsj Aj) :
    (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) ≤ mu277 Nsj Aj := by
  have hNpos : 0 < Ns0 0 :=
    (config_pos274 (show (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0)
      from hdens0)).1
  rw [two_rpow_neg_add_two_mul277]
  calc (2 : ℝ) ^ (-d0) / (4 : ℝ) ^ j ≤ mu277 Ns0 A0 / (4 : ℝ) ^ j := by
        apply div_le_div_of_nonneg_right hdens0
        exact pow_nonneg (by norm_num) j
    _ ≤ mu277 Nsj Aj := chain_mu_ge277 hNpos hchain

/-- **Existence of weak chains of every length.** By induction on `j`,
applying `exists_succFacts277` at the shifted parameter `d0 + 2j`
(`chain_density_ge277`). -/
theorem exists_chain277 {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hdens : (2 : ℝ) ^ (-d0) ≤ mu277 Ns A) (j : ℕ) :
    ∃ Nsj Aj, Rank1Chain277 j Ns A Nsj Aj := by
  induction j with
  | zero =>
    exact ⟨Ns, A, chain277_zero.mpr ⟨rfl, rfl, hsub⟩⟩
  | succ j ih =>
    obtain ⟨Nsm, Am, hchain⟩ := ih
    have hsubm : Am ⊆ box261 Nsm := chain_sub277 hchain
    have hdensm : (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) ≤ mu277 Nsm Am :=
      chain_density_ge277 hdens hchain
    have hdnn : 0 ≤ d0 + 2 * (j : ℝ) := by
      have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    obtain ⟨p, Nsj, Aj, _hpprime, hpgt, hple, hp', hsub', hcard, hmid,
      _hstep, _hlo, _hle, _hlt⟩ :=
      exists_succFacts277 (K63 := 0) (Csize := Csize) hC10 hCd2 hCr hdnn hsubm
        (show (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) ≤ density261 Am (box261 Nsm)
          from hdensm)
    have hweak : WeakSucc277 Nsm Am Nsj Aj :=
      ⟨hsubm, hsub', hcard, by rw [hp']; exact hpgt,
        by rw [hp']; exact hple, hmid⟩
    exact ⟨Nsj, Aj, chain277_succ.mpr ⟨Nsm, Am, hchain, hweak⟩⟩

/-! ## §3. Diagonal termination: the iteration lemma -/

/-- `ManyProps275` (Sub351, κ = 1/18) is the Sub340 `ManyProps273`
shape (identical formula). -/
theorem many275_eq_many273277 {Cprog : ℝ} {c : Cfg265} :
    ManyProps275 (Cprog := Cprog) c ↔
      Erdos787Analytic.Sub340Rank1High.ManyProps273 (Cprog := Cprog) c :=
  Iff.rfl

/-- **Rank-1 iteration lemma.** From a rank-1 configuration with
`2^{-d0} ≤ μ_0`, there is a weak chain of length `j` to a terminal
configuration `(Nsj, Aj)` with `ManyProps275` (κ = 1/18), where
`|A_j| = |A_0|`, `μ_0/4^j ≤ μ_j ≤ μ_0/2^j`, `N_j ≤ 4^j·N_0`,
`2^{-(d0+2j)} ≤ μ_j`, `midCount261 A_j ≤ midCount261 A_0`, and
`(j:ℝ) ≤ logb₂(max (μ_0|A_0|/2) 1) + 1`. Regimes `μ_0 ≥ 3/4` and
diagonal `μ_0|A_0| ≤ 2` terminate at `j = 0`; otherwise `j` is the
minimal length with `μ_0|A_0|/2 ≤ 2^j`, at which the endpoint is
diagonal. Modulo record signs `0 ≤ C10, Cd2, Cr` only. -/
theorem rank1_iter277 {Cprog Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hdens : (2 : ℝ) ^ (-d0) ≤ mu277 Ns A) :
    ∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
      Rank1Chain277 j Ns A Nsj Aj ∧ Aj ⊆ box261 Nsj ∧
      Aj.card = A.card ∧
      mu277 Ns A / (4 : ℝ) ^ j ≤ mu277 Nsj Aj ∧
      mu277 Nsj Aj ≤ mu277 Ns A / (2 : ℝ) ^ j ∧
      (Nsj 0 : ℝ) ≤ (4 : ℝ) ^ j * (Ns 0 : ℝ) ∧
      (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) ≤ mu277 Nsj Aj ∧
      midCount261 Aj ≤ midCount261 A ∧
      ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
      (j : ℝ) ≤ Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 := by
  have hNpos : 0 < Ns 0 :=
    (config_pos274 (show (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)
      from hdens)).1
  have hjbound0 : ((0 : ℕ) : ℝ) ≤
      Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 := by
    have hlognn : 0 ≤ Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) :=
      Real.logb_nonneg (by norm_num) (le_max_right _ _)
    simp only [Nat.cast_zero]
    linarith
  -- Assemble the conclusion from a chain + endpoint many bound + step bound.
  have hpack : ∀ {j : ℕ} {Nsj : Fin 1 → ℕ} {Aj : Finset (Fin 1 → ℤ)},
      Rank1Chain277 j Ns A Nsj Aj →
      ManyPropsWeak (1 / 18) ⟨1, Nsj, Aj⟩ →
      (j : ℝ) ≤ Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 →
      ∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
        Rank1Chain277 j Ns A Nsj Aj ∧ Aj ⊆ box261 Nsj ∧
        Aj.card = A.card ∧
        mu277 Ns A / (4 : ℝ) ^ j ≤ mu277 Nsj Aj ∧
        mu277 Nsj Aj ≤ mu277 Ns A / (2 : ℝ) ^ j ∧
        (Nsj 0 : ℝ) ≤ (4 : ℝ) ^ j * (Ns 0 : ℝ) ∧
        (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) ≤ mu277 Nsj Aj ∧
        midCount261 Aj ≤ midCount261 A ∧
        ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
        (j : ℝ) ≤ Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 := by
    intro j Nsj Aj hchain hmany hjb
    exact ⟨j, Nsj, Aj, hchain, chain_sub277 hchain, chain_card277 hchain,
      chain_mu_ge277 hNpos hchain, chain_mu_le277 hNpos hchain,
      chain_N_le277 hchain, chain_density_ge277 hdens hchain,
      chain_mid277 hchain, manyProps275_rank1_iff275.mpr hmany, hjb⟩
  by_cases h3q : (3 / 4 : ℝ) ≤ mu277 Ns A
  · -- Regime `μ ≥ 3/4`: terminal at `j = 0` (Sub351).
    refine hpack (chain277_zero.mpr ⟨rfl, rfl, hsub⟩) ?_ hjbound0
    exact many275_of_ge_three_quarter275 hsub
      (show (3 / 4 : ℝ) ≤ density261 A (box261 Ns) from h3q)
  · by_cases hsmall : mu277 Ns A * (A.card : ℝ) ≤ 2
    · -- Diagonal regime: terminal at `j = 0` (Sub351/Sub340).
      refine hpack (chain277_zero.mpr ⟨rfl, rfl, hsub⟩) ?_ hjbound0
      exact many275_of_small275
        (show density261 A (box261 Ns) * (A.card : ℝ) ≤ 2 from hsmall)
    · -- Non-diagonal: minimal `J` with `μ₀|A₀|/2 ≤ 2^J`.
      have hgt2 : (2 : ℝ) < mu277 Ns A * (A.card : ℝ) := not_le.mp hsmall
      have hex : ∃ J : ℕ, mu277 Ns A * (A.card : ℝ) / 2 ≤ (2 : ℝ) ^ J := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
          (mu277 Ns A * (A.card : ℝ) / 2) (show (1 : ℝ) < 2 by norm_num)
        exact ⟨n, hn.le⟩
      set J := Nat.find hex with hJdef
      have hJspec : mu277 Ns A * (A.card : ℝ) / 2 ≤ (2 : ℝ) ^ J :=
        Nat.find_spec hex
      have hJne : J ≠ 0 := by
        intro hJ0
        rw [hJ0] at hJspec
        simp only [pow_zero] at hJspec
        linarith [hgt2, hJspec]
      have hJbound : (J : ℝ) ≤
          Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 := by
        have hXgt1 : (1 : ℝ) < mu277 Ns A * (A.card : ℝ) / 2 := by linarith
        rw [max_eq_left hXgt1.le]
        have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJne
        have hmin := Nat.find_min hex (show J - 1 < J by omega)
        have hlt : (2 : ℝ) ^ (J - 1) < mu277 Ns A * (A.card : ℝ) / 2 :=
          lt_of_not_ge hmin
        have hlogle := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
          (pow_pos (by norm_num : (0 : ℝ) < 2) (J - 1)) hlt.le
        have hlogpow : Real.logb 2 ((2 : ℝ) ^ (J - 1)) = ((J - 1 : ℕ) : ℝ) := by
          simp [Real.logb_pow, Real.logb_self_eq_one
            (show (1 : ℝ) < 2 by norm_num)]
        rw [hlogpow] at hlogle
        have hcast : (((J - 1 : ℕ)) : ℝ) = (J : ℝ) - 1 := by
          rw [Nat.cast_sub hJ1]
          simp
        rw [hcast] at hlogle
        linarith
      obtain ⟨Nsj, Aj, hchain⟩ :=
        exists_chain277 (Csize := Csize) hC10 hCd2 hCr hd0 hsub hdens J
      have hmany : ManyPropsWeak (1 / 18) ⟨1, Nsj, Aj⟩ := by
        have hcardR : (Aj.card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast chain_card277 hchain
        have hmu := chain_mu_le277 hNpos hchain
        have hdiag : mu277 Nsj Aj * (Aj.card : ℝ) ≤ 2 := by
          calc mu277 Nsj Aj * (Aj.card : ℝ)
              = mu277 Nsj Aj * (A.card : ℝ) := by rw [hcardR]
            _ ≤ (mu277 Ns A / (2 : ℝ) ^ J) * (A.card : ℝ) :=
                mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
            _ = (mu277 Ns A * (A.card : ℝ)) / (2 : ℝ) ^ J := by ring
            _ ≤ 2 := by
                rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) J)]
                linarith [hJspec]
        exact many275_of_small275
          (show density261 Aj (box261 Nsj) * (Aj.card : ℝ) ≤ 2 from hdiag)
      exact hpack hchain hmany hJbound

/-! ## §4. Exponent absorption (conditional) and branch replacement -/

/-- **Pure exponent arithmetic.** Given `(j:ℝ) ≤ ℓ + d0` and
`d0 + 2 ≤ 3ℓ/log 2` (the `final_arith270` relation, Sub342), the
shifted base satisfies `d0 + 2j + 2 ≤ (9/log 2 + 3)(ℓ + 2)`, hence
`(d0 + 2j + 2)^12 ≤ (9/log 2 + 3)^12 · (ℓ + 2)^12`. The hypothesis
`(j:ℝ) ≤ ℓ + d0` is **assumed**, not discharged (see report). -/
theorem exponent_absorb277 {d0 ℓ : ℝ} {j : ℕ}
    (hd0 : 0 ≤ d0) (hℓ : 0 ≤ ℓ) (hj : (j : ℝ) ≤ ℓ + d0)
    (hd0ℓ : d0 + 2 ≤ 3 * ℓ / Real.log 2) :
    (d0 + 2 * (j : ℝ) + 2) ^ 12
      ≤ ((9 / Real.log 2 + 3) ^ 12) * (ℓ + 2) ^ 12 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hBnn : (0 : ℝ) ≤ d0 + 2 * (j : ℝ) + 2 := by linarith
  have hd0le : d0 ≤ 3 * ℓ / Real.log 2 := by linarith [hd0ℓ]
  have hbase : d0 + 2 * (j : ℝ) + 2 ≤ (9 / Real.log 2 + 3) * (ℓ + 2) := by
    have hterm1 : 2 * (j : ℝ) ≤ 2 * (ℓ + d0) := by linarith [hj]
    calc d0 + 2 * (j : ℝ) + 2 ≤ 3 * d0 + 2 * ℓ + 2 := by linarith [hterm1]
      _ ≤ 3 * (3 * ℓ / Real.log 2) + 2 * ℓ + 2 := by linarith [hd0le]
      _ ≤ (9 / Real.log 2 + 3) * (ℓ + 2) := by
          have heq : (9 / Real.log 2 + 3) * (ℓ + 2)
              = 3 * (3 * ℓ / Real.log 2) + 2 * ℓ + 2
                + (ℓ + 18 / Real.log 2 + 4) := by ring
          rw [heq]
          have hnn : (0 : ℝ) ≤ 18 / Real.log 2 :=
            div_nonneg (by norm_num) hlog2pos.le
          linarith [hℓ, hnn]
  calc (d0 + 2 * (j : ℝ) + 2) ^ 12
      ≤ ((9 / Real.log 2 + 3) * (ℓ + 2)) ^ 12 :=
        pow_le_pow_left₀ hBnn hbase 12
    _ = ((9 / Real.log 2 + 3) ^ 12) * (ℓ + 2) ^ 12 := by rw [mul_pow]

/-- **Iteration + exponent absorption, conditional.** Under
`d0 + 2 ≤ 3ℓ/log 2` and the explicit step-bound input
`logb₂(max (μ₀|A₀|/2) 1) + 1 ≤ ℓ + d0`, the `rank1_iter277` endpoint
satisfies `(d0 + 2j + 2)^12 ≤ (9/log 2 + 3)^12 · (ℓ + 2)^12`. -/
theorem rank1_iter_exponent277 {Cprog Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 ℓ : ℝ} (hd0 : 0 ≤ d0) (hℓ : 0 ≤ ℓ)
    (hd0ℓ : d0 + 2 ≤ 3 * ℓ / Real.log 2)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hdens : (2 : ℝ) ^ (-d0) ≤ mu277 Ns A)
    (hloginput : Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1
      ≤ ℓ + d0) :
    ∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
      Rank1Chain277 j Ns A Nsj Aj ∧
      ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
      Aj.card = A.card ∧
      mu277 Ns A / (4 : ℝ) ^ j ≤ mu277 Nsj Aj ∧
      (Nsj 0 : ℝ) ≤ (4 : ℝ) ^ j * (Ns 0 : ℝ) ∧
      (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) ≤ mu277 Nsj Aj ∧
      (j : ℝ) ≤ ℓ + d0 ∧
      (d0 + 2 * (j : ℝ) + 2) ^ 12
        ≤ ((9 / Real.log 2 + 3) ^ 12) * (ℓ + 2) ^ 12 := by
  obtain ⟨j, Nsj, Aj, hchain, _hsub', hcard, hmu_ge, _hmu_le, hNle,
    hdensj, _hmid, hmany, hjbound⟩ :=
    rank1_iter277 (Cprog := Cprog) (Csize := Csize) hC10 hCd2 hCr hd0
      hsub hdens
  have hjℓ : (j : ℝ) ≤ ℓ + d0 := le_trans hjbound hloginput
  exact ⟨j, Nsj, Aj, hchain, hmany, hcard, hmu_ge, hNle, hdensj, hjℓ,
    exponent_absorb277 hd0 hℓ hjℓ hd0ℓ⟩

/-- A genuine `StepProps269` successor (Sub322, density
`(1+1/1024)μ`) is a `StepProps270` successor (Sub342; `loss270 =
loss269` definitionally, Sub351 `loss270_eq_loss269275`). -/
theorem step270_of_step269277 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ}
    {c c' : Cfg265}
    (h : Erdos787Analytic.Sub322KmRecord2.StepProps269 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c') :
    Erdos787Analytic.Sub342Capstone2.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c' := by
  obtain ⟨hsub, hdens, hrank, hsize, hmid⟩ := h
  refine ⟨hsub, hdens, hrank, ?_, hmid⟩
  show (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ)
  rw [loss270_eq_loss269275]
  exact hsize

/-- **Amended one-step rank-1 branch `Rank1Branch277`**: the Sub342
`step270` rank-1 consumption shape with `ManyProps270` weakened to
κ = 1/18 (`ManyProps275` = `ManyProps273` shape) and the successor
disjunct at the original `StepProps270` density `(1+1/1024)μ`. -/
def Rank1Branch277 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ManyProps275 (Cprog := Cprog) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **Pointwise strong branch.** Modulo `RothInput271` (Sub329,
`μ ≤ 1/2`), normalised (iii-W270) `W270Span271` and
`Rank1RealizePack273` (Sub340, `μ > 1/2`) — exactly the inputs of
Sub351 `hRank1Form275_of_strong275` — a rank-1 configuration gives
`ManyProps275` at the initial config or a genuine `StepProps270`
successor. -/
theorem rank1_branch_strong277 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G))
    (hRealize : Erdos787Analytic.Sub340Rank1High.Rank1RealizePack273
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyProps275 (Cprog := Cprog) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
  · have hfield : Erdos787Analytic.Sub329Rank1Fix.Rank1Needed271
        (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) :=
      hRank1Needed271_of_roth271 hroth
    rcases hfield hd0 hsub hdens hμle with hm | hstep
    · exact Or.inl (manyProps275_rank1_iff275.mpr
        (manyPropsWeak_mono271 (by norm_num) _ hm))
    · obtain ⟨c', hc'⟩ := hstep
      exact Or.inr ⟨c', step270_of_step269277 hc'⟩
  · have hhigh : Erdos787Analytic.Sub340Rank1High.Rank1High273
        (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) :=
      Erdos787Analytic.Sub340Rank1High.hRank1High273 hW270 hRealize
    rcases hhigh hd0 hsub hdens (not_le.mp hμle) with hm | hstep
    · exact Or.inl (manyProps275_rank1_iff275.mpr hm)
    · obtain ⟨c', hc'⟩ := hstep
      exact Or.inr ⟨c', step270_of_step269277 hc'⟩

/-- **`hRank1Branch277` (strong route).** `Rank1Branch277` modulo
`RothInput271` + `W270Span271` + `Rank1RealizePack273`. -/
theorem hRank1Branch277 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G))
    (hRealize : Erdos787Analytic.Sub340Rank1High.Rank1RealizePack273
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)) :
    Rank1Branch277 (K63 := K63) (Cprog := Cprog) (Csize := Csize)
      (C10 := C10) (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens
  exact rank1_branch_strong277 hroth hW270 hRealize hd0 hsub hdens

/-- **`step270_rank1_iter277` (weak route + strong successor).** For a
rank-1 configuration: a genuine `StepProps270` successor (strong
route, `μ ≤ 1/2`, modulo `RothInput271`), or `ManyProps275` at the
initial config (Roth many-branch, `μ ≤ 1/2`), or a weak chain of
length `j` to a terminal config with `ManyProps275`, card/density/box
facts, shifted density bound, and step bound
`(j:ℝ) ≤ logb₂(max (μ|A|/2) 1) + 1` (the `μ > 1/2` output; modulo
record signs only). The third disjunct's `ManyProps275` is at the
terminal config — see the header on consumption. -/
theorem step270_rank1_iter277 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    (∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') ∨
      ManyProps275 (Cprog := Cprog) ⟨1, Ns, A⟩ ∨
      ∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
        Rank1Chain277 j Ns A Nsj Aj ∧
        ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
        Aj.card = A.card ∧
        mu277 Ns A / (4 : ℝ) ^ j ≤ mu277 Nsj Aj ∧
        (Nsj 0 : ℝ) ≤ (4 : ℝ) ^ j * (Ns 0 : ℝ) ∧
        (2 : ℝ) ^ (-(d0 + 2 * (j : ℝ))) ≤ mu277 Nsj Aj ∧
        (j : ℝ) ≤ Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 := by
  by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
  · have hfield : Erdos787Analytic.Sub329Rank1Fix.Rank1Needed271
        (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) :=
      hRank1Needed271_of_roth271 hroth
    rcases hfield hd0 hsub hdens hμle with hm | hstep
    · exact Or.inr (Or.inl (manyProps275_rank1_iff275.mpr
        (manyPropsWeak_mono271 (by norm_num) _ hm)))
    · obtain ⟨c', hc'⟩ := hstep
      exact Or.inl ⟨c', step270_of_step269277 hc'⟩
  · obtain ⟨j, Nsj, Aj, hchain, _hsub', hcard, hmu_ge, _hmu_le, hNle,
      hdensj, _hmid, hmany, hjbound⟩ :=
      rank1_iter277 (Cprog := Cprog) (Csize := Csize) hC10 hCd2 hCr hd0
        hsub (show (2 : ℝ) ^ (-d0) ≤ mu277 Ns A from hdens)
    exact Or.inr (Or.inr ⟨j, Nsj, Aj, hchain, hmany, hcard, hmu_ge, hNle,
      hdensj, hjbound⟩)

end Erdos787Analytic.Sub359Rank1Iter

#print axioms Erdos787Analytic.Sub359Rank1Iter.ratio_bounds277
#print axioms Erdos787Analytic.Sub359Rank1Iter.two_rpow_neg_add_two_mul277
#print axioms Erdos787Analytic.Sub359Rank1Iter.succFacts_of_step275277
#print axioms Erdos787Analytic.Sub359Rank1Iter.exists_succFacts277
#print axioms Erdos787Analytic.Sub359Rank1Iter.weakSucc_mu_bounds277
#print axioms Erdos787Analytic.Sub359Rank1Iter.chain_density_ge277
#print axioms Erdos787Analytic.Sub359Rank1Iter.exists_chain277
#print axioms Erdos787Analytic.Sub359Rank1Iter.rank1_iter277
#print axioms Erdos787Analytic.Sub359Rank1Iter.exponent_absorb277
#print axioms Erdos787Analytic.Sub359Rank1Iter.rank1_iter_exponent277
#print axioms Erdos787Analytic.Sub359Rank1Iter.step270_of_step269277
#print axioms Erdos787Analytic.Sub359Rank1Iter.rank1_branch_strong277
#print axioms Erdos787Analytic.Sub359Rank1Iter.hRank1Branch277
#print axioms Erdos787Analytic.Sub359Rank1Iter.step270_rank1_iter277
