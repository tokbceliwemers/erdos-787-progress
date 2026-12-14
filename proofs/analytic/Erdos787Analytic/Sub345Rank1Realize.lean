import Erdos787Analytic.Sub333Rank1Succ
import Erdos787Analytic.Sub329Rank1Fix

/-!
# Sub274: rank-1 prime realisation (corrected `Rank1RealizePack272`)

Scratch only: `C:\Temp\opencode\sub274_rank1realize.lean` (+ report
`C:\Temp\opencode\sub274_rank1realize.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub274_rank1realize.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## What is proved (namespace `Erdos787Analytic.Sub345Rank1Realize`)

Prime embedding (Bertrand, all `N ≥ 1`), order-2 Freiman property of
the cast into `ZMod p × ZMod 2`, the trivial-character setup
`γ ≡ 0`, `Γ = {0}`, `ρ = 2`, `B = univ`, regularity, `coordKer = univ`,
the sign character `χ` on the second factor with
`relCoeff264 S χ = 1` (hence `τ₀ = 1/4` and (iii-Q) tight), a floor
radius `ρ' < 2` with `B' = ker χ`-slice of size `p`, the Bohr size
bound under the record sign hypotheses (`loss269 ≥ 1` at `r = 1`),
and the ∀`x'` Bohr→ℤ-box packaging — all assembled in
`Rank1RealizePack274_proved`.

## Load-bearing correction to Sub333's `Rank1RealizePack272`

The β-identification `|X|/|Bohr(Γ,ρ)| = μ` of Sub333 is **false** for
the prime embedding: here `|X|/|B| = |A|/(2p) ∈ [μ/8, μ/4)`, and
`beta_ne_mu274` proves it is `≠ μ` whenever `μ > 0`.  Hence Sub333's
`exists_step_of_abstract_gain272` cannot be fed (`μ(1+1/64) ≤ dens`
is unavailable; the gain proved here via Sub332
`dens_gain_of_iiiW271` is at the `β`-scale).  The corrected pack
therefore carries β-bounds `μ/8 ≤ β ≤ μ/4`, and
`rank1_weak_successor274` gives the successor density/size/midCount
conclusions at that scale.  See the report for the full obstruction
analysis, including: `Γ = ∅` fails `hdpos` and `floor265 = 0`
(`image_fin0_card_zero274`, `floor265_empty274`); ρ = 2 with a
nontrivial `Γ` is not regular in general; (iii-Q) with `τ₀ ≤ 1/4`
forces `τ₀ = 1/4` and `|X| = |S|` (`tau_eq_quarter_of_Q274`);
packaging forces `|translateBack| ≤ midCount261 A'`
(`card_le_midCount261`); `hBsize` needs sign/loss hypotheses absent
from `Rank1RealizePack272` as stated (`loss269_one_eq274`,
`loss269_one_ge_one274`).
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

namespace Erdos787Analytic.Sub345Rank1Realize

/-! ## §0. The concrete data: cast, trivial family, sign character -/

/-- The trivial character family `γ ≡ 0` on `ZMod p × ZMod 2`.
Its frequency finset is `{0}` (not `∅`: `hdpos` and `floor265` need
`|Γ| ≥ 1`), and `coordKer γ = univ`. -/
noncomputable def gamma274 (p : ℕ) : Fin 1 → AddChar (ZMod p × ZMod 2) ℂ :=
  fun _ => 0

/-- Cast of a rank-1 integer point into `ZMod p × ZMod 2` (second
coordinate `0`, so the sign character below is trivial on the image). -/
def cast274 {p : ℕ} (a : Fin 1 → ℤ) : ZMod p × ZMod 2 :=
  ((a 0 : ZMod p), 0)

/-- The realised set `S = cast(A)`. -/
def S274 {p : ℕ} (A : Finset (Fin 1 → ℤ)) : Finset (ZMod p × ZMod 2) :=
  A.image cast274

/-- Second projection as an additive homomorphism. -/
def sndHom274 (p : ℕ) : (ZMod p × ZMod 2) →+ ZMod 2 where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The sign character of `ZMod 2`: `ε ↦ (-1)^ε.val`. -/
noncomputable def signChar274 : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (by norm_num : (-1 : ℂ) ^ 2 = 1)

/-- The active character `χ` on `ZMod p × ZMod 2`: the sign character
of the second factor.  It is trivial on `S274 A` (second coordinate
`0`), hence `relCoeff264 (S274 (p := p) A) χ = 1`. -/
noncomputable def chi274 (p : ℕ) : AddChar (ZMod p × ZMod 2) ℂ :=
  signChar274.compAddMonoidHom (sndHom274 p)

theorem fin1_eq_zero274 (i : Fin 1) : i = 0 := by
  apply Fin.ext
  show i.val = (0 : Fin 1).val
  simp [Nat.lt_one_iff.mp i.isLt]

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  have hv : z.val < 2 := ZMod.val_lt z
  have hz : z = ((z.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val z).symm
  have hcases : z.val = 0 ∨ z.val = 1 := by omega
  rcases hcases with h | h
  · left
    rw [hz, h]
    simp
  · right
    rw [hz, h]
    simp

theorem chi274_apply {p : ℕ} (y : ZMod p × ZMod 2) :
    chi274 p y = (-1 : ℂ) ^ y.2.val := by
  simp [chi274, signChar274, sndHom274, AddChar.zmodChar_apply]

theorem chi274_eq_one_of_snd_eq_zero {p : ℕ} {y : ZMod p × ZMod 2}
    (h : y.2 = 0) : chi274 p y = 1 := by
  rw [chi274_apply, h]
  simp

theorem chi274_eq_neg_one_of_snd_eq_one {p : ℕ} {y : ZMod p × ZMod 2}
    (h : y.2 = 1) : chi274 p y = -1 := by
  have hv : (1 : ZMod 2).val = 1 := by decide
  rw [chi274_apply, h, hv]
  norm_num

theorem chi274_eq_one_or_neg_one {p : ℕ} (y : ZMod p × ZMod 2) :
    chi274 p y = 1 ∨ chi274 p y = -1 := by
  rcases zmod2_eq_zero_or_one y.2 with h | h
  · exact Or.inl (chi274_eq_one_of_snd_eq_zero h)
  · exact Or.inr (chi274_eq_neg_one_of_snd_eq_one h)

theorem snd_eq_zero_of_chi274_eq_one {p : ℕ} {y : ZMod p × ZMod 2}
    (h : chi274 p y = 1) : y.2 = 0 := by
  rcases zmod2_eq_zero_or_one y.2 with h0 | h1
  · exact h0
  · have hneg := chi274_eq_neg_one_of_snd_eq_one h1
    rw [h] at hneg
    norm_num at hneg

/-! ## §1. Prime choice and rank-1 box facts -/

/-- Bertrand at `2N`: a prime `p ∈ (2N, 4N]` for every `N ≥ 1`
(no small-`N` exception is needed). -/
theorem exists_prime_gt_two_mul_le_four_mul274 {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N := by
  obtain ⟨p, hpprime, hplt, hple⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hpprime, hplt, by omega⟩

theorem card_box261_one274 (Ns : Fin 1 → ℕ) :
    (box261 Ns).card = Ns 0 := by
  simp [card_box261]

/-- From `2^{-d0} ≤ μ` alone: `Ns 0 > 0` and `A` nonempty. -/
theorem config_pos274 {d0 : ℝ} {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    0 < Ns 0 ∧ A.Nonempty := by
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  constructor
  · by_contra hN
    push_neg at hN
    have hN0 : Ns 0 = 0 := by omega
    have hμ0 : density261 A (box261 Ns) = 0 := by
      unfold density261
      rw [card_box261_one274, hN0]
      simp
    linarith
  · by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hμ0 : density261 A (box261 Ns) = 0 := by
      unfold density261
      rw [hA]
      simp
    linarith

/-! ## §2. Cast injectivity and order-2 Freiman property -/

/-- `(Q : ℤ) ∣ d` and `|d| < Q` imply `d = 0` (TuranConflict's lemma,
restated locally). -/
theorem int_eq_zero_of_natCast_dvd_of_abs_lt274 {Q : ℕ} {d : ℤ}
    (h : (Q : ℤ) ∣ d) (hd : |d| < (Q : ℤ)) : d = 0 := by
  have h2 : d.natAbs < Q := by
    have hd' := hd
    rw [← Int.natCast_natAbs] at hd'
    exact_mod_cast hd'
  have h3 : Q ∣ d.natAbs := by
    have h4 := Int.natAbs_dvd_natAbs.mpr h
    simpa using h4
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt h3 h2)

/-- Equality in `ZMod p` with `|x - y| < p` lifts to `ℤ`. -/
theorem int_eq_of_intCast_eq_of_abs_lt274 {p : ℕ} {x y : ℤ}
    (h : (x : ZMod p) = (y : ZMod p)) (habs : |x - y| < (p : ℤ)) :
    x = y := by
  have h0 : (((x - y : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [h, sub_self]
  have hdvd : (p : ℤ) ∣ x - y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hzero := int_eq_zero_of_natCast_dvd_of_abs_lt274 hdvd habs
  exact sub_eq_zero.mp hzero

theorem cast274_inj274 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} (hpgt : 2 * Ns 0 < p) :
    ∀ a ∈ A, ∀ b ∈ A, cast274 (p := p) a = cast274 (p := p) b → a = b := by
  intro a ha b hb h
  have ha0 := (mem_box261 Ns a).mp (hsub ha) 0
  have hb0 := (mem_box261 Ns b).mp (hsub hb) 0
  have hcast : ((a 0 : ℤ) : ZMod p) = ((b 0 : ℤ) : ZMod p) :=
    congrArg Prod.fst h
  have hpR : (Ns 0 : ℤ) < (p : ℤ) := by
    have hh : ((2 * Ns 0 : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
    push_cast at hh
    linarith
  have habs : |a 0 - b 0| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [ha0.1, ha0.2, hb0.1, hb0.2, hpR]
  have hab : a 0 = b 0 :=
    int_eq_of_intCast_eq_of_abs_lt274 hcast habs
  funext i
  rw [fin1_eq_zero274 i]
  exact hab

theorem card_S274 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} (hpgt : 2 * Ns 0 < p) :
    (S274 (p := p) A).card = A.card := by
  unfold S274
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  exact cast274_inj274 hsub hpgt a (Finset.mem_coe.mp ha) b
    (Finset.mem_coe.mp hb) h

/-- **Order-2 Freiman property of the cast** (the pairwise criterion
for `IsAddFreimanIso 2` of TuranConflict's
`isAddFreimanIso_of_pairwise_zmod`, for the map
`cast274 : (Fin 1 → ℤ) → ZMod p × ZMod 2` on `A`): sums in `ℤ`
(`[2, 2N]`, no wrap since `p > 2N`) and sums in the group agree. -/
theorem cast274_add_eq_iff274 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} (hpgt : 2 * Ns 0 < p)
    {a b c d : Fin 1 → ℤ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) :
    cast274 (p := p) a + cast274 (p := p) b
      = cast274 (p := p) c + cast274 (p := p) d ↔ a + b = c + d := by
  have ha0 := (mem_box261 Ns a).mp (hsub ha) 0
  have hb0 := (mem_box261 Ns b).mp (hsub hb) 0
  have hc0 := (mem_box261 Ns c).mp (hsub hc) 0
  have hd0 := (mem_box261 Ns d).mp (hsub hd) 0
  have hpR : ((2 * Ns 0 : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
  push_cast at hpR
  constructor
  · intro h
    have h1 : ((a 0 : ℤ) : ZMod p) + ((b 0 : ℤ) : ZMod p)
        = ((c 0 : ℤ) : ZMod p) + ((d 0 : ℤ) : ZMod p) :=
      congrArg Prod.fst h
    have hcast : (((a 0 + b 0 : ℤ)) : ZMod p)
        = (((c 0 + d 0 : ℤ)) : ZMod p) := by
      push_cast
      exact h1
    have habs : |(a 0 + b 0) - (c 0 + d 0)| < (p : ℤ) := by
      rw [abs_lt]
      constructor <;> linarith [ha0.1, ha0.2, hb0.1, hb0.2, hc0.1, hc0.2,
        hd0.1, hd0.2, hpR]
    have hsum : a 0 + b 0 = c 0 + d 0 :=
      int_eq_of_intCast_eq_of_abs_lt274 hcast habs
    funext i
    rw [fin1_eq_zero274 i]
    show (a + b) 0 = (c + d) 0
    simp only [Pi.add_apply]
    exact hsum
  · intro h
    have h0 : a 0 + b 0 = c 0 + d 0 := by
      have hh := congrFun h 0
      simpa only [Pi.add_apply] using hh
    apply Prod.ext
    · show ((a 0 : ZMod p) + (b 0 : ZMod p))
        = ((c 0 : ZMod p) + (d 0 : ZMod p))
      rw [← Int.cast_add, ← Int.cast_add, h0]
    · show (0 : ZMod 2) + (0 : ZMod 2) = (0 : ZMod 2) + (0 : ZMod 2)
      exact rfl

/-! ## §3. The trivial-character setup: `Γ = {0}`, `B = univ` -/

theorem image_gamma274 (p : ℕ) :
    Finset.univ.image (gamma274 p) = {0} := by
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    exact hi.symm
  · intro h
    exact ⟨0, by simp [gamma274, h]⟩

theorem card_image_gamma274 (p : ℕ) :
    (Finset.univ.image (gamma274 p)).card = 1 := by
  rw [image_gamma274, Finset.card_singleton]

theorem hdpos_gamma274 (p : ℕ) :
    (0 : ℝ) < ((Finset.univ.image (gamma274 p)).card : ℝ) := by
  rw [card_image_gamma274]
  norm_num

theorem bohrSet_singleton_zero274 {p : ℕ} [NeZero p] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    bohrSet ({0} : Finset (AddChar (ZMod p × ZMod 2) ℂ)) ρ = Finset.univ := by
  ext x
  simp only [mem_bohrSet, Finset.mem_univ, iff_true]
  intro γ hγ
  rw [Finset.mem_singleton] at hγ
  subst hγ
  have h1 : (0 : AddChar (ZMod p × ZMod 2) ℂ) x = 1 := by simp
  rw [h1]
  simp [hρ]

theorem bohr_gamma274_two (p : ℕ) [NeZero p] :
    bohrSet (Finset.univ.image (gamma274 p)) 2 = Finset.univ := by
  rw [image_gamma274]
  exact bohrSet_singleton_zero274 (by norm_num)

theorem isRegularBohr_singleton_zero274 {p : ℕ} [NeZero p] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsRegularBohr ({0} : Finset (AddChar (ZMod p × ZMod 2) ℂ)) ρ := by
  intro δ hδ0 hδle
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hδle
  have hδ1 : δ ≤ 1 := by linarith
  have hr1 : (0 : ℝ) ≤ (1 - δ) * ρ :=
    mul_nonneg (by linarith) hρ
  have hr2 : (0 : ℝ) ≤ (1 + δ) * ρ :=
    mul_nonneg (by linarith) hρ
  rw [bohrSet_singleton_zero274 hr1, bohrSet_singleton_zero274 hρ,
    bohrSet_singleton_zero274 hr2]
  simp only [Finset.card_singleton, Nat.cast_one, Finset.card_univ]
  have hC : (0 : ℝ) ≤ (Fintype.card (ZMod p × ZMod 2) : ℝ) :=
    Nat.cast_nonneg _
  have hδC : (0 : ℝ) ≤ δ * (Fintype.card (ZMod p × ZMod 2) : ℝ) :=
    mul_nonneg hδ0.le hC
  constructor <;> linarith

theorem isRegularBohr_gamma274_two (p : ℕ) [NeZero p] :
    IsRegularBohr (Finset.univ.image (gamma274 p)) 2 := by
  rw [image_gamma274]
  exact isRegularBohr_singleton_zero274 (by norm_num)

theorem coordKer_gamma274 (p : ℕ) [NeZero p] :
    coordKer (gamma274 p) = Finset.univ := by
  ext x
  simp only [mem_coordKer, Finset.mem_univ, iff_true]
  intro i
  simp [gamma274]

theorem chi274_active274 (p : ℕ) [NeZero p] :
    ∃ y ∈ coordKer (gamma274 p), chi274 p y ≠ 1 := by
  refine ⟨(0, 1), ?_, ?_⟩
  · rw [coordKer_gamma274]
    exact Finset.mem_univ _
  · have hneg : chi274 p (0, 1) = -1 :=
      chi274_eq_neg_one_of_snd_eq_one rfl
    rw [hneg]
    norm_num

theorem snd_S274 {p : ℕ} {A : Finset (Fin 1 → ℤ)} :
    ∀ y ∈ S274 (p := p) A, y.2 = 0 := by
  intro y hy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
  rfl

/-- `relCoeff264 (S274 (p := p) A) χ = 1`: `χ` is trivial on `S274 A`. -/
theorem relCoeff_S274_chi274_eq_one {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (hA : A.Nonempty) :
    relCoeff264 (S274 (p := p) A) (chi274 p) = 1 := by
  have hSne : (S274 (p := p) A).Nonempty := hA.image _
  have hcard : ((S274 (p := p) A).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hSne).ne'
  unfold relCoeff264
  rw [fourierCoeff_densityOfSubset_apply hSne]
  have hterm : ∀ y ∈ S274 (p := p) A, (starRingEnd ℂ) (chi274 p y) = 1 := by
    intro y hy
    rw [chi274_eq_one_of_snd_eq_zero (snd_S274 y hy)]
    simp
  calc ((S274 (p := p) A).card : ℂ)⁻¹
        * ∑ y ∈ S274 (p := p) A, (starRingEnd ℂ) (chi274 p y)
      = ((S274 (p := p) A).card : ℂ)⁻¹ * ((S274 (p := p) A).card : ℂ) := by
        congr 1
        rw [Finset.sum_congr rfl hterm]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := inv_mul_cancel₀ hcard

theorem tau_le_relCoeff274 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (hA : A.Nonempty) :
    (1 / 4 : ℝ) ≤ ‖relCoeff264 (S274 (p := p) A) (chi274 p)‖ := by
  rw [relCoeff_S274_chi274_eq_one hA, norm_one]
  norm_num

/-- The fibre link (ii) at `x₀ = 0`, `X = S`. -/
theorem link274 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)} :
    ∃ x0 : ZMod p × ZMod 2, S274 (p := p) A =
      (S274 (p := p) A ∩ (bohrSet (Finset.univ.image (gamma274 p)) 2).image
        (fun b => x0 + b)).image (fun s => s - x0) := by
  refine ⟨0, ?_⟩
  rw [bohr_gamma274_two]
  simp

/-! ## §4. Floor radius `< 2` and the Bohr set `B'` -/

/-- `floor265 {0} 2 (1/4) S ≤ 1/16` (denominator `≥ 10⁶·1·(1+T) ≥ 1`,
numerator `= 1/16`). -/
theorem floor274_le {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (hA : A.Nonempty) :
    floor265 (Finset.univ.image (gamma274 p)) 2 (1 / 4) (S274 (p := p) A)
      ≤ 1 / 16 := by
  classical
  set Γi : Finset (AddChar (ZMod p × ZMod 2) ℂ) :=
    Finset.univ.image (gamma274 p) with hΓdef
  set B : Finset (ZMod p × ZMod 2) := bohrSet Γi 2 with hBdef
  set T : ℝ := 2 * Real.log ((2 * (B.card : ℝ)) / ((S274 (p := p) A).card : ℝ)) +
    2 * Real.log 2 with hTdef
  have hSne : (S274 (p := p) A).Nonempty := hA.image _
  have hSpos : (0 : ℝ) < ((S274 (p := p) A).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hSleB : ((S274 (p := p) A).card : ℝ) ≤ (B.card : ℝ) := by
    rw [hBdef, hΓdef, bohr_gamma274_two]
    exact_mod_cast Finset.card_le_card (Finset.subset_univ _)
  have hratio : (1 : ℝ) ≤ (2 * (B.card : ℝ)) / ((S274 (p := p) A).card : ℝ) := by
    rw [one_le_div hSpos]
    linarith
  have hTnn : 0 ≤ T := by
    rw [hTdef]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg hratio))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hΓcard : (Γi.card : ℝ) = 1 := by
    simp [hΓdef, card_image_gamma274]
  have hden_ge : (1 : ℝ) ≤
      1000000 * (Γi.card : ℝ) ^ 2 * (1 + T) := by
    rw [hΓcard]
    nlinarith [hTnn]
  have hFdef : floor265 Γi 2 (1 / 4) (S274 (p := p) A) =
      (2 * (1 / 2) * (1 / 4) ^ 2) /
        (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T)) := rfl
  rw [hFdef]
  calc (2 * (1 / 2) * (1 / 4) ^ 2) /
        (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T))
      ≤ 2 * (1 / 2) * (1 / 4) ^ 2 :=
        div_le_self (by norm_num) hden_ge
    _ = 1 / 16 := by norm_num

/-- A regular floor radius `ρ' ∈ [floor, 2·floor]` with `ρ' < 2`
(Sub300 `exists_regular_ge_floor265` + `floor274_le`). -/
theorem exists_floor_radius274 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (hA : A.Nonempty) :
    ∃ ρ' : ℝ,
      floor265 (Finset.univ.image (gamma274 p)) 2 (1 / 4) (S274 (p := p) A) ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image (gamma274 p)) 2 (1 / 4)
        (S274 (p := p) A) ∧
      0 < ρ' ∧ ρ' < 2 ∧
      IsRegularBohr (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ' := by
  have hSne : (S274 (p := p) A).Nonempty := hA.image _
  have hXB : S274 (p := p) A ⊆ bohrSet (Finset.univ.image (gamma274 p)) 2 := by
    rw [bohr_gamma274_two]
    exact Finset.subset_univ _
  obtain ⟨ρ', hge, hle, -, hpos, hreg⟩ :=
    exists_regular_ge_floor265 (Γ := Finset.univ.image (gamma274 p))
      (χ := chi274 p) (ρ := 2) (τ := 1 / 4) (X := S274 (p := p) A)
      (by norm_num) (by norm_num) (hdpos_gamma274 p)
      (by norm_num) (by norm_num) hSne hXB
  have hfloor := floor274_le (p := p) hA
  exact ⟨ρ', hge, hle, hpos, by linarith, hreg⟩

/-- For `ρ' < 2`, the insert-χ Bohr set is the `ker χ` slice
`univ ×ˢ {0}`: `χ` takes values `±1`, and `‖-1 - 1‖ = 2 > ρ'`. -/
theorem bohr_insert_chi274_eq274 {p : ℕ} [NeZero p] {ρ' : ℝ}
    (h0 : 0 ≤ ρ') (h2 : ρ' < 2) :
    bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ' =
      Finset.univ ×ˢ {0} := by
  rw [image_gamma274]
  ext y
  constructor
  · intro hy
    have hle : ‖chi274 p y - 1‖ ≤ ρ' :=
      mem_bohrSet.mp hy (chi274 p) (Finset.mem_insert_self _ _)
    have hsnd : y.2 = 0 := by
      rcases chi274_eq_one_or_neg_one y with h1 | h1
      · exact snd_eq_zero_of_chi274_eq_one h1
      · exfalso
        rw [h1] at hle
        have hnorm : ‖(-1 : ℂ) - 1‖ = 2 := by
          rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring]
          simp
        rw [hnorm] at hle
        linarith
    exact Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_singleton.mpr hsnd⟩
  · intro hy
    have hsnd : y.2 = 0 :=
      Finset.mem_singleton.mp (Finset.mem_product.mp hy).2
    rw [mem_bohrSet]
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hψ0
    · rw [chi274_eq_one_of_snd_eq_zero hsnd]
      simp [h0]
    · rw [Finset.mem_singleton] at hψ0
      subst hψ0
      have h1 : (0 : AddChar (ZMod p × ZMod 2) ℂ) y = 1 := by simp
      rw [h1]
      simp [h0]

theorem card_bohr_insert_chi274 {p : ℕ} [NeZero p] {ρ' : ℝ}
    (h0 : 0 ≤ ρ') (h2 : ρ' < 2) :
    (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p)))
      ρ').card = p := by
  rw [bohr_insert_chi274_eq274 h0 h2, Finset.card_product,
    Finset.card_singleton, mul_one, Finset.card_univ, ZMod.card]

/-! ## §5. Loss at `r = 1`, β-bounds, and the size bound -/

/-- `loss269` at `r = 1` in closed form (`logb 2 1 = 0`, `logb 2 2 = 1`). -/
theorem loss269_one_eq274 (Csize C10 Cd2 Cr d0 : ℝ) :
    loss269 Csize C10 Cd2 Cr d0 1 =
      C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * 2 + Cr * 2 + 1 := by
  have hlog2 : Real.logb 2 ((1 : ℝ) + 1) = 1 := by
    rw [show ((1 : ℝ) + 1) = 2 by norm_num]
    exact Real.logb_self_eq_one (by norm_num)
  unfold loss269
  simp only [Nat.cast_one, Real.logb_one, hlog2, mul_zero, zero_mul,
    add_zero, zero_add]
  ring

/-- Under the record sign hypotheses (`0 ≤ C10, Cd2, Cr`), `loss269 ≥ 1`
at `r = 1`.  `Rank1RealizePack272` as stated has no sign hypotheses,
so its `hBsize` is not available for arbitrary constants. -/
theorem loss269_one_ge_one274 {Csize C10 Cd2 Cr d0 : ℝ}
    (hd0 : 0 ≤ d0) (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    (1 : ℝ) ≤ loss269 Csize C10 Cd2 Cr d0 1 := by
  rw [loss269_one_eq274]
  have t1 : (0 : ℝ) ≤ C10 * (d0 + 2) ^ 10 :=
    mul_nonneg hC10 (pow_nonneg (by linarith) 10)
  have t2 : (0 : ℝ) ≤ Cd2 * (d0 + 2) ^ 2 * 2 :=
    mul_nonneg (mul_nonneg hCd2 (pow_nonneg (by linarith) 2)) (by norm_num)
  have t3 : (0 : ℝ) ≤ Cr * 2 := mul_nonneg hCr (by norm_num)
  linarith

theorem two_rpow_neg_loss_le_half274 {loss : ℝ} (h : 1 ≤ loss) :
    (2 : ℝ) ^ (-loss) ≤ 1 / 2 := by
  have hle := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ 2 by norm_num) (show -loss ≤ -(1 : ℝ) by linarith)
  rw [Real.rpow_neg_one] at hle
  norm_num at hle
  exact hle

theorem card_bohr_gamma274_two274 {p : ℕ} [NeZero p] :
    ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ) = 2 * (p : ℝ) := by
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  rw [bohr_gamma274_two, Finset.card_univ, Fintype.card_prod, ZMod.card,
    ZMod.card]
  push_cast
  ring

theorem card_zmod_prod274 {p : ℕ} [NeZero p] :
    (Fintype.card (ZMod p × ZMod 2) : ℝ) = 2 * (p : ℝ) := by
  haveI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  rw [Fintype.card_prod, ZMod.card, ZMod.card]
  push_cast
  ring

/-- β-identification up to the prime-embedding factor:
`β = |A|/(2p) ∈ [μ/8, μ/4]` for `p ∈ (2N, 4N]`. -/
theorem beta_bounds274 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0) {p : ℕ} [NeZero p]
    (hpgt : 2 * Ns 0 < p) (hple : p ≤ 4 * Ns 0) :
    density261 A (box261 Ns) / 8 ≤
        ((S274 (p := p) A).card : ℝ) /
          ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ) ∧
      ((S274 (p := p) A).card : ℝ) /
          ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ) ≤
        density261 A (box261 Ns) / 4 := by
  have hScard := card_S274 hsub hpgt
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hN
  have hpgtR : (2 : ℝ) * (Ns 0 : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
  have hpleR : (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := by exact_mod_cast hple
  have hpposR : (0 : ℝ) < (p : ℝ) := by linarith
  have hμeq : density261 A (box261 Ns) = (A.card : ℝ) / (Ns 0 : ℝ) := by
    unfold density261
    rw [card_box261_one274]
  have hβeq : ((S274 (p := p) A).card : ℝ) /
        ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
      = (A.card : ℝ) / (2 * (p : ℝ)) := by
    rw [hScard, card_bohr_gamma274_two274]
  have hμ8 : density261 A (box261 Ns) / 8 = (A.card : ℝ) / (8 * (Ns 0 : ℝ)) := by
    rw [hμeq, div_div, mul_comm (Ns 0 : ℝ) 8]
  have hμ4 : density261 A (box261 Ns) / 4 = (A.card : ℝ) / (4 * (Ns 0 : ℝ)) := by
    rw [hμeq, div_div, mul_comm (Ns 0 : ℝ) 4]
  rw [hβeq, hμ8, hμ4]
  constructor
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos (by norm_num) hpposR) (by linarith)
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos (by norm_num) hNposR) (by linarith)

/-- **The prime-embedding β is never `μ`** (for `μ > 0`): the exact
β-identification of `Rank1RealizePack272` fails for this
realisation.  In fact `β ≤ μ/4 < μ`. -/
theorem beta_ne_mu274 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0) (hμpos : 0 < density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p) (hple : p ≤ 4 * Ns 0) :
    ((S274 (p := p) A).card : ℝ) /
        ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
      ≠ density261 A (box261 Ns) := by
  have hβ := (beta_bounds274 hsub hN hpgt hple).2
  intro hEq
  rw [hEq] at hβ
  linarith

/-! ## §6. ∀`x'` Bohr→ℤ-box packaging -/

/-- Packaging for the concrete `B'`: if `x'.2 = 0` the piece is all of
`S` and the original `A ⊆ box p` represents it; if `x'.2 = 1` the
piece is empty.  The successor box is `box261 (fun _ => p)`, of size
`|B'| = p`. -/
theorem packaging274 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    {ρ' : ℝ} (h0 : 0 ≤ ρ') (h2 : ρ' < 2) :
    ∀ x' : ZMod p × ZMod 2, ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
      A' ⊆ box261 tt ∧
      (A'.card : ℝ) = ((translateBack272 (S274 (p := p) A)
          (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ')
          x').card : ℝ) ∧
      ((box261 tt).card : ℝ)
        = ((bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p)))
            ρ').card : ℝ) ∧
      midCount261 A' ≤ midCount261 A := by
  intro x'
  have hB'eq := bohr_insert_chi274_eq274 (p := p) h0 h2
  have hB'card : ((bohrSet (insert (chi274 p)
      (Finset.univ.image (gamma274 p))) ρ').card : ℝ) = (p : ℝ) := by
    rw [card_bohr_insert_chi274 h0 h2]
  have hboxcard : ∀ tt : Fin 1 → ℕ, tt 0 = p →
      ((box261 tt).card : ℝ) = (p : ℝ) := by
    intro tt htt
    have : (box261 tt).card = p := by
      rw [card_box261_one274, htt]
    rw [this]
  rcases zmod2_eq_zero_or_one x'.2 with hx2 | hx2
  · -- `x'.2 = 0`: `x' + B' = univ ×ˢ {0} ⊇ S`, piece `= S`.
    have hinter : (S274 (p := p) A) ∩ (bohrSet (insert (chi274 p)
        (Finset.univ.image (gamma274 p))) ρ').image (fun b => x' + b)
        = S274 A := by
      apply Finset.inter_eq_left.mpr
      intro y hyS
      have hy2 : y.2 = 0 := snd_S274 y hyS
      refine Finset.mem_image.mpr ⟨(y.1 - x'.1, 0), ?_, ?_⟩
      · rw [hB'eq]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_singleton.mpr rfl⟩
      · apply Prod.ext
        · show x'.1 + (y.1 - x'.1) = y.1
          abel
        · show x'.2 + (0 : ZMod 2) = y.2
          rw [hx2, hy2, add_zero]
    refine ⟨fun _ => p, A, ?_, ?_, ?_, le_refl _⟩
    · intro y hy
      have hy0 := (mem_box261 Ns y).mp (hsub hy) 0
      rw [mem_box261]
      intro j
      rw [fin1_eq_zero274 j]
      refine ⟨hy0.1, le_trans hy0.2 ?_⟩
      have hle : Ns 0 ≤ p := by omega
      exact_mod_cast hle
    · rw [card_translateBack272, hinter, card_S274 hsub hpgt]
    · rw [hboxcard _ rfl, hB'card]
  · -- `x'.2 = 1`: `x' + B'` lies in the other coset, piece empty.
    have hinter : (S274 (p := p) A) ∩ (bohrSet (insert (chi274 p)
        (Finset.univ.image (gamma274 p))) ρ').image (fun b => x' + b)
        = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hyS, hyim⟩ := Finset.mem_inter.mp hy
      obtain ⟨b, hbB, hby⟩ := Finset.mem_image.mp hyim
      have hb2 : b.2 = 0 := by
        rw [hB'eq] at hbB
        exact Finset.mem_singleton.mp (Finset.mem_product.mp hbB).2
      have hy2 : y.2 = 0 := snd_S274 y hyS
      have hy2' : y.2 = 1 := by
        rw [← hby]
        show x'.2 + b.2 = 1
        rw [hx2, hb2, add_zero]
      rw [hy2] at hy2'
      exact one_ne_zero hy2'.symm
    refine ⟨fun _ => p, ∅, Finset.empty_subset _, ?_, ?_, ?_⟩
    · rw [card_translateBack272, hinter]
      simp
    · rw [hboxcard _ rfl, hB'card]
    · have hempty : midCount261 (∅ : Finset (Fin 1 → ℤ)) = 0 := by
        simp [midCount261, midTripleSet261]
      rw [hempty]
      exact Nat.zero_le _

/-! ## §7. Obstruction lemmas (why the literal Sub333 pack fails) -/

/-- `Γ = ∅` (the `Fin 0` family suggested in the assignment) has
`|univ.image γ| = 0`, contradicting Sub329's `hdpos`. -/
theorem image_fin0_card_zero274 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (γ : Fin 0 → AddChar G ℂ) :
    ((Finset.univ.image γ).card : ℝ) = 0 := by
  simp

/-- `floor265 ∅ ρ τ X = 0` (denominator `0`), so the pack's floor
window `[floor, 2·floor]` forces `ρ' = 0`, contradicting `hρ'pos`. -/
theorem floor265_empty274 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (ρ τ : ℝ) (X : Finset G) :
    floor265 (∅ : Finset (AddChar G ℂ)) ρ τ X = 0 := by
  unfold floor265
  simp

/-- (iii-Q) is rigid: `1/32 ≤ q·τ₀²/2` with `τ₀ ≤ 1/4` and `q ≤ 1`
forces `τ₀ = 1/4` and `q = 1` (applied in the pack with
`q = |X|/|S|`). -/
theorem tau_eq_quarter_of_Q274 {τ0 q : ℝ}
    (hτ0 : 0 < τ0) (hτle : τ0 ≤ 1 / 4) (hq0 : 0 ≤ q) (hqle : q ≤ 1)
    (hq : (1 / 32 : ℝ) ≤ q * τ0 ^ 2 / 2) :
    τ0 = 1 / 4 ∧ q = 1 := by
  have hτsq : τ0 ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hτ0.le hτle 2
    norm_num at h
    exact h
  have hprod_le : q * τ0 ^ 2 ≤ 1 / 16 := by
    have h := mul_le_mul hqle hτsq (pow_nonneg hτ0.le 2) zero_le_one
    simpa using h
  have hprod_ge : (1 / 16 : ℝ) ≤ q * τ0 ^ 2 := by linarith
  have hprod : q * τ0 ^ 2 = 1 / 16 := le_antisymm hprod_le hprod_ge
  have hτeq : τ0 = 1 / 4 := by
    rcases lt_or_eq_of_le hτle with hlt | heq
    · exfalso
      have hτsq_lt : τ0 ^ 2 < 1 / 16 := by
        have hprodpos := mul_pos (show (0 : ℝ) < 1 / 4 - τ0 by linarith)
          (show (0 : ℝ) < 1 / 4 + τ0 by linarith)
        nlinarith [hprodpos]
      have hqτ : q * τ0 ^ 2 ≤ τ0 ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hqle (pow_nonneg hτ0.le 2)
        simpa using h
      linarith
    · exact heq
  refine ⟨hτeq, ?_⟩
  rw [hτeq] at hprod
  have h : q * (1 / 16) = 1 * (1 / 16) := by
    norm_num at hprod ⊢
    linarith [hprod]
  exact mul_right_cancel₀ (by norm_num : (1 / 16 : ℝ) ≠ 0) h

/-- Diagonal triples: `|A'| ≤ midCount261 A'` for every `A'`.
Hence the pack's ∀`x'` packaging forces
`|translateBack272 S B' x'| ≤ midCount261 A` for all `x'`. -/
theorem card_le_midCount261 {r : ℕ} (A' : Finset (Fin r → ℤ)) :
    A'.card ≤ midCount261 A' := by
  classical
  unfold midCount261
  apply Finset.card_le_card_of_injOn (fun a => (a, a, a))
  · intro a ha
    show (a, a, a) ∈ (A' ×ˢ A' ×ˢ A').filter
      (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨ha, ha, ha⟩, rfl⟩
  · intro a _ b _ h
    exact congrArg Prod.fst h

/-! ## §8. The corrected realisation pack -/

/-- **Corrected realisation pack (274).**  Like Sub333's
`Rank1RealizePack272` (verbatim fields) but with: sign hypotheses
`0 ≤ C10, Cd2, Cr` (needed for `hBsize` via `loss269 ≥ 1`); the
ambient group is the concrete `ZMod p × ZMod 2` for a Bertrand prime
`p ∈ (2N, 4N]`; `S = cast(A)`, `X = S`, `τ₀ = 1/4`; β-bounds
`μ/8 ≤ β ≤ μ/4` in place of the exact β-id (which is false here,
`beta_ne_mu274`); the explicit card equations needed downstream;
and the order-2 Freiman clause for `cast274`.  All other Sub329
setup fields and the ∀`x'` packaging are as in Sub333. -/
def Rank1RealizePack274 {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 → 0 ≤ C10 → 0 ≤ Cd2 → 0 ≤ Cr →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∃ (p : ℕ) (hpprime : p.Prime) (hpgt : 2 * Ns 0 < p)
      (hple : p ≤ 4 * Ns 0),
    ∀ [NeZero p],
    ∃ (k : ℕ) (γ : Fin k → AddChar (ZMod p × ZMod 2) ℂ)
      (ρ : ℝ) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
      (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
      (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
      (S X : Finset (ZMod p × ZMod 2)) (hS : S.Nonempty) (hX : X.Nonempty)
      (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
      (χ : AddChar (ZMod p × ZMod 2) ℂ)
      (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
      (τ0 : ℝ) (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
      (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
      (hlink : ∃ x0 : ZMod p × ZMod 2, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
        (fun b => x0 + b)).image (fun s => s - x0))
      (ρ' : ℝ) (hρ'pos : 0 < ρ')
      (hρ'ge : floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ')
      (hρ'le : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X)
      (hreg' : IsRegularBohr (insert χ (Finset.univ.image γ)) ρ')
      (hSeq : S = A.image cast274)
      (hXeqS : X = S)
      (hτ0eq : τ0 = 1 / 4)
      (hΓcard : ((Finset.univ.image γ).card : ℝ) = 1)
      (hBcard : ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) = 2 * (p : ℝ))
      (hB'card : ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ)
        = (p : ℝ))
      (hβlo : density261 A (box261 Ns) / 8 ≤
        (X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
      (hβhi : (X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
        density261 A (box261 Ns) / 4)
      (hQ : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 / 2)
      (hBsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ)
        ≤ ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ)),
    (∀ x' : ZMod p × ZMod 2, ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
      A' ⊆ box261 tt ∧
      (A'.card : ℝ) = ((translateBack272 S
          (bohrSet (insert χ (Finset.univ.image γ)) ρ') x').card : ℝ) ∧
      ((box261 tt).card : ℝ)
        = ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ∧
      midCount261 A' ≤ midCount261 A) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      cast274 (p := p) a + cast274 (p := p) b
        = cast274 (p := p) c + cast274 (p := p) d ↔ a + b = c + d)

/-- **Corrected realisation, proved.**  Every non-diagonal rank-1
configuration (`μ ≤ 1/2`, `μ|A| > 2`, `2^{-d0} ≤ μ`) with record sign
hypotheses on `C10, Cd2, Cr` is realised in `ZMod p × ZMod 2`
(`p` Bertrand prime in `(2N, 4N]`) with the full Sub329 gain setup,
β-bounds `[μ/8, μ/4]`, (iii-Q) tight at `τ₀ = 1/4`, the Bohr size
bound `2^{-loss269}·|box Ns| ≤ |B'|`, ∀`x'` packaging, and the
order-2 Freiman property.  The non-diagonal hypothesis is not
needed for the construction (it is kept to match Sub333's shape). -/
theorem rank1RealizePack274_proved {Csize C10 Cd2 Cr : ℝ} :
    Rank1RealizePack274 (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) := by
  unfold Rank1RealizePack274
  intro d0 hd0 hC10 hCd2 hCr Ns A hsub hdens _hμle _hndiag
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
  obtain ⟨hβlo, hβhi⟩ := beta_bounds274 hsub hNpos hpgt hple
  have hloss := loss269_one_ge_one274 (Csize := Csize) hd0 hC10 hCd2 hCr
  have hlossle := two_rpow_neg_loss_le_half274 hloss
  have hBsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ)
      ≤ ((bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p)))
          ρ').card : ℝ) := by
    rw [card_bohr_insert_chi274 hρ'pos.le hρ'lt2, card_box261_one274]
    have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
    have hpgtR : (2 : ℝ) * (Ns 0 : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
    have hnn : (0 : ℝ) ≤ (Ns 0 : ℝ) := hNposR.le
    calc (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (Ns 0 : ℝ)
        ≤ (1 / 2) * (Ns 0 : ℝ) :=
          mul_le_mul_of_nonneg_right hlossle hnn
      _ ≤ (p : ℝ) := by linarith
  have hQ : (1 / 32 : ℝ) ≤ (((S274 (p := p) A).card : ℝ) / ((S274 (p := p) A).card : ℝ))
      * (1 / 4) ^ 2 / 2 := by
    have hc : ((S274 (p := p) A).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hSne).ne'
    rw [div_self hc]
    norm_num
  refine ⟨p, hpprime, hpgt, hple, ?_⟩
  intro _instNe
  refine ⟨1, gamma274 p, 2,
    by norm_num, by norm_num, isRegularBohr_gamma274_two p,
    hdpos_gamma274 p, S274 A, S274 A, hSne, hSne, hXB, chi274 p,
    chi274_active274 p, 1 / 4, by norm_num, by norm_num,
    tau_le_relCoeff274 hAne, link274, ρ', hρ'pos, hρ'ge, hρ'le, hreg',
    rfl, rfl, rfl, ?_, ?_, ?_, hβlo, hβhi, hQ, hBsize,
    packaging274 hsub hpgt hρ'pos.le hρ'lt2,
    fun a ha b hb c hc d hd => cast274_add_eq_iff274 hsub hpgt ha hb hc hd⟩
  · simp [card_image_gamma274]
  · exact card_bohr_gamma274_two274
  · rw [card_bohr_insert_chi274 hρ'pos.le hρ'lt2]

/-! ## §9. Weakened successor at the β-scale (Sub332 gain) -/

/-- **Weakened successor (β-scale).**  Applying Sub332
`dens_gain_of_iiiW271` (the proved (iii-W270) at floor radii, with
explicit `c₀ = τ₀²|B|/(4|G|) − τ₀²/(10000|Γ|) = 1/64 − 1/160000` for
this setup) to the corrected realisation, and packaging at the
gained centre, gives `tt, A'` with density
`≥ (μ/8)(1 + 1/64 − 1/160000)` in `box261 tt`, size retention
`2^{-loss269}·|A| ≤ |A'|`, and `midCount261 A' ≤ midCount261 A`.
This is **not** `StepProps269` (whose density clause is
`(1+1/1024)μ`): `(μ/8)(1+c₀) < (1+1/1024)μ`, because the
prime-embedding β is `≤ μ/4`, not `μ` (`beta_ne_mu274`).  Closing
`Rank1Needed271` therefore still needs a realisation with
`β = μ` (or a weakened density clause in `StepProps269`). -/
theorem rank1_weak_successor274 {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ)) :
    ∃ (p : ℕ), p.Prime ∧ 2 * Ns 0 < p ∧ p ≤ 4 * Ns 0 ∧
      ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
        A' ⊆ box261 tt ∧
        (density261 A (box261 Ns) / 8) * (1 + (1 / 64 - 1 / 160000))
          ≤ density261 A' (box261 tt) ∧
        (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
          ≤ (A'.card : ℝ) ∧
        midCount261 A' ≤ midCount261 A ∧
        ((box261 tt).card : ℝ) ≤ 4 * ((box261 Ns).card : ℝ) := by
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
  obtain ⟨hβlo, -⟩ := beta_bounds274 hsub hNpos hpgt hple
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
  have hdensA' : density261 A' (box261 tt)
      = dens127 (S274 (p := p) A)
        (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ') x' := by
    unfold density261
    rw [hAcard, hboxcard, dens127_eq_translateBack272]
  have hgainμ : (density261 A (box261 Ns) / 8) * (1 + (1 / 64 - 1 / 160000))
      ≤ dens127 (S274 (p := p) A)
        (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ') x' := by
    refine le_trans ?_ hx'gain
    exact mul_le_mul_of_nonneg_right hβlo (by norm_num)
  have hlossle := two_rpow_neg_loss_le_half274
    (loss269_one_ge_one274 (Csize := Csize) hd0 hC10 hCd2 hCr)
  have hsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ) := by
    have hβp : (((S274 (p := p) A).card : ℝ) /
          ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ))
        * (1 + (1 / 64 - 1 / 160000)) * (p : ℝ)
        ≤ (A'.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hx'gain hpposR.le
      have hdeq : dens127 (S274 (p := p) A)
            (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ') x'
            * (p : ℝ)
          = (A'.card : ℝ) := by
        rw [dens127_eq_translateBack272, hB'card,
          div_mul_cancel₀ _ hpposR.ne']
        exact_mod_cast hAcard.symm
      rwa [hdeq] at hmul
    have hβeq : ((S274 (p := p) A).card : ℝ) /
          ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
        = (A.card : ℝ) / (2 * (p : ℝ)) := by
      rw [card_S274 hsub hpgt, card_bohr_gamma274_two274]
    rw [hβeq] at hβp
    have heq : (A.card : ℝ) / (2 * (p : ℝ)) * (1 + (1 / 64 - 1 / 160000))
        * (p : ℝ)
        = (A.card : ℝ) * (1 + (1 / 64 - 1 / 160000)) / 2 := by
      field_simp [hpposR.ne'] <;> ring
    rw [heq] at hβp
    have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    calc (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
        ≤ (1 / 2) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right hlossle hAcardnn
      _ ≤ (A.card : ℝ) * (1 + (1 / 64 - 1 / 160000)) / 2 := by
          have hc0nn : (0 : ℝ) ≤ (1 / 64 - 1 / 160000 : ℝ) := by norm_num
          have hprodnn : (0 : ℝ) ≤ (A.card : ℝ) * (1 / 64 - 1 / 160000) :=
            mul_nonneg hAcardnn hc0nn
          linarith [hprodnn]
      _ ≤ (A'.card : ℝ) := hβp
  refine ⟨p, hpprime, hpgt, hple, tt, A', hAsub, ?_,
    hsize, hmid, ?_⟩
  · rw [hdensA']
    exact hgainμ
  · rw [hboxcard, hB'card, card_box261_one274]
    have hpleR : (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := by exact_mod_cast hple
    calc (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := hpleR
      _ = 4 * ((Ns 0 : ℕ) : ℝ) := by norm_num

end Erdos787Analytic.Sub345Rank1Realize

#print axioms Erdos787Analytic.Sub345Rank1Realize.exists_prime_gt_two_mul_le_four_mul274
#print axioms Erdos787Analytic.Sub345Rank1Realize.cast274_add_eq_iff274
#print axioms Erdos787Analytic.Sub345Rank1Realize.relCoeff_S274_chi274_eq_one
#print axioms Erdos787Analytic.Sub345Rank1Realize.packaging274
#print axioms Erdos787Analytic.Sub345Rank1Realize.beta_ne_mu274
#print axioms Erdos787Analytic.Sub345Rank1Realize.rank1RealizePack274_proved
#print axioms Erdos787Analytic.Sub345Rank1Realize.rank1_weak_successor274
