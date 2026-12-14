import Erdos787Analytic.TuranConflict
import Erdos787Analytic.BohrRegular
import Erdos787Analytic.Sub272SandersAudit

/-!
# Sub260 scratch: Bogolyubov/Bohr audit — available transfer core

Scratch only: `C:\Temp\opencode\sub260_bogolyubov_gap.lean`. No edits to
`proofs/`. Verify with `lake env lean C:\Temp\opencode\sub260_bogolyubov_gap.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

What is formalised here (all unconditional except the explicitly named
`hEquidPiece` / representation hypotheses of §C):

* §A: the in-tree Bogolyubov theorem (`Sub98BogolyubovDischarge.bogolyubov_honest`,
  `TuranConflict.lean:30199`) composed with the generic Bohr-translate covering
  (`subset_translates_bohrSet_of_bogolyubovData`, `:20385`) and a Plünnecke
  bound on `#(S + Bohr)`, giving: `S` in `ZMod N` is covered by `#T` translates
  of `bohrSet D (2ρ_D)`, `ρ_D = 1/(2(#D+1))`, `bohrSet D ρ_D ⊆ 2•S - 2•S`,
  `#T * #bohrSet D ρ_D ≤ M^5 * #S`, `#bohrSet D ρ_D ≥ (ρ_D/10)^#D * N`, and the
  dimension bound `#D ≤ 8 * (17M^4) * log (17M^4)` derived from
  `#D ≤ 8 * log(1/δ)/δ` and `δ ≥ 1/(17M^4)`.  Also: a regular dilate
  `ρ' ∈ [ρ_D/2, ρ_D]` with `bohrSet D ρ' ⊆ 2•S - 2•S` (BohrRegular existence).
* §B: the 1-dimensional `progdiff` covering quoted verbatim from
  `freiman_containment_unconditional_ratio` (`:30496`), and `progdiff x0 0 = {0}`
  (the `ell = 0` case is not excluded by the in-tree statement).
* §C: the conditional midpoint-class partition in `ℤ` coordinates: if `X''`
  is covered by translates of a GAP box (representation maps `pieceOf`, `coord`
  given), and the per-piece equidistribution transfer `hEquidPiece` holds,
  then `|A|² ≤ (#T * 2^d * R) * intPairCount X'' A` for all `A ⊆ X''`, hence
  `FibreUniformInt255 X'' f (#T * 2^d * R)`, with the budget corollary
  `#T * 2^d * R ≤ 8 * exp(363*kf)` under explicit log hypotheses.  Properness
  of the GAP box is stated and used only for the cardinality formula
  (it does not imply `hEquidPiece`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub272SandersAudit
open scoped Pointwise

namespace Erdos787Analytic.Sub274BogolyubovGap

/-! ## §A. Bohr cover of `S ⊆ ZMod N` from in-tree Bogolyubov -/

/-- **Bohr-translate cover with quantitative bounds (unconditional).**
From `bogolyubov_honest` (`TuranConflict.lean:30199`, via Sub67 Chang at
`η = √δ/2`): some `D` with `#D ≤ 8 log(1/δ)/δ` and
`bohrSet D ρ_D ⊆ 2•S - 2•S`, `ρ_D = 1/(2(#D+1))`.  Feeding this as
`BogolyubovData` into `subset_translates_bohrSet_of_bogolyubovData` (`:20385`)
covers `S` by translates `t + bohrSet D (2ρ_D)`, `t ∈ T ⊆ S`; Plünnecke at
`(3,2)` (the argument of `:30420-30442`) bounds `#(S + bohrSet D ρ_D) ≤ M^5 #S`.
The Bohr size lower bound is `pow_card_mul_le_card_bohrSet` (`BohrSets.lean:244`). -/
theorem exists_bohr_cover260 {N : ℕ} [NeZero N] (_hN2 : 2 ≤ N)
    {S : Finset (ZMod N)} (hS : S.Nonempty) {M : ℝ} (_hM : 1 ≤ M)
    (hdouble : ((S + S).card : ℝ) ≤ M * (S.card : ℝ))
    {delta : ℝ} (hdelta_eq : delta = (S.card : ℝ) / (N : ℝ))
    (_hdelta : 1 / (17 * M ^ 4) ≤ delta) :
    ∃ (D : Finset (AddChar (ZMod N) ℂ)) (T : Finset (ZMod N)),
      T ⊆ S ∧
      (∀ s ∈ S, ∃ t ∈ T, ∃ b ∈ bohrSet D (2 * (1 / (2 * ((D.card : ℝ) + 1)))), s = t + b) ∧
      (D.card : ℝ) ≤ 8 * Real.log (1 / delta) / delta ∧
      bohrSet D (1 / (2 * ((D.card : ℝ) + 1))) ⊆ 2 • S - 2 • S ∧
      (T.card : ℝ) * ((bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))).card : ℝ)
        ≤ M ^ 5 * (S.card : ℝ) ∧
      (((1 / (2 * ((D.card : ℝ) + 1))) / 10) ^ D.card) * (N : ℝ)
        ≤ ((bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))).card : ℝ) := by
  classical
  obtain ⟨D, hDcard, hBohrsub⟩ :=
    Sub98BogolyubovDischarge.bogolyubov_honest hS hdelta_eq
  set rho : ℝ := 1 / (2 * ((D.card : ℝ) + 1)) with hrhodef
  have hrho0 : 0 ≤ rho := by rw [hrhodef]; positivity
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hBne : (bohrSet D rho).Nonempty := ⟨0, zero_mem_bohrSet hrho0⟩
  have hdata : BogolyubovData S (bohrSet D rho) 1 := by
    refine ⟨hS, hBne, ?_, Nat.one_pos, ?_⟩
    · simpa [two_nsmul] using hBohrsub
    · exact Finset.card_pos.mpr hBne
  obtain ⟨T, hTS, hpt, hmulB, -, -⟩ :=
    subset_translates_bohrSet_of_bogolyubovData hdata
  -- Plünnecke bound on `#(S + Bohr) ≤ M^5 #S` (pattern of `:30420-30442`).
  have hSPsub : S + bohrSet D rho ⊆ (3 : ℕ) • S - (2 : ℕ) • S :=
    add_subset_three_nsmul_sub_two_nsmul_of_bogolyubovData hdata
  have hpluQ := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add
    (A := S) hS S 3 2
  have hpluRat : (((3 : ℕ) • S - (2 : ℕ) • S).card : ℚ) ≤
      (((S + S).card : ℚ) / (S.card : ℚ)) ^ (3 + 2) * (S.card : ℚ) := by
    exact_mod_cast hpluQ
  have hpluR : (((3 : ℕ) • S - (2 : ℕ) • S).card : ℝ) ≤
      (((S + S).card : ℝ) / (S.card : ℝ)) ^ 5 * (S.card : ℝ) := by
    have h32 : (3 + 2 : ℕ) = 5 := rfl
    rw [h32] at hpluRat
    have h2 : ((((3 : ℕ) • S - (2 : ℕ) • S).card : ℚ) : ℝ) ≤
        ((((S + S).card : ℚ) / (S.card : ℚ)) ^ 5 * (S.card : ℚ) : ℝ) := by
      exact_mod_cast hpluRat
    push_cast at h2
    exact h2
  have hratio_le : ((S + S).card : ℝ) / (S.card : ℝ) ≤ M :=
    (div_le_iff₀ hSposR).mpr hdouble
  have hpluM : (((3 : ℕ) • S - (2 : ℕ) • S).card : ℝ) ≤ M ^ 5 * (S.card : ℝ) :=
    le_trans hpluR (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hSposR.le) hratio_le 5) hSposR.le)
  have hSPcardR : ((S + bohrSet D rho).card : ℝ) ≤ M ^ 5 * (S.card : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hSPsub) hpluM
  have hTmulR : (T.card : ℝ) * ((bohrSet D rho).card : ℝ) ≤ M ^ 5 * (S.card : ℝ) := by
    have h1 : (T.card : ℝ) * ((bohrSet D rho).card : ℝ)
        ≤ ((S + bohrSet D rho).card : ℝ) := by exact_mod_cast hmulB
    exact le_trans h1 hSPcardR
  -- Bohr size lower bound `(ρ/10)^#D * N ≤ #Bohr`.
  have hrho2 : rho ≤ 2 := by
    rw [hrhodef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((D.card : ℝ) + 1))]
    have hdnn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hsize := pow_card_mul_le_card_bohrSet (Γ := D) (ρ := rho) hrho0 hrho2
  rw [ZMod.card N] at hsize
  exact ⟨D, T, hTS, hpt, hDcard, hBohrsub, hTmulR, hsize⟩

/-- **Dimension consequence of the density floor.** From
`#D ≤ 8 log(1/δ)/δ` and `δ ≥ 1/(17M^4)`, `0 < δ ≤ 1`:
`#D ≤ 8 * (17M^4) * log (17M^4)`.  Note the factor `1/δ ≤ 17M^4` is retained:
the in-tree bound is `O(δ⁻¹ log δ⁻¹)`, not `O(log δ⁻¹)`. -/
theorem dim_le_of_density260 {Dc delta M : ℝ}
    (hδpos : 0 < delta) (hδle : delta ≤ 1) (hM : 1 ≤ M)
    (hdelta : 1 / (17 * M ^ 4) ≤ delta)
    (hD : Dc ≤ 8 * Real.log (1 / delta) / delta) :
    Dc ≤ 8 * (17 * M ^ 4) * Real.log (17 * M ^ 4) := by
  have h17pos : (0 : ℝ) < 17 * M ^ 4 := by
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
    positivity
  have h1d : (1 : ℝ) / delta ≤ 17 * M ^ 4 := by
    have h := one_div_le_one_div_of_le (a := 1 / (17 * M ^ 4)) (b := delta)
      (by positivity) hdelta
    simpa using h
  have hlogle : Real.log (1 / delta) ≤ Real.log (17 * M ^ 4) :=
    Real.log_le_log (one_div_pos.mpr hδpos) h1d
  have hlognn : 0 ≤ Real.log (1 / delta) :=
    Real.log_nonneg ((le_div_iff₀ hδpos).mpr (by simpa using hδle))
  calc Dc ≤ 8 * Real.log (1 / delta) / delta := hD
    _ = 8 * (1 / delta) * Real.log (1 / delta) := by ring
    _ ≤ 8 * (17 * M ^ 4) * Real.log (17 * M ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1d (by norm_num)) hlogle hlognn
          (by positivity)

/-- The in-tree dimension bound does **not** simplify to `O(log (1/δ))`:
for `0 < δ < 1`, `8 log(1/δ) < 8 log(1/δ)/δ` (the `1/δ` factor is genuine). -/
theorem eight_log_lt260 {delta : ℝ} (hδpos : 0 < delta) (hδlt : delta < 1) :
    8 * Real.log (1 / delta) < 8 * Real.log (1 / delta) / delta := by
  have hlogpos : 0 < Real.log (1 / delta) :=
    Real.log_pos ((one_lt_div hδpos).mpr hδlt)
  rw [lt_div_iff₀ hδpos]
  have h : (8 * Real.log (1 / delta)) * delta < (8 * Real.log (1 / delta)) * 1 :=
    mul_lt_mul_of_pos_left hδlt (by positivity)
  linarith

/-- **Regular dilate of the Bogolyubov Bohr set (available composition).**
`exists_isRegularBohr_dilate` (`BohrRegular.lean:807`) gives
`ρ' ∈ [ρ_D/2, ρ_D]` regular; monotonicity keeps
`bohrSet D ρ' ⊆ bohrSet D ρ_D ⊆ 2•S - 2•S`.  Regularity alone gives no GAP. -/
theorem exists_regular_bohr_sub260 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hS : S.Nonempty)
    {delta : ℝ} (hdelta_eq : delta = (S.card : ℝ) / (N : ℝ)) :
    ∃ (D : Finset (AddChar (ZMod N) ℂ)) (ρ' : ℝ),
      (1 / (2 * ((D.card : ℝ) + 1))) / 2 ≤ ρ' ∧
      ρ' ≤ 1 / (2 * ((D.card : ℝ) + 1)) ∧
      IsRegularBohr D ρ' ∧
      bohrSet D ρ' ⊆ 2 • S - 2 • S := by
  obtain ⟨D, -, hBohrsub⟩ :=
    Sub98BogolyubovDischarge.bogolyubov_honest hS hdelta_eq
  set rho : ℝ := 1 / (2 * ((D.card : ℝ) + 1)) with hrhodef
  have hrho0 : 0 < rho := by rw [hrhodef]; positivity
  have hrho2 : rho ≤ 2 := by
    rw [hrhodef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((D.card : ℝ) + 1))]
    have hdnn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg⟩ :=
    exists_isRegularBohr_dilate (Γ := D) (ρ := rho) hrho0 hrho2
  exact ⟨D, ρ', hρ'lo, hρ'hi, hreg,
    (bohrSet_mono hρ'hi).trans hBohrsub⟩

/-! ## §B. The in-tree 1-dimensional `progdiff` covering, quoted -/

/-- `progdiff x0 0 = {0}`: the covering of
`freiman_containment_unconditional_ratio` (`:30496`) is by translates of
`progdiff x0 ell`; at `ell = 0` this is one point per translate.  The in-tree
statement does not exclude `ell = 0` (its only length input is the real root
bound `ρ N^{1/#D}/(4π) - 1 ≤ ell0`, vacuous when `N^{1/#D} ≤ 4π/ρ`). -/
theorem progdiff_zero260 {N : ℕ} (x0 : ZMod N) :
    Sub98BogolyubovDischarge.progdiff x0 0 = {0} := by
  ext y
  rw [Sub98BogolyubovDischarge.mem_progdiff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj0 : j = 0 := by
      have h := abs_le.mp hj
      simp at h ⊢
      omega
    rw [hj0]
    simp
  · intro hy
    have hy0 : y = 0 := by simpa using hy
    exact ⟨0, by simp, by simp [hy0]⟩

/-! ## §C. Conditional GAP/Bohr-box partition in `ℤ` coordinates -/

/-- Translate of a finset in `ℤ` (the `ℤ`-model of a Bohr-box translate). -/
def translateBox260 (t : ℤ) (Box : Finset ℤ) : Finset ℤ :=
  Box.image (fun z => t + z)

/-- Properness gives the translated box cardinality `∏ (hi+1-lo)`:
translation is injective, so this is `proper_gap_card259` of Sub272. -/
theorem translate_gap_card260 {d : ℕ} {step lo hi : Fin d → ℤ} (t : ℤ)
    (hinj : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i))) :
    (translateBox260 t (gapBox259 step lo hi)).card
      = ∏ i, (hi i + 1 - lo i).toNat := by
  unfold translateBox260
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    simpa using hab : Function.Injective (fun z : ℤ => t + z))]
  exact proper_gap_card259 hinj

/-- Midpoint lemma for a translated GAP box: two points of `B` lying in the
same translate `t + Box` (representations `a = t + gapEval (coord a)`) with
equal parity vectors have an integral midpoint in `t + Box`. -/
theorem gap_midpoint_mem_translated_box260 {d : ℕ} {step lo hi : Fin d → ℤ}
    {coord : ℤ → Fin d → ℤ} {t : ℤ} {B : Finset ℤ}
    (hcoord : ∀ a ∈ B, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = t + gapEval259 step (coord a))
    {a b : ℤ} (ha : a ∈ B) (hb : b ∈ B)
    (hpar : parityVec259 coord a = parityVec259 coord b) :
    ∃ z ∈ translateBox260 t (gapBox259 step lo hi), a + b = z + z := by
  classical
  have hboxa : ∀ i, lo i ≤ coord a i ∧ coord a i ≤ hi i := fun i =>
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (hcoord a ha).1) i)
  have hboxb : ∀ i, lo i ≤ coord b i ∧ coord b i ≤ hi i := fun i =>
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (hcoord b hb).1) i)
  have hex : ∀ i, ∃ z : ℤ, coord a i + coord b i = z + z := by
    intro i
    have hpi : coord a i % 2 = coord b i % 2 := congrFun hpar i
    have hev : Even (coord a i + coord b i) := by
      rw [Int.even_iff]
      have h0a : 0 ≤ coord a i % 2 := Int.emod_nonneg _ (by norm_num)
      have h0b : 0 ≤ coord b i % 2 := Int.emod_nonneg _ (by norm_num)
      have h2a : coord a i % 2 < 2 := Int.emod_lt _ (by norm_num)
      have h2b : coord b i % 2 < 2 := Int.emod_lt _ (by norm_num)
      omega
    obtain ⟨z, hz⟩ := hev
    exact ⟨z, hz⟩
  choose m hm using hex
  have hmbox : m ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hmi := hm i
    have hai := hboxa i
    have hbi := hboxb i
    constructor <;> omega
  have huv : coord a + coord b = m + m := by
    funext i
    rw [Pi.add_apply, Pi.add_apply]
    exact hm i
  refine ⟨t + gapEval259 step m, ?_, ?_⟩
  · unfold translateBox260 gapBox259
    exact Finset.mem_image.mpr ⟨gapEval259 step m,
      Finset.mem_image.mpr ⟨m, hmbox, rfl⟩, rfl⟩
  · calc a + b = (t + gapEval259 step (coord a)) + (t + gapEval259 step (coord b)) := by
          conv_lhs => rw [(hcoord a ha).2, (hcoord b hb).2]
      _ = (t + t) + gapEval259 step (coord a + coord b) := by
          rw [gapEval259_add]; ring
      _ = (t + t) + gapEval259 step (m + m) := by rw [huv]
      _ = (t + gapEval259 step m) + (t + gapEval259 step m) := by
          rw [gapEval259_add]; ring

/-- Per-class bound: a parity-homogeneous piece inside one translated box
satisfies `|B|² ≤ pairCount (t + Box) B` (loss `1`, witnesses in the box). -/
theorem card_sq_le_pairCount_translated260 {d : ℕ} {step lo hi : Fin d → ℤ}
    {coord : ℤ → Fin d → ℤ} {t : ℤ} {B : Finset ℤ}
    (hcoord : ∀ a ∈ B, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = t + gapEval259 step (coord a))
    (hpar : ∀ a ∈ B, ∀ b ∈ B, parityVec259 coord a = parityVec259 coord b) :
    (B.card : ℝ) ^ 2
      ≤ pairCount259 (translateBox260 t (gapBox259 step lo hi)) B :=
  card_sq_le_pairCount_of_all_mid259 (fun a ha b hb =>
    gap_midpoint_mem_translated_box260 hcoord ha hb (hpar a ha b hb))

/-- **Conditional Bohr/GAP cover ⇒ Uniform (all missing inputs explicit).**
Hypotheses: (representation) every `a ∈ X''` lies in the translate
`pieceOf a + Box` with GAP coordinates `coord a` evaluating to `a - pieceOf a`;
(properness, only for the cardinality formula
`translate_gap_card260` — not used in the implication);
(`hEquidPiece`, the deep missing input) for every `A ⊆ X''`, every translate
`t ∈ T` and parity vector `p`, the same-class piece `A_{t,p}` satisfies
`pairCount (t + Box) A_{t,p} ≤ R * pairCount X'' A_{t,p}`.
Conclusion: `UniformInt252 X'' ((#T * 2^d) * R)`. -/
theorem uniform_of_bohr_cover260 {d : ℕ} {step lo hi : Fin d → ℤ}
    {T : Finset ℤ} {pieceOf : ℤ → ℤ} {coord : ℤ → Fin d → ℤ} {X'' : Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (_hProper : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)))
    (hrep : ∀ a ∈ X'', pieceOf a ∈ T
      ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = pieceOf a + gapEval259 step (coord a))
    (hEquidPiece : ∀ (A : Finset ℤ), A ⊆ X'' → ∀ t ∈ T, ∀ p : Fin d → ℤ,
      pairCount259 (translateBox260 t (gapBox259 step lo hi))
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
        ≤ R * pairCount259 X''
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) :
    Sub252MainTerm.UniformInt252 X'' (((T.card : ℝ) * (2 ^ d : ℝ)) * R) := by
  classical
  intro A hA
  set cls : ℤ → ℤ × (Fin d → ℤ) :=
    fun a => (pieceOf a, parityVec259 coord a) with hclsdef
  set C := T ×ˢ (Fintype.piFinset (fun _ : Fin d => ({0, 1} : Finset ℤ))) with hCdef
  have h := card_sq_le_classes259 (cls := cls) (C := C) (W := X'') (A := A) (L := R)
    hR
    (by
      intro a ha
      have hra := hrep a (hA ha)
      rw [hCdef, Finset.mem_product]
      exact ⟨hra.1, parityVec259_mem259 coord a⟩)
    (by
      rintro ⟨t, p⟩ hc
      have hcT : t ∈ T := (Finset.mem_product.mp hc).1
      have hfilterEq : A.filter (fun a => cls a = (t, p))
          = A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p) := by
        apply Finset.filter_congr
        intro a _
        rw [hclsdef]
        simp [Prod.ext_iff]
      have hmid : ((A.filter (fun a => cls a = (t, p))).card : ℝ) ^ 2
          ≤ pairCount259 (translateBox260 t (gapBox259 step lo hi))
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p)) := by
        rw [← hfilterEq]
        apply card_sq_le_pairCount_translated260 (t := t)
        · intro a ha
          have ha' := Finset.mem_filter.mp ha
          have hra := hrep a (hA ha'.1)
          have hpa : pieceOf a = t := by
            have h := ha'.2
            rw [hclsdef] at h
            exact congrArg Prod.fst h
          exact ⟨hra.2.1, by have h := hra.2.2; rw [hpa] at h; exact h⟩
        · intro a ha b hb
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          have hpa : parityVec259 coord a = p := by
            have h := ha'.2
            rw [hclsdef] at h
            exact congrArg Prod.snd h
          have hpb : parityVec259 coord b = p := by
            have h := hb'.2
            rw [hclsdef] at h
            exact congrArg Prod.snd h
          exact hpa.trans hpb.symm
      have heq := hEquidPiece A hA t hcT p
      have hle := le_trans hmid heq
      rw [← hfilterEq] at hle
      simpa [pairCount259] using hle)
  have hCcard : (C.card : ℝ) = (T.card : ℝ) * (2 ^ d : ℝ) := by
    rw [hCdef, Finset.card_product, card_parity_classes259]
    push_cast
    ring
  rw [hCcard] at h
  calc (A.card : ℝ) ^ 2 ≤ (((T.card : ℝ) * (2 ^ d : ℝ)) * R) * pairCount259 X'' A := h
    _ = (((T.card : ℝ) * (2 ^ d : ℝ)) * R) * Sub252MainTerm.intPairCount X'' A := by
        rw [intPairCount_eq_pairCount259]

/-- **Conditional Bohr/GAP cover ⇒ FibreUniformInt255** with loss
`lam = (#T * 2^d) * R` (via `UniformInt252`, as in Sub272). -/
theorem fibreUniform_of_bohr_cover260 {N : ℕ} [NeZero N] {d : ℕ}
    {step lo hi : Fin d → ℤ} {T : Finset ℤ} {pieceOf : ℤ → ℤ}
    {coord : ℤ → Fin d → ℤ} {X'' : Finset ℤ} {f : ℤ → ZMod N} {R : ℝ} (hR : 0 ≤ R)
    (hProper : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)))
    (hrep : ∀ a ∈ X'', pieceOf a ∈ T
      ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = pieceOf a + gapEval259 step (coord a))
    (hEquidPiece : ∀ (A : Finset ℤ), A ⊆ X'' → ∀ t ∈ T, ∀ p : Fin d → ℤ,
      pairCount259 (translateBox260 t (gapBox259 step lo hi))
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
        ≤ R * pairCount259 X''
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) :
    Sub255FibreUniform.FibreUniformInt255 X'' f (((T.card : ℝ) * (2 ^ d : ℝ)) * R) :=
  fibreUniform_of_uniform259 (uniform_of_bohr_cover260 hR hProper hrep hEquidPiece)

/-- Budget shape: `(Tc * 2^d) * R ≤ 8 * exp(363 * kf)` from
`Tc ≤ exp ET`, `R ≤ exp ER`, `d * log 2 + ET + ER ≤ 363 * kf + log 8`. -/
theorem lam_le_K260 {d kf : ℕ} {Tc R ET ER : ℝ}
    (_hTc : 0 ≤ Tc) (hR : 0 ≤ R)
    (hT : Tc ≤ Real.exp ET) (hRE : R ≤ Real.exp ER)
    (hlog : (d : ℝ) * Real.log 2 + ET + ER ≤ 363 * (kf : ℝ) + Real.log 8) :
    (Tc * (2 ^ d : ℝ)) * R ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
  have h2d : ((2 : ℝ) ^ d) = Real.exp ((d : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc (Tc * (2 ^ d : ℝ)) * R
      ≤ Real.exp ET * Real.exp ((d : ℝ) * Real.log 2) * Real.exp ER := by
        rw [h2d]
        exact mul_le_mul (mul_le_mul hT le_rfl (Real.exp_pos _).le
          (Real.exp_pos _).le) hRE hR (by positivity)
    _ = Real.exp (ET + (d : ℝ) * Real.log 2 + ER) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (363 * (kf : ℝ) + Real.log 8) :=
        Real.exp_le_exp.mpr (by linarith [hlog])
    _ = 8 * Real.exp (363 * (kf : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
        ring

end Erdos787Analytic.Sub274BogolyubovGap

#print axioms Erdos787Analytic.Sub274BogolyubovGap.exists_bohr_cover260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.dim_le_of_density260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.eight_log_lt260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.exists_regular_bohr_sub260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.progdiff_zero260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.translate_gap_card260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.gap_midpoint_mem_translated_box260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.uniform_of_bohr_cover260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.fibreUniform_of_bohr_cover260
#print axioms Erdos787Analytic.Sub274BogolyubovGap.lam_le_K260
