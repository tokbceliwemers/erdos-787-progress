import Erdos787Analytic.Sub291Km89Stage
import Erdos787Analytic.Sub288Km8
import Erdos787Analytic.Sub276Km5

/-!
# Sub264 (KM §8 Pos. 8.9): derivation of the `havg` averaging bound

DRAFT-ONLY round: analysis/draft Lean text, NOT compiled (full-tree
`verify_all.py` running elsewhere; do not run lake/lean/elan here).
Scratch only: `C:\Temp\opencode\sub264_km89avg.lean` (+ report
`C:\Temp\opencode\sub264_km89avg.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No placeholders below:
every unproved input from the paper is an explicit hypothesis, named
`hR` (localised `R`-preservation), `hvmid` (`v+b-b' ∈ M`), `hinj`
(doubled-cube injectivity), `hcardK`, `hB_eq` (Ex. 7.3 / paper
Example `bohr_interval` identification) etc. See the report for the
verbatim paper statements and for which of these are genuinely open.

Target, verbatim `Sub288Km8.prop89_of_avg262` (Sub288Km8.lean:573-582):
```
(havg : ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
  ≤ knormPowLoc261 (translate261 (starDens259 B) θ)
      (fun x => convR260 (densR259 A) (densR259 A) x - 1) k)
```
with `A := φ(A₀)`, `B := {2φ(b) : b ∈ C_m}` (paper `B` of Prop. 8.9,
`Sub291Km89Stage.doubledCube263`), `θ := φ(v) + φ(v)` in tree sign
convention (`Sub291Km89Stage.innerExp_translate_star263`, §0 below;
paper writes `D = T_{-2φ(v)}(B⋆B)` under the opposite translate sign).

Contents:
* §0 helpers: convolution nonnegativity, pointwise `|F-1|^k ≥ (3/4)^k`
  from `F ≤ 1/4`, `modMap262` additivity/doubling algebra;
* §1 group-level averaging over good pairs `(a,b) ∈ B × B`
  (`knormPowLoc_translate_star_ge_of_goodPairs264`, hence exact `havg`);
* §2 transport at the Prop. 8.9 constants (`prop89_of_goodPairs264`:
  `‖A⋆A‖_{k',B⋆B} ≥ 1+1/4`, some `k' ≤ 22k`, `ε₀ = 1/4`);
* §3 cube transfer: average over `b,b' ∈ C_m` (niceness (3)) reindexed
  to `B × B` via injectivity of `b ↦ 2φ(b)`;
* §4 niceness (4) ⇒ pointwise `≤ 1/4` on the middle slice, modulo the
  explicitly hypothesised localised representation preservation `hR`
  (NOT the global Freiman hypothesis of `conv_image_le_quarter262`);
* §5 packaged niceness-(3)+(4) theorem, and the Bohr-set corollary
  modulo the Ex. 7.3 identification `hB_eq` + regularity `hreg`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub276Km5

namespace Erdos787Analytic.Sub295Km89Avg

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Pointwise helpers -/

/-- `(densR_A * densR_A)(x) ≥ 0`, via Sub284 `convDens262_nonneg`
(Sub284Km411.lean:522) and the `rfl`-bridge
`Sub291Km89Stage.convDens_eq_convR263` (Sub291Km89Stage.lean:61). -/
theorem conv_dens_nonneg264 {A : Finset G} (hA : A.Nonempty) (x : G) :
    0 ≤ convR260 (densR259 A) (densR259 A) x := by
  rw [← convDens_eq_convR263]
  exact convDens262_nonneg hA hA x

/-- Pointwise core of paper Prop. 8.9 (lines 2526-2528, 2533-2534):
if `0 ≤ F(x) ≤ 1/4` then `|F(x)-1| ≥ 3/4`, hence
`(3/4)^k ≤ |F(x)-1|^k` for every `k`. -/
theorem abs_pow_ge_of_conv_le_quarter264 {A : Finset G} (hA : A.Nonempty)
    {x : G} (hx : convR260 (densR259 A) (densR259 A) x ≤ 1 / 4) (k : ℕ) :
    (3 / 4 : ℝ) ^ k ≤ |convR260 (densR259 A) (densR259 A) x - 1| ^ k := by
  have hnn := conv_dens_nonneg264 hA x
  have habs : (3 / 4 : ℝ) ≤ |convR260 (densR259 A) (densR259 A) x - 1| := by
    rw [abs_of_nonpos (by linarith : convR260 (densR259 A) (densR259 A) x - 1 ≤ 0)]
    linarith
  exact pow_le_pow_left₀ (by norm_num) habs k

/-- `modMap262 N` (Sub285Km7.lean:124, `x ↦ x mod (N₁,…,Nᵣ)`) is
additive (coordinatewise `push_cast`). This is the `hφadd` input of
Sub288's representation lemmas, for the natural embedding. -/
theorem modMap_add264 {r : ℕ} {N : Fin r → ℕ} (a b : Fin r → ℤ) :
    modMap262 N (a + b) = modMap262 N a + modMap262 N b := by
  funext i
  simp only [modMap262, Pi.add_apply]
  push_cast
  ring

/-- The doubled point of paper Prop. 8.9, `2φ(b)`, as used in
Sub291's `doubledCube263` (Sub291Km89Stage.lean:253-254). -/
def doubledPt264 {r : ℕ} (N : Fin r → ℕ) (b : Fin r → ℤ) :
    ∀ i, ZMod (N i) :=
  modMap262 N (fun i => 2 * b i)

/-- `doubledCube263 N m = {2φ(b) : b ∈ C_m}`, definitionally
(Sub291Km89Stage.lean:253-254). -/
theorem doubledCube_eq_image264 {r : ℕ} (N m : Fin r → ℕ) :
    doubledCube263 N m = (cubeBox263 m).image (doubledPt264 N) := rfl

/-- Doubling algebra (paper line 2534): with `θ = φ(v)+φ(v)`,
`φ(v+b-b') + φ(v+b-b') = (2φ(b) - 2φ(b')) + θ`, coordinatewise. -/
theorem doubledEq264 {r : ℕ} {N : Fin r → ℕ} (v b b' : Fin r → ℤ) :
    modMap262 N (v + b - b') + modMap262 N (v + b - b')
      = (doubledPt264 N b - doubledPt264 N b')
        + (modMap262 N v + modMap262 N v) := by
  funext i
  simp only [modMap262, doubledPt264, Pi.add_apply, Pi.sub_apply]
  push_cast
  ring

/-! ## §1. Group-level averaging: good pairs imply exact `havg`

`knormPowLoc261 W f k = ⟨W, |f|^k⟩` (Sub282Km58.lean:49-50) and
Sub291's translate identity
`innerExp_translate_star263` (Sub291Km89Stage.lean:211-225):
`⟨T_θ(B⋆B), f⟩ = (∑_{a,b∈B} f((a-b)+θ))/|B|²`. Restricting the sum
to the good pairs and using §0 gives the bound. This is the
unconditional core of paper line 2534 ⇒ line 2554. -/

theorem knormPowLoc_translate_star_ge_of_goodPairs264
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {d k : ℕ} {θ : G} {Good : Finset (G × G)}
    (hGoodSub : Good ⊆ B ×ˢ B)
    (hpoint : ∀ p ∈ Good,
      convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) ≤ 1 / 4)
    (hprob : ((2 : ℝ) ^ (d + 1))⁻¹ ≤ (Good.card : ℝ) / ((B.card : ℝ) ^ 2)) :
    ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261 (translate261 (starDens259 B) θ)
          (fun x => convR260 (densR259 A) (densR259 A) x - 1) k := by
  classical
  have hknorm : knormPowLoc261 (translate261 (starDens259 B) θ)
        (fun x => convR260 (densR259 A) (densR259 A) x - 1) k
      = (∑ a ∈ B, ∑ b ∈ B,
          |convR260 (densR259 A) (densR259 A) ((a - b) + θ) - 1| ^ k)
        / ((B.card : ℝ) ^ 2) := by
    unfold knormPowLoc261
    rw [locExpect_eq_innerExp263, innerExp_translate_star263 hB]
  have hprod_eq : (∑ a ∈ B, ∑ b ∈ B,
        |convR260 (densR259 A) (densR259 A) ((a - b) + θ) - 1| ^ k)
      = ∑ p ∈ B ×ˢ B,
          |convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) - 1| ^ k :=
    (Finset.sum_product' B B
      (fun a b => |convR260 (densR259 A) (densR259 A) ((a - b) + θ) - 1| ^ k)).symm
  have hgood_le_prod : (∑ p ∈ Good,
        |convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) - 1| ^ k)
      ≤ ∑ p ∈ B ×ˢ B,
          |convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) - 1| ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hGoodSub
      (fun p _ _ => pow_nonneg (abs_nonneg _) _)
  have hgood_ge : (Good.card : ℝ) * (3 / 4) ^ k
      ≤ ∑ p ∈ Good,
          |convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) - 1| ^ k := by
    calc (Good.card : ℝ) * (3 / 4) ^ k = ∑ _p ∈ Good, (3 / 4 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Good,
            |convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) - 1| ^ k :=
          Finset.sum_le_sum fun p hp =>
            abs_pow_ge_of_conv_le_quarter264 hA (hpoint p hp) k
  have hBsqpos : (0 : ℝ) < (B.card : ℝ) ^ 2 :=
    pow_pos (cardA_posR259 hB) 2
  have step3 : (Good.card : ℝ) * (3 / 4) ^ k / ((B.card : ℝ) ^ 2)
      ≤ (∑ p ∈ B ×ˢ B,
          |convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) - 1| ^ k)
        / ((B.card : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right (le_trans hgood_ge hgood_le_prod)
      (inv_nonneg.mpr hBsqpos.le)
    simpa [div_eq_mul_inv] using hmul
  calc ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ ((Good.card : ℝ) / ((B.card : ℝ) ^ 2)) * (3 / 4) ^ k :=
        mul_le_mul_of_nonneg_right hprob (pow_nonneg (by norm_num) _)
    _ = (Good.card : ℝ) * (3 / 4) ^ k / ((B.card : ℝ) ^ 2) := by ring
    _ ≤ (∑ p ∈ B ×ˢ B,
          |convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) - 1| ^ k)
        / ((B.card : ℝ) ^ 2) := step3
    _ = knormPowLoc261 (translate261 (starDens259 B) θ)
          (fun x => convR260 (densR259 A) (densR259 A) x - 1) k := by
        rw [hknorm, hprod_eq]

/-- **Exact `havg` of `Sub288Km8.prop89_of_avg262`**, from good pairs. -/
theorem havg_of_goodPairs264 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) {d k : ℕ} {θ : G} {Good : Finset (G × G)}
    (hGoodSub : Good ⊆ B ×ˢ B)
    (hpoint : ∀ p ∈ Good,
      convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) ≤ 1 / 4)
    (hprob : ((2 : ℝ) ^ (d + 1))⁻¹ ≤ (Good.card : ℝ) / ((B.card : ℝ) ^ 2)) :
    ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261 (translate261 (starDens259 B) θ)
          (fun x => convR260 (densR259 A) (densR259 A) x - 1) k :=
  knormPowLoc_translate_star_ge_of_goodPairs264 hA hB hGoodSub hpoint hprob

/-! ## §2. Constants at `ε₀ = 1/4` (Sub288 transport chain)

Sub288 `deviation_of_locExpect_ge262` (Sub288Km8.lean:514-539):
`havg` + `2^(d+1) ≤ (3/2)^k` ⇒ `‖φ(A)*φ(A)-1‖_{k,T_θ(B⋆B)} ≥ 1/2`
(paper line 2555-2557: `2^{-(d+1)/k}·(3/4) ≥ 1/2` from
`2^{(d+1)/k} ≤ 3/2`). Sub288 `prop89_transport262`
(Sub288Km8.lean:544-567) then applies Sub282 Lem. 5.8
(`lemma58_local_decoupling_density261`, Sub282Km58.lean:495) and
Lem. 5.9 (`lemma59_local_lower261`, Sub282Km58.lean:1026, bound
`k' ≤ 11k/ε` at `ε = 1/2`) to get `k' ≤ 22k` and
`‖φ(A)⋆φ(A)‖_{k',B⋆B} ≥ 1+1/4`, i.e. `ε₀ = 1/4` in
`Sub291Km89Stage.prop89_then_lemma84_of_stage12_263`. -/

/-- **Prop. 8.9 conclusion from good pairs** (via Sub288 transport). -/
theorem prop89_of_goodPairs264 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) {d k : ℕ} (hkE : Even k) (hk2 : 2 ≤ k) (θ : G)
    (hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ k)
    {Good : Finset (G × G)} (hGoodSub : Good ⊆ B ×ˢ B)
    (hpoint : ∀ p ∈ Good,
      convR260 (densR259 A) (densR259 A) ((p.1 - p.2) + θ) ≤ 1 / 4)
    (hprob : ((2 : ℝ) ^ (d + 1))⁻¹ ≤ (Good.card : ℝ) / ((B.card : ℝ) ^ 2)) :
    ∃ k' : ℕ, 0 < k' ∧ (k' : ℝ) ≤ 22 * (k : ℝ)
      ∧ 1 + 1 / 4 ≤ knormLoc261 (starDens259 B) (starDens259 A) k' :=
  prop89_of_avg262 hA hB hkE hk2 θ hchoice
    (havg_of_goodPairs264 hA hB hGoodSub hpoint hprob)

/-- The paper's choice `2^{(d+1)/k} ≤ 3/2` (line 2555) is realisable
by some even `k ≥ 2` (Archimedean: `(3/2)^K` unbounded). No `O(d)`
bound on this `k` is claimed here; paper Prop. 8.9 states
`k ≤ O(d)`, which needs the logarithmic estimate
`k ≈ (d+1)/log₂(3/2)`. -/
theorem exists_even_k_choice264 (d : ℕ) :
    ∃ k : ℕ, Even k ∧ 2 ≤ k ∧ (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ k := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (d + 1))
    (show (1 : ℝ) < 3 / 2 by norm_num)
  refine ⟨2 * (K + 1), ⟨K + 1, by ring⟩, by omega, ?_⟩
  exact le_trans hK.le
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega))

/-! ## §3. Cube transfer: niceness (3) over `C_m` becomes the `B×B` average

Paper `C_m = ∏ᵢ[-mᵢ,mᵢ]` is Sub291's `cubeBox263 m`
(Sub291Km89Stage.lean:244-249). The reindexing needs injectivity of
`b ↦ 2φ(b)` on `C_m` — hypothesis `hinj` below (route: coordinate
values `2bᵢ ∈ [-2mᵢ,2mᵢ]` distinct mod `Nᵢ` once `4mᵢ < Nᵢ`; with
paper `mᵢ = ⌊δNᵢ/3⌋`, `δ ≤ 1/2`, this is `4δ/3 < 1` asymptotically,
but floors/edge cases are part of the flagged input). Without
`hinj`, `B⋆B`-average weights pairs by multiplicity and is NOT the
uniform `C_m × C_m` average of niceness (3). -/

theorem cubeBox263_nonempty264 {r : ℕ} (m : Fin r → ℕ) :
    (cubeBox263 m).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_cubeBox263]
  intro i
  simp only [Pi.zero_apply]
  exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

/-- Good pairs of niceness (3): `{(b,b') ∈ C_m² : v+b-b' ∈ A₀}`.
Its normalised card is `𝔼_{b,b'} 𝟙_{A₀}(v+b-b')` (paper line 2490). -/
noncomputable def goodCube264 {r : ℕ} (v : Fin r → ℤ) (m : Fin r → ℕ)
    (A₀ : Finset (Fin r → ℤ)) : Finset ((Fin r → ℤ) × (Fin r → ℤ)) :=
  ((cubeBox263 m) ×ˢ (cubeBox263 m)).filter (fun p => v + p.1 - p.2 ∈ A₀)

theorem mem_goodCube264 {r : ℕ} {v : Fin r → ℤ} {m : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {p : (Fin r → ℤ) × (Fin r → ℤ)} :
    p ∈ goodCube264 v m A₀ ↔
      p.1 ∈ cubeBox263 m ∧ p.2 ∈ cubeBox263 m ∧ v + p.1 - p.2 ∈ A₀ := by
  simp [goodCube264, Finset.mem_product, Finset.mem_filter, and_assoc]

theorem havg_of_goodCube264 {r : ℕ} {N m : Fin r → ℕ} [∀ i, NeZero (N i)]
    {v : Fin r → ℤ}
    {A₀ : Finset (Fin r → ℤ)} (hA₀ : A₀.Nonempty)
    (hinj : Set.InjOn (doubledPt264 N) ↑(cubeBox263 m))
    {d k : ℕ}
    (hprob : ((2 : ℝ) ^ (d + 1))⁻¹
      ≤ ((goodCube264 v m A₀).card : ℝ) / ((cubeBox263 m).card : ℝ) ^ 2)
    (hpointCube : ∀ p ∈ goodCube264 v m A₀,
      convR260 (densR259 (A₀.image (modMap262 N)))
          (densR259 (A₀.image (modMap262 N)))
        ((doubledPt264 N p.1 - doubledPt264 N p.2)
          + (modMap262 N v + modMap262 N v)) ≤ 1 / 4) :
    ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261
          (translate261 (starDens259 (doubledCube263 N m))
            (modMap262 N v + modMap262 N v))
          (fun x => convR260 (densR259 (A₀.image (modMap262 N)))
            (densR259 (A₀.image (modMap262 N))) x - 1) k := by
  classical
  have hCne : (cubeBox263 m).Nonempty := cubeBox263_nonempty264 m
  have hBne : (doubledCube263 N m).Nonempty := by
    rw [doubledCube_eq_image264]
    exact hCne.image _
  have hA₂ne : (A₀.image (modMap262 N)).Nonempty := hA₀.image _
  have hBcard : ((doubledCube263 N m).card : ℝ)
      = ((cubeBox263 m).card : ℝ) := by
    rw [doubledCube_eq_image264]
    exact_mod_cast Finset.card_image_of_injOn hinj
  have hmem : ∀ p ∈ goodCube264 v m A₀,
      p.1 ∈ cubeBox263 m ∧ p.2 ∈ cubeBox263 m := fun p hp =>
    ⟨(mem_goodCube264.mp hp).1, (mem_goodCube264.mp hp).2.1⟩
  have hpairinj : Set.InjOn
      (fun p : (Fin r → ℤ) × (Fin r → ℤ) =>
        (doubledPt264 N p.1, doubledPt264 N p.2)) ↑(goodCube264 v m A₀) := by
    intro p hp q hq hpq
    have hpC := hmem p (Finset.mem_coe.mp hp)
    have hqC := hmem q (Finset.mem_coe.mp hq)
    exact Prod.ext (hinj hpC.1 hqC.1 (congrArg Prod.fst hpq))
      (hinj hpC.2 hqC.2 (congrArg Prod.snd hpq))
  set GoodB := (goodCube264 v m A₀).image
    (fun p => (doubledPt264 N p.1, doubledPt264 N p.2)) with hGoodBdef
  have hGoodcard : GoodB.card = (goodCube264 v m A₀).card :=
    Finset.card_image_of_injOn hpairinj
  have hSub : GoodB ⊆ doubledCube263 N m ×ˢ doubledCube263 N m := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hpC := hmem p hp
    rw [doubledCube_eq_image264]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨p.1, hpC.1, rfl⟩,
       Finset.mem_image.mpr ⟨p.2, hpC.2, rfl⟩⟩
  have hpointB : ∀ p ∈ GoodB,
      convR260 (densR259 (A₀.image (modMap262 N)))
          (densR259 (A₀.image (modMap262 N)))
        ((p.1 - p.2) + (modMap262 N v + modMap262 N v)) ≤ 1 / 4 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hpointCube q hq
  have hprobB : ((2 : ℝ) ^ (d + 1))⁻¹
      ≤ (GoodB.card : ℝ) / ((doubledCube263 N m).card : ℝ) ^ 2 := by
    rw [hGoodcard, hBcard]
    exact hprob
  exact knormPowLoc_translate_star_ge_of_goodPairs264 hA₂ne hBne hSub
    hpointB hprobB

/-! ## §4. Niceness (4) ⇒ pointwise `≤ 1/4` on the middle slice

Paper (4): `max_{z∈A} R_A(2z) ≤ (μ/4)·|A|` (lines 2491-2493), used in
Prop. 8.9 only for `z ∈ A ∩ M` (lines 2521-2528):
`R_{φ(A)}(2φz) = R_A(2z) ≤ |A|²/(4|G|)`, whence
`(φ(A)*φ(A))(2φz) = (|G|/|A|²)·R_{φ(A)}(2φz) ≤ 1/4`.

Tree route: Sub288 `conv_le_quarter_of_rPlus_le262`
(Sub288Km8.lean:470-482) at the embedded set — no Freiman hypothesis.
Sub288 `conv_image_le_quarter262` (Sub288Km8.lean:487-503) is NOT
used: it assumes the global `Freiman2HomG262 A φ`, whereas the paper
needs only the localised middle-slice lifting (x,y ∈ upper portion,
z ∈ middle slice ⇒ mod-`N` equality lifts to `ℤ`, Def. 8.6 lines
2457-2461; tree `Sub288Km8.modEq_add_eq_of_mid262`,
Sub288Km8.lean:372-410). The global hypothesis is false for
`φ : U → G` in general (wrap `x+y = 2z+N` is possible off the middle
slice). Hence `hR` below is the exact localised input. -/

section Niceness4

variable {r : ℕ} {N : Fin r → ℕ}

/-- Niceness (4) in tree form ⇒ `(φ(A₀)*φ(A₀))(2φz) ≤ 1/4` for
`z ∈ A₀ ∩ M`, modulo: `hR` localised representation preservation
(`R_{φ(A₀)}(2φz) = R_{A₀}(2z)` — paper line 2524, via
`modEq_add_eq_of_mid262` coordinatewise; see report gap G2),
`hcardIm` (`φ` injective on `A₀`, e.g. on `box261 N`), `hcardK`
(`|∀i, ZMod (N i)| = |box261 N| = ∏Nᵢ`; route `Fintype.card_pi`,
`ZMod.card`, Sub281 `card_box261`). Here `μ = |A₀|/|box261 N|`
(Sub281 `density261`, Sub281Km6.lean:101) = paper `|A|/(∏Nᵢ)`. -/
theorem conv_le_quarter_of_niceness4_264 [∀ i, NeZero (N i)]
    {A₀ M : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hR : ∀ z ∈ A₀, z ∈ M →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {z : Fin r → ℤ} (hzA : z ∈ A₀) (hzM : z ∈ M) :
    convR260 (densR259 (A₀.image (modMap262 N)))
        (densR259 (A₀.image (modMap262 N)))
      (modMap262 N z + modMap262 N z) ≤ 1 / 4 := by
  have hA₂ne : (A₀.image (modMap262 N)).Nonempty := hA₀.image _
  apply conv_le_quarter_of_rPlus_le262 hA₂ne
  rw [hR z hzA hzM, hcardIm, hcardK]
  refine le_trans (h4 z hzA) (le_of_eq ?_)
  have hne : ((box261 N).card : ℝ) ≠ 0 := ne_of_gt hBoxpos
  field_simp

end Niceness4

/-! ## §5. Packaged niceness (3)+(4), and the Bohr corollary

Paper (3) is the expectation form (line 2490); `h3` below is that
statement with `μ = density261 A₀ (box261 N)`. Combined with
`hμd : (2^d)⁻¹ ≤ μ` (paper Prop. 8.9 hypothesis `μ ≥ 2^{-d}`,
line 2501, with `d` cast to `ℕ`; note `((2^(d+1)):ℝ)⁻¹ = (2^d)⁻¹/2`)
it gives `hprob` of §3. The remaining geometric input is `hvmid`:
paper line 2532 asserts `v+b-b' ∈ M` "by construction" — see report
gap G1: with the paper's literal `vᵢ = ⌊(½+δ/2)Nᵢ⌋`,
`mᵢ = ⌊δNᵢ/3⌋`, `M = ∏[Nᵢ/2, Nᵢ/2+δNᵢ]`, this is asymptotically
FALSE (`vᵢ-2mᵢ ≈ (½-δ/6)Nᵢ < Nᵢ/2`), so `hvmid` must not be read as
discharged by the paper constants. -/

theorem inv_pow_succ_half264 (d : ℕ) :
    ((2 : ℝ) ^ (d + 1))⁻¹ = ((2 : ℝ) ^ d)⁻¹ / 2 := by
  rw [pow_succ, mul_inv]
  ring

theorem prob_goodCube_eq264 {r : ℕ} {v : Fin r → ℤ} {m : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} :
    ((goodCube264 v m A₀).card : ℝ) / ((cubeBox263 m).card : ℝ) ^ 2
      = (∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
          if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m).card : ℝ) ^ 2 := by
  classical
  congr 1
  have h1 : ((goodCube264 v m A₀).card : ℝ)
      = ∑ p ∈ (cubeBox263 m) ×ˢ (cubeBox263 m),
          if v + p.1 - p.2 ∈ A₀ then (1 : ℝ) else 0 := by
    simp [goodCube264, Finset.sum_boole]
  rw [h1]
  exact Finset.sum_product' (cubeBox263 m) (cubeBox263 m)
    (fun b b' => if v + b - b' ∈ A₀ then (1 : ℝ) else 0)

theorem havg_of_niceness34_264 {r : ℕ} {N m : Fin r → ℕ} [∀ i, NeZero (N i)]
    {v : Fin r → ℤ}
    {A₀ M : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hinj : Set.InjOn (doubledPt264 N) ↑(cubeBox263 m))
    (hvmid : ∀ b ∈ cubeBox263 m, ∀ b' ∈ cubeBox263 m, v + b - b' ∈ M)
    (hR : ∀ z ∈ A₀, z ∈ M →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {d k : ℕ}
    (h3 : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
          if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m).card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d)⁻¹ ≤ density261 A₀ (box261 N)) :
    ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261
          (translate261 (starDens259 (doubledCube263 N m))
            (modMap262 N v + modMap262 N v))
          (fun x => convR260 (densR259 (A₀.image (modMap262 N)))
            (densR259 (A₀.image (modMap262 N))) x - 1) k := by
  classical
  have hprob : ((2 : ℝ) ^ (d + 1))⁻¹
      ≤ ((goodCube264 v m A₀).card : ℝ) / ((cubeBox263 m).card : ℝ) ^ 2 := by
    rw [prob_goodCube_eq264, inv_pow_succ_half264]
    refine le_trans ?_ h3
    have hmul := mul_le_mul_of_nonneg_right hμd
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    calc ((2 : ℝ) ^ d)⁻¹ / 2 = ((2 : ℝ) ^ d)⁻¹ * (1 / 2) := by ring
      _ ≤ density261 A₀ (box261 N) * (1 / 2) := hmul
      _ = density261 A₀ (box261 N) / 2 := by ring
  have hpointCube : ∀ p ∈ goodCube264 v m A₀,
      convR260 (densR259 (A₀.image (modMap262 N)))
          (densR259 (A₀.image (modMap262 N)))
        ((doubledPt264 N p.1 - doubledPt264 N p.2)
          + (modMap262 N v + modMap262 N v)) ≤ 1 / 4 := by
    intro p hp
    have hp' := mem_goodCube264.mp hp
    have hconv := conv_le_quarter_of_niceness4_264 hA₀ hBoxpos hR hcardIm
      hcardK h4 hp'.2.2 (hvmid p.1 hp'.1 p.2 hp'.2.1)
    rwa [doubledEq264 v p.1 p.2] at hconv
  exact havg_of_goodCube264 hA₀ hinj hprob hpointCube

/-! ### Ex. 7.3 / Example `bohr_interval`: doubled cube = Bohr set

Paper lines 2543-2551: with `αᵢ` inverse of `2 mod Nᵢ`,
`γᵢ(x) = e^{2πiαᵢxᵢ/Nᵢ}`, `B = Bohr(Γ,ρ)` for some `ρ ≥ Ω(δ)`,
regular by `|B_{1±η}| ≤ (1+ηr)|B|`-type estimates. Tree inputs:
`BohrSets.bohrSet` (BohrSets.lean:27), `zero_mem_bohrSet`
(BohrSets.lean:34), `IsRegularBohr` (BohrSets.lean:98, in-tree
`100r` form). The identification needed downstream is split in the
report (§4, E1-E3): exact set equality at one ρ (quantisation over
all coordinates simultaneously), regularity at the SAME ρ, and
`Γ.card = r` with `ρ ≥ Ω(δ)`. Here `hB_eq`/`hreg` are hypotheses;
`havg` itself needs only `hB_eq` (rewrite of the `B⋆B` weight).
Safety transfers from Sub291 `doubledCube_isSafe288263`
(Sub291Km89Stage.lean:382-387). -/

theorem bohr_isSafe_of_doubledCube_eq264 {r : ℕ} {N m : Fin r → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, 0 < N i) {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hm : ∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ))
    {A₀ : Finset (Fin r → ℤ)} (hA₀U : A₀ ⊆ upperBox262 δ N)
    {Γ : Finset (AddChar (∀ i, ZMod (N i)) ℂ)} {ρ : ℝ}
    (hB_eq : doubledCube263 N m = bohrSet Γ ρ) :
    IsSafe262 A₀ (modMap262 N) (bohrSet Γ ρ) := by
  rw [← hB_eq]
  exact doubledCube_isSafe288263 hN hδ0 hδle hm hA₀U

/-- **Prop. 8.9 conclusion in Bohr form, modulo Ex. 7.3**:
`‖φ(A₀)⋆φ(A₀)‖_{k',B⋆B} ≥ 1+1/4` for `B = Bohr(Γ,ρ)`, some
`k' ≤ 22k` (Sub288 constants). `hreg : IsRegularBohr Γ ρ` is not
used for `havg`/transport; it is the input Sub291 stage1 needs
downstream (`stage1_of_isRegular263`). -/
theorem prop89_bohr_of_niceness34_264 {r : ℕ} {N m : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    {v : Fin r → ℤ} {A₀ M : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hinj : Set.InjOn (doubledPt264 N) ↑(cubeBox263 m))
    (hvmid : ∀ b ∈ cubeBox263 m, ∀ b' ∈ cubeBox263 m, v + b - b' ∈ M)
    (hR : ∀ z ∈ A₀, z ∈ M →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {d k : ℕ} (hkE : Even k) (hk2 : 2 ≤ k)
    (hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ k)
    (h3 : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
          if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m).card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d)⁻¹ ≤ density261 A₀ (box261 N))
    {Γ : Finset (AddChar (∀ i, ZMod (N i)) ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB_eq : doubledCube263 N m = bohrSet Γ ρ)
    (_hreg : IsRegularBohr Γ ρ) :
    ∃ k' : ℕ, 0 < k' ∧ (k' : ℝ) ≤ 22 * (k : ℝ)
      ∧ 1 + 1 / 4 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
          (starDens259 (A₀.image (modMap262 N))) k' := by
  have havg := havg_of_niceness34_264 (d := d) (k := k) hA₀ hBoxpos hinj hvmid
    hR hcardIm hcardK h4 h3 hμd
  rw [hB_eq] at havg
  exact prop89_of_avg262 (hA₀.image _) ⟨0, zero_mem_bohrSet hρ⟩
    hkE hk2 _ hchoice havg

end Erdos787Analytic.Sub295Km89Avg
