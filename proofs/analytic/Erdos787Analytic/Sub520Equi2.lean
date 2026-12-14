import Erdos787Analytic.Sub515Dom
import Erdos787Analytic.Sub504Equi
import Erdos787Analytic.Sub511Defect
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.Sub510Fibre

/-!
# Sub489 (second pass) — relative Dens489, same-centre Dom438 modulo Row/Moment,
# and the sampler budget obstruction

Scratch only: `C:\Temp\opencode\sub489_equi2.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub520Equi2`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub489_equi2.lean` (retry once). No placeholders.

## Verdict in one paragraph

Sub504's fibre constancy is exact and is reproved here at the level of
densities (`densAt489_eq_of_add_coordKer489`): `dens_S(x+B')` for
`B' = Bohr(Γ,ρ')` depends only on the `Φ_γ`-fibre of `x`.  The *absolute*
form `dens_S(x+B') ∈ α[1-ε,1+ε]` is false in general
(`abs_dens489_false489`, at `S = B'`, `x = 0`, where the density is `1`
but `α = |B'|/|G| < 1`); the only possible normalisation is the
*relative* one, `dens_S(x+B') / dens_S(x₀+B) ∈ [1-εeq, 1+εeq]`, stated
exactly as `Dens489Good489` below (on a good shift set `𝒢`, not on the
whole translate `x₀+Bohr(Γ,ρ/2)`).  Dens489 is **not** proved here: the
sampler route to it is priced out in §4.  A pointwise bound extracted
from the Sub511 spectral `L²` defect loses `√N`
(`norm_sq_le_card_mul_l2sq489`, `defect_pointwise_sq_le489`), so relative
error `εeq` at reference density `α·α_L` forces
`epsp² ≤ εeq²·α_L/N` (`epsp_sq_le489`), hence
`log(epsp⁻¹) ≥ (log N)/2` (`log_inv_epsp_ge489`) and the Sub317 budget
at `p=2, kk=1` satisfies `DexpMin489 K epsp > log N`
(`DexpMin_gt_log489`), i.e. `exp(-Dexp)·|Bohr| < 1`
(`sampler_density_lt_one489`): the density guarantee is vacuous at the
required accuracy, and the spectral dimension price `16/(α·epsp²)` is
already `≥ N` (`spectral_price_ge489`).  What *is* proved is the
conditional same-centre Dom438 (§6): modulo the precisely stated
base-density upper bound, `Row489` and `Moment489` (the C2/G2k tests),
`Dens489Good489` yields (via Sub515 `paired_scales488`) the Dom438
bundle, with the sub-piece lower bound
`dens_S(x+B') ≥ (1-εeq)·γ_j` on the good set.  Row itself needs
correlation content beyond Dens489 marginals: §7 formalises the
`L¹`-deficit → kept-mass Markov step (`kept_card_ge_of_l1_489`) and the
Fin-4 datum (`marginals_not_intersection489`) showing marginal
densities alone do not lower-bound the relevant intersection count.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub504Equi
open Erdos787Analytic.Sub511Defect
open Erdos787Analytic.Sub515Dom

namespace Erdos787Analytic.Sub520Equi2

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Densities and exact fibre constancy (Sub504, reproved on densities) -/

/-- Density of `S` in the translate `x + B` (generic finite abelian `G`;
for `G = ZMod N` this is Sub515 `dens488`, see `densAt489_eq_dens488489`). -/
noncomputable def densAt489 (S B : Finset G) (x : G) : ℝ :=
  ((S.filter (fun s => s - x ∈ B)).card : ℝ) / (B.card : ℝ)

/-- `densAt489` agrees with Sub515's `dens488` on `ZMod N`. -/
theorem densAt489_eq_dens488489 {N : ℕ} (S B : Finset (ZMod N)) (x : ZMod N) :
    densAt489 S B x = dens488 S B x := by
  simp [densAt489, dens488, piece488]

/-- Negation preserves `coordKer`. -/
theorem neg_mem_coordKer489 {r : ℕ} {γ : Fin r → AddChar G ℂ} {y : G}
    (hy : y ∈ coordKer γ) : -y ∈ coordKer γ := by
  rw [mem_coordKer] at hy ⊢
  intro i
  have h1 : γ i (-y) = (γ i y)⁻¹ := by
    have heq : (-y) = 0 - y := by simp
    rw [heq, AddChar.map_sub_eq_div]
    simp
  rw [h1, hy i, inv_one]

/-- **Exact fibre constancy of sub-piece densities.**  For
`B' = Bohr(Γ,ρ')` and `y ∈ coordKer γ`, `dens_S((x+y)+B') = dens_S(x+B')`
exactly: the filters `{s ∈ S | s-x ∈ B'}` are equal as sets, since Bohr
membership is `coordKer`-periodic (Sub504
`bohrSet_add_mem_iff486`).  Hence the smoothed density depends only on
`Φ_γ(x)` — no defect, no `epsp`. -/
theorem densAt489_eq_of_add_coordKer489 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ' : ℝ} {S : Finset G} {x y : G} (hy : y ∈ coordKer γ) :
    densAt489 S (bohrSet (Finset.univ.image γ) ρ') (x + y) =
      densAt489 S (bohrSet (Finset.univ.image γ) ρ') x := by
  classical
  unfold densAt489
  congr 2
  congr 1
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hsS, hsB⟩
    refine ⟨hsS, ?_⟩
    have heq : s - (x + y) = (s - x) + (-y) := by abel
    rw [heq] at hsB
    have hneg := neg_mem_coordKer489 hy
    exact (bohrSet_add_mem_iff486 hneg).mp hsB
  · rintro ⟨hsS, hsB⟩
    refine ⟨hsS, ?_⟩
    have hkey : (s - (x + y)) + y ∈ bohrSet (Finset.univ.image γ) ρ' := by
      have heq : (s - (x + y)) + y = s - x := by abel
      rw [heq]
      exact hsB
    exact (bohrSet_add_mem_iff486 hy).mp hkey

/-- The Sub504 convolution form of the same statement (alias check). -/
theorem convExp_fibre_const489 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ' : ℝ}
    {A : Finset G} {y : G} (hy : y ∈ coordKer γ) (z : G) :
    convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ')) (z + y) =
      convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ')) z :=
  Sub504Equi.convExp_ind_bohr_add_ker486 hy z

/-! ## §2. The absolute form of Dens489 is false; relative is the only form -/

/-- At `S = B'`, `x = 0`: `dens = 1` exactly (for `B'` nonempty). -/
theorem densAt489_self_eq_one489 {B' : Finset G} (hB' : B'.Nonempty) :
    densAt489 B' B' 0 = 1 := by
  classical
  have hcard : ((B'.card : ℝ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB').ne'
  unfold densAt489
  have hfilt : B'.filter (fun s => s - (0 : G) ∈ B') = B' := by
    ext s
    simp
  rw [hfilt, div_self hcard]

/-- **Absolute Dens489 is false.**  With `S = B'` a proper nonempty subset,
`α = |B'|/|G| < 1` and `dens_S(0+B') = 1`, so
`dens ≤ (1+εeq)·α` fails whenever `(1+εeq)·α < 1`.  (E.g. `S` a Bohr piece
itself: interior sub-piece densities are `≈1`, not `≈α`.)  The correct
normalisation is relative to `dens_S(x₀+B)`, cf. `Dens489Good489`. -/
theorem abs_dens489_false489 {B' : Finset G} (hB' : B'.Nonempty) {εeq : ℝ}
    (hsmall : (1 + εeq) * (((B'.card : ℝ)) / (Fintype.card G : ℝ)) < 1) :
    ¬ densAt489 B' B' 0 ≤
      (1 + εeq) * (((B'.card : ℝ)) / (Fintype.card G : ℝ)) := by
  rw [densAt489_self_eq_one489 hB']
  exact not_le.mpr hsmall

/-! ## §3. Pointwise-from-`L²`: the `√N` loss, and the Sub511 spectral defect -/

/-- **Pointwise ≤ √N · `L²`:** `‖f x‖² ≤ |G| · l2sq262 f` for every `x`.
This single-term bound is the entire loss in passing from the Sub511
`L²` defect to pointwise sub-piece densities. -/
theorem norm_sq_le_card_mul_l2sq489 (f : G → ℂ) (x : G) :
    ‖f x‖ ^ 2 ≤ (Fintype.card G : ℝ) * l2sq262 f := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsingle : ‖f x‖ ^ 2 ≤ ∑ y : G, ‖f y‖ ^ 2 :=
    Finset.single_le_sum (fun y _ => sq_nonneg (‖f y‖)) (Finset.mem_univ x)
  unfold l2sq262
  calc ‖f x‖ ^ 2 ≤ ∑ y : G, ‖f y‖ ^ 2 := hsingle
    _ = (Fintype.card G : ℝ) * (((Fintype.card G : ℝ))⁻¹ *
          (∑ y : G, ‖f y‖ ^ 2)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]

/-- **Pointwise defect at a spectral shift:** for `t` in the Sub511
spectral Bohr set `Bohr(Γ₀ ∪ Spec_{epsp/4}(μ_A), min ρ (epsp/2))`, every
`x` satisfies
`‖(1_A*1_L)(x+t) - (1_A*1_L)(x)‖² ≤ |G| · epsp² · α_A² · α_L`.
The factor `|G|` is unavoidable from `L²` data alone (§3 first lemma). -/
theorem defect_pointwise_sq_le489 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {epsp : ℝ} (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    {t : G}
    (ht : t ∈ bohrSet (Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
        (densityOfSubset A) (epsp / 4)) (min ρ (epsp / 2))) (x : G) :
    ‖convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x‖ ^ 2 ≤
      (Fintype.card G : ℝ) * (epsp ^ 2 *
        (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
  have h1 := norm_sq_le_card_mul_l2sq489
    (fun y => convExp (indFun263 A) (indFun263 L) (y + t) -
      convExp (indFun263 A) (indFun263 L) y) x
  have h2 := Sub511Defect.pointwise_spectral487 (L := L) hA hρ0 hρ2 he0 he1 t ht
  rw [Sub511Defect.sq_spectral_rhs487] at h2
  refine le_trans h1 ?_
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-! ## §4. The budget obstruction: required `epsp` makes the sampler vacuous -/

/-- Scalar price form: relative error `εeq` against reference value
`α·α_L`, via the §3 pointwise bound `N·epsp²·α²·α_L ≤ (εeq·α·α_L)²`,
forces `epsp² ≤ εeq²·α_L/N`. -/
theorem epsp_sq_le489 {N α αL εeq epsp : ℝ} (hN : 0 < N) (hα : 0 < α)
    (hαL : 0 < αL) (_hepsp : 0 < epsp)
    (hrel : N * epsp ^ 2 * α ^ 2 * αL ≤ (εeq * (α * αL)) ^ 2) :
    epsp ^ 2 ≤ εeq ^ 2 * αL / N := by
  have hpos : (0 : ℝ) < α ^ 2 * αL := mul_pos (pow_pos hα 2) hαL
  have hcancel : N * epsp ^ 2 ≤ εeq ^ 2 * αL := by
    refine (mul_le_mul_iff_left₀ hpos).mp ?_
    calc (N * epsp ^ 2) * (α ^ 2 * αL) = N * epsp ^ 2 * α ^ 2 * αL := by ring
      _ ≤ (εeq * (α * αL)) ^ 2 := hrel
      _ = (εeq ^ 2 * αL) * (α ^ 2 * αL) := by ring
  rw [le_div_iff₀ hN]
  have e : epsp ^ 2 * N = N * epsp ^ 2 := by ring
  rw [e]
  exact hcancel

/-- `εeq²·α_L ≤ 1` when `0 ≤ εeq ≤ 1`, `0 ≤ α_L ≤ 1`. -/
theorem epsq_mul_le_one489 {αL εeq : ℝ} (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hα0 : 0 ≤ αL) (hα1 : αL ≤ 1) : εeq ^ 2 * αL ≤ 1 := by
  have hεsq : εeq ^ 2 ≤ 1 := pow_le_one₀ hε0 hε1
  calc εeq ^ 2 * αL ≤ 1 * 1 :=
        mul_le_mul hεsq hα1 hα0 (by norm_num)
    _ = 1 := by norm_num

/-- **Log form of the price:** `epsp² ≤ εeq²α_L/N` with `α_L, εeq ≤ 1`
gives `(log N)/2 ≤ log(epsp⁻¹)`, i.e. `log(1/epsp) ≥ (1/2) log N`. -/
theorem log_inv_epsp_ge489 {N αL εeq epsp : ℝ} (hN : 0 < N) (hepsp : 0 < epsp)
    (hα0 : 0 ≤ αL) (hα1 : αL ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (h : epsp ^ 2 ≤ εeq ^ 2 * αL / N) :
    Real.log N / 2 ≤ Real.log epsp⁻¹ := by
  have hαε : εeq ^ 2 * αL ≤ 1 := epsq_mul_le_one489 hε0 hε1 hα0 hα1
  have hle1 : epsp ^ 2 ≤ 1 / N := by
    refine le_trans h ?_
    exact (div_le_div_iff_of_pos_right hN).mpr hαε
  have hprod : N * epsp ^ 2 ≤ 1 := by
    have h2 : N * epsp ^ 2 ≤ N * (1 / N) :=
      mul_le_mul_of_nonneg_left hle1 hN.le
    rwa [mul_one_div_cancel hN.ne'] at h2
  have hpos2 : (0 : ℝ) < epsp ^ 2 := pow_pos hepsp 2
  have hNle : N ≤ (epsp⁻¹) ^ 2 := by
    have h3 : N ≤ 1 / epsp ^ 2 := (le_div_iff₀ hpos2).mpr hprod
    rwa [one_div, ← inv_pow] at h3
  have hsqrt : Real.sqrt N ≤ epsp⁻¹ := by
    calc Real.sqrt N ≤ Real.sqrt ((epsp⁻¹) ^ 2) := Real.sqrt_le_sqrt hNle
      _ = epsp⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hepsp.le)
  have hlog : Real.log (Real.sqrt N) ≤ Real.log epsp⁻¹ :=
    Real.log_le_log (Real.sqrt_pos.mpr hN) hsqrt
  rwa [Real.log_sqrt hN.le] at hlog

/-- The minimal Sub317 budget at `p=2, kk=1`:
`DexpMin489 K epsp = C0268·2·log(2K)/epsp² + 1`. -/
noncomputable def DexpMin489 (K epsp : ℝ) : ℝ :=
  C0268 * 2 * Real.log (2 * K) / epsp ^ 2 + 1

/-- `1 ≤ C0268·2·log(2K)` for `K ≥ 1` (`C0268 = 4096001`, `log 2 ≥ 1/2`). -/
theorem one_le_C0268_factor489 {K : ℝ} (hK : 1 ≤ K) :
    1 ≤ C0268 * 2 * Real.log (2 * K) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogle : Real.log 2 ≤ Real.log (2 * K) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hCpos : (0 : ℝ) < C0268 * 2 := mul_pos C0268_pos268 (by norm_num)
  calc (1 : ℝ) ≤ (C0268 * 2) * (1 / 2) := by
        unfold C0268
        norm_num
    _ ≤ (C0268 * 2) * Real.log (2 * K) :=
        mul_le_mul_of_nonneg_left (le_trans hlog2 hlogle) hCpos.le
    _ = C0268 * 2 * Real.log (2 * K) := by ring

/-- **Budget obstruction:** at any `epsp` fine enough for relative error
`εeq` via §3, the Sub317 budget exceeds `log N`:
`log N < DexpMin489 K epsp`.  Hence `exp(-DexpMin489)·|Bohr| < 1`
(next lemma): the sampler density guarantee certifies fewer than one
shift.  The same computation with `α, α_L, εeq ≤ 1` gives
`(log N)/2 ≤ log(1/epsp)` above; here the full budget is compared. -/
theorem DexpMin_gt_log489 {K N αL εeq epsp : ℝ} (hK : 1 ≤ K)
    (hN : 0 < N) (hepsp : 0 < epsp) (hα0 : 0 < αL) (hα1 : αL ≤ 1)
    (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1) (hεpos : 0 < εeq)
    (h : epsp ^ 2 ≤ εeq ^ 2 * αL / N) :
    Real.log N < DexpMin489 K epsp := by
  have hαεle : εeq ^ 2 * αL ≤ 1 := epsq_mul_le_one489 hε0 hε1 hα0.le hα1
  have hαεpos : (0 : ℝ) < εeq ^ 2 * αL :=
    mul_pos (pow_pos hεpos 2) hα0
  have hpos2 : (0 : ℝ) < epsp ^ 2 := pow_pos hepsp 2
  have hprod : N * epsp ^ 2 ≤ εeq ^ 2 * αL := by
    have h2 := mul_le_mul_of_nonneg_left h hN.le
    rw [mul_div_cancel₀ _ hN.ne'] at h2
    exact h2
  have hNle : N ≤ 1 / epsp ^ 2 := by
    have h3 : N * epsp ^ 2 ≤ 1 := le_trans hprod hαεle
    have h4 : N ≤ 1 / epsp ^ 2 := (le_div_iff₀ hpos2).mpr h3
    exact h4
  have hCf : (1 : ℝ) ≤ C0268 * 2 * Real.log (2 * K) :=
    one_le_C0268_factor489 hK
  have hCfdiv : 1 / epsp ^ 2 ≤
      C0268 * 2 * Real.log (2 * K) / epsp ^ 2 :=
    (div_le_div_iff_of_pos_right hpos2).mpr hCf
  have hlogN : Real.log N ≤ N - 1 := Real.log_le_sub_one_of_pos hN
  unfold DexpMin489
  linarith [hNle, hCfdiv, hlogN]

/-- **Vacuity corollary:** if `DexpMin489 K epsp > log N` then the
sampler guarantee `exp(-Dexp)·|Bohr(Γ₀,ρ)| ≤ |T|` has left side `< 1`
(for any Bohr card `≤ N`): it does not certify even one shift beyond
what integrality gives, let alone a positive-density shift set. -/
theorem sampler_density_lt_one489 {K N Bcard epsp : ℝ} (hN : 0 < N)
    (hD : Real.log N < DexpMin489 K epsp) (hBcard : Bcard ≤ N) :
    Real.exp (-(DexpMin489 K epsp)) * Bcard < 1 := by
  have hexp : Real.exp (-(DexpMin489 K epsp)) < N⁻¹ := by
    have h1 : -(DexpMin489 K epsp) < -Real.log N := by linarith
    have h2 : Real.exp (-(DexpMin489 K epsp)) < Real.exp (-Real.log N) :=
      Real.exp_strictMono h1
    have heq : Real.exp (-Real.log N) = N⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hN]
    rwa [heq] at h2
  calc Real.exp (-(DexpMin489 K epsp)) * Bcard
      ≤ Real.exp (-(DexpMin489 K epsp)) * N :=
        mul_le_mul_of_nonneg_left hBcard (Real.exp_pos _).le
    _ < N⁻¹ * N := mul_lt_mul_of_pos_right hexp hN
    _ = 1 := inv_mul_cancel₀ hN.ne'

/-- **Spectral price is already vacuous at the required accuracy:**
`16/(α·epsp²) ≥ N` whenever `epsp² ≤ εeq²α_L/N` with all densities
`≤ 1` — so Sub511's dimension bound `|Γ''| ≤ |Γ₀| + 16/(α·epsp²)` does
not even improve on the trivial `|Γ''| ≤ N`-scale. -/
theorem spectral_price_ge489 {N α αL εeq epsp : ℝ} (hN : 0 < N)
    (hα : 0 < α) (hα1 : α ≤ 1) (hepsp : 0 < epsp)
    (hα0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (h : epsp ^ 2 ≤ εeq ^ 2 * αL / N) :
    N ≤ 16 / (α * epsp ^ 2) := by
  have hαε : εeq ^ 2 * αL ≤ 1 := epsq_mul_le_one489 hε0 hε1 hα0 hαL1
  have hle1 : epsp ^ 2 ≤ 1 / N := by
    refine le_trans h ?_
    exact (div_le_div_iff_of_pos_right hN).mpr hαε
  have hαepsp : α * epsp ^ 2 ≤ 16 / N := by
    calc α * epsp ^ 2 ≤ 1 * epsp ^ 2 :=
          mul_le_mul_of_nonneg_right hα1 (sq_nonneg epsp)
      _ = epsp ^ 2 := one_mul _
      _ ≤ 1 / N := hle1
      _ ≤ 16 / N := (div_le_div_iff_of_pos_right hN).mpr (by norm_num)
  have hpos : (0 : ℝ) < α * epsp ^ 2 := mul_pos hα (pow_pos hepsp 2)
  rw [le_div_iff₀ hpos]
  calc N * (α * epsp ^ 2) ≤ N * (16 / N) :=
        mul_le_mul_of_nonneg_left hαepsp hN.le
    _ = 16 := by field_simp

/-! ## §5. Dens489 in its exact relative form -/

section Dens489

variable {N : ℕ} [NeZero N]

/-- **Dens489, relative form on a good shift set (`Dens489Good489`).**
For every sub-radius `0 < ρ' ≤ ρ` and every good shift `x ∈ 𝒢`:
`dens_S(x+Bohr(Γ,ρ')) ∈ [(1-εeq)·dens_S(x₀+B), (1+εeq)·dens_S(x₀+B)]`,
`B = Bohr(Γ,ρ)`.  Taking `𝒢 = x₀+Bohr(Γ,ρ/2)` wholesale is *not*
asserted (boundary shifts violate it in general; cf. `.md`); `𝒢` is
the good subset the same-centre argument must produce.  The absolute
form with `α` in place of `dens_S(x₀+B)` is false by §2. -/
def Dens489Good489 (S : Finset (ZMod N)) (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρ : ℝ) (𝒢 : Finset (ZMod N)) (x₀ : ZMod N) (εeq : ℝ) : Prop :=
  ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρ → ∀ x ∈ 𝒢,
    (1 - εeq) * dens488 S (bohrSet Γ ρ) x₀ ≤ dens488 S (bohrSet Γ ρ') x ∧
      dens488 S (bohrSet Γ ρ') x ≤ (1 + εeq) * dens488 S (bohrSet Γ ρ) x₀

/-- **Unconditional first moment at every sub-scale** (Sub515 alias):
at each `ρ' ≥ 0` at least `|S|/2` shifts have
`dens_S(x+Bohr(Γ,ρ')) ≥ α/2`.  This is *not* Dens489: it gives no
upper bound, no relative comparison to the base piece, and the good
sets at two scales need not positively intersect (§7, md). -/
theorem good_at_subscale489 {S : Finset (ZMod N)} (hSne : S.Nonempty)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ' : ℝ} (hρ' : 0 ≤ ρ') :
    ((S.card : ℝ)) / 2 ≤
      ((good488 S (bohrSet Γ ρ')).card : ℝ) :=
  good488_card_ge hSne ⟨0, zero_mem_bohrSet hρ'⟩

/-- `γ_j = dens_S(x_j+B)` for odd `N` (doubling injective), Sub515 form. -/
theorem gamma488_eq_dens488489 {k : ℕ} (hNodd : Odd N) (S B : Finset (ZMod N))
    (x : Fin k → ZMod N) (j : Fin k) :
    gamma488 S B x j = dens488 S B (x j) := by
  have hWcard : (W488 S B x j).card = (piece488 S B (x j)).card := by
    unfold W488 X488
    exact Finset.card_image_of_injective _ (injective_add_self_of_odd hNodd)
  unfold gamma488 dens488
  rw [hWcard]

/-- Dens489 + base density `dens_S(x₀+B) ∈ [α/2, 2α]` gives the explicit
range `[(1-εeq)α/2, (1+εeq)·2α]` on every good sub-piece.  The upper
base bound `dens_S(x₀+B) ≤ 2α` is genuine equidistribution content at
scale `B` (Sub515 gives only `≤ 1` unconditionally). -/
theorem dens489_range489 {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ ρ' : ℝ}
    {S : Finset (ZMod N)} {𝒢 : Finset (ZMod N)} {x₀ x : ZMod N}
    {εeq α : ℝ} (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hDens : Dens489Good489 S Γ ρ 𝒢 x₀ εeq)
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ) (hx : x ∈ 𝒢)
    (hbase : α / 2 ≤ dens488 S (bohrSet Γ ρ) x₀ ∧
      dens488 S (bohrSet Γ ρ) x₀ ≤ 2 * α) :
    (1 - εeq) * (α / 2) ≤ dens488 S (bohrSet Γ ρ') x ∧
      dens488 S (bohrSet Γ ρ') x ≤ (1 + εeq) * (2 * α) := by
  obtain ⟨hlo, hhi⟩ := hDens ρ' hρ'pos hρ'le x hx
  have h1ε : (0 : ℝ) ≤ 1 - εeq := by linarith
  have h1ε' : (0 : ℝ) ≤ 1 + εeq := by linarith
  constructor
  · refine le_trans ?_ hlo
    exact mul_le_mul_of_nonneg_left hbase.1 h1ε
  · refine le_trans hhi ?_
    exact mul_le_mul_of_nonneg_left hbase.2 h1ε'

end Dens489

/-! ## §6. Row489 / Moment489 and the conditional same-centre Dom438 -/

section SameCentreDom

variable {k N : ℕ} [NeZero N]

/-- **Row489** (precise hypothesis): the Row test of Sub441
`two_sided438` for `kernel455`, threshold `1 - 1/(9216k²)`, for every
pair `i < j` and every row `x ∈ X'_i`.  This is the correlation
content Dens489 marginals alone do not supply (§7). -/
def Row489 (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) : Prop :=
  ∀ i j, i < j → ∀ x : ↥(X' i),
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
      weightedExpect uniformWeight (kernel455 X' W γ i j x)

/-- **Moment489** (precise hypothesis): the C2 and G2k moment tests of
Sub441 `two_sided438` for `kernel455`, at some even `p ≥ 2` with
`((4·(2/α))^k)^3 ≤ 2^p` — verbatim the second component of Sub515
`EquipDom488`, isolated as this task requires. -/
def Moment489 (α : ℝ) (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ ((4 * (2 / α)) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
    (∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (p + 1)) ∧
    (∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (k * p))

/-- Base densities at scale `B`: `dens_S(x_j+B) ∈ [α/2, 2α]` for all `j`.
The lower bound is Sub515's unconditional good-shift conclusion; the
upper bound is the remaining base-scale equidistribution input. -/
def BaseDens489 (S B : Finset (ZMod N)) (α : ℝ) (x : Fin k → ZMod N) : Prop :=
  ∀ j, α / 2 ≤ dens488 S B (x j) ∧ dens488 S B (x j) ≤ 2 * α

/-- `BaseDens489 + Row489 + Moment489 ⇒ EquipDom488` (Sub515
hypothesis package), by rearrangement. -/
theorem equipDom488_of_489 {S : Finset (ZMod N)} {Γ : Finset (AddChar (ZMod N) ℂ)}
    {ρ α : ℝ} {x : Fin k → ZMod N}
    (hBase : BaseDens489 S (bohrSet Γ ρ) α x)
    (hRow : Row489 (X488 S (bohrSet Γ ρ) x) (W488 S (bohrSet Γ ρ) x)
      (gamma488 S (bohrSet Γ ρ) x))
    (hMom : Moment489 α (X488 S (bohrSet Γ ρ) x) (W488 S (bohrSet Γ ρ) x)
      (gamma488 S (bohrSet Γ ρ) x)) :
    EquipDom488 (bohrSet Γ ρ) α (X488 S (bohrSet Γ ρ) x)
      (W488 S (bohrSet Γ ρ) x) (gamma488 S (bohrSet Γ ρ) x) := by
  obtain ⟨p, hp2, hpeven, hpL, hC2, hG2k⟩ := hMom
  exact ⟨fun j => hBase j, p, hp2, hpeven, hpL, hRow, hC2, hG2k⟩

/-- **Conditional same-centre Dom438 modulo Dens489/Row489/Moment489.**
Same hypotheses as Sub515 `paired_scales488`, with `EquipDom488`
factored as `BaseDens489 + Row489 + Moment489`, plus Dens489Good489
on good sets `𝒢 j` around each centre `x j`.  Conclusion: the full
`paired_scales488` bundle (in particular `Dom438 X' γ m` and
`Vol438`), Dens489 retained, and the sub-piece lower bound in
`γ_j` form: `dens_S(x+B') ≥ (1-εeq)·γ_j` for `x ∈ 𝒢 j`, `0 < ρ' ≤ ρ`
(using `γ_j = dens_S(x_j+B)`, `gamma488_eq_dens488489`). -/
theorem same_centre_dom438_of_489 (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ εeq : ℝ}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    (hρeq : ρ = rho488 k)
    {x : Fin k → ZMod N} {𝒢 : Fin k → Finset (ZMod N)}
    (hDens : ∀ j, Dens489Good489 S Γ ρ (𝒢 j) (x j) εeq)
    (hBase : BaseDens489 S (bohrSet Γ ρ) (alpha488 S) x)
    (hRow : Row489 (X488 S (bohrSet Γ ρ) x) (W488 S (bohrSet Γ ρ) x)
      (gamma488 S (bohrSet Γ ρ) x))
    (hMom : Moment489 (alpha488 S) (X488 S (bohrSet Γ ρ) x)
      (W488 S (bohrSet Γ ρ) x) (gamma488 S (bohrSet Γ ρ) x)) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧ (∀ j, γ j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧ Dom438 X' γ m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γ j) ∧
      (N : ℝ) * alpha488 S * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤ (m : ℝ) ∧
      (∀ j, Dens489Good489 S Γ ρ (𝒢 j) (x j) εeq) ∧
      (∀ j, ∀ ρ', 0 < ρ' → ρ' ≤ ρ → ∀ xx ∈ 𝒢 j,
        (1 - εeq) * gamma488 S (bohrSet Γ ρ) x j ≤
          dens488 S (bohrSet Γ ρ') xx) := by
  subst hρeq
  have hEquip : EquipDom488 (bohrSet Γ (rho488 k)) (alpha488 S)
      (X488 S (bohrSet Γ (rho488 k)) x) (W488 S (bohrSet Γ (rho488 k)) x)
      (gamma488 S (bohrSet Γ (rho488 k)) x) :=
    equipDom488_of_489 hBase hRow hMom
  obtain ⟨X', W, γ, m, hmpos, hmle, hγpos, hγle1, hγexp, hγsq, hXS, hWS,
    hZ, hDom, hVol, hγα, hmge⟩ :=
    paired_scales488 hk2 hNodd hSne hαlow hthr hΓcard hEquip
  refine ⟨X', W, γ, m, hmpos, hmle, hγpos, hγle1, hγexp, hγsq, hXS, hWS,
    hZ, hDom, hVol, hγα, hmge, hDens, ?_⟩
  intro j ρ' hρ'pos hρ'le xx hxx
  have h1 := (hDens j ρ' hρ'pos hρ'le xx hxx).1
  rw [gamma488_eq_dens488489 hNodd]
  exact h1

end SameCentreDom

/-! ## §7. Row via averaging: Markov kept-mass, and why marginals do not suffice -/

/-- **Markov deficit bound (kept mass from `L¹` row deficit).**  If
`r : Y → ℝ` has `Σ_y |r y - 1| ≤ δ·|Y|`, then at least
`(1 - δ/ε)·|Y|` points satisfy `r y ≥ 1 - ε`.  Proof: on the bad set
`|r-1| > ε` termwise, so `ε·|bad| ≤ Σ|r-1| ≤ δ|Y|`.  No upper bound
`r ≤ 1` is needed (the positive part is what is summed). -/
theorem kept_card_ge_of_l1_489 {Y : Type*} [Fintype Y] {r : Y → ℝ}
    {ε δ : ℝ} (hε : 0 < ε)
    (hL1 : (∑ y : Y, |r y - 1|) ≤ δ * (Fintype.card Y : ℝ)) :
    (1 - δ / ε) * (Fintype.card Y : ℝ) ≤
      ((Finset.univ.filter (fun y => 1 - ε ≤ r y)).card : ℝ) := by
  classical
  set Bad : Finset Y := Finset.univ.filter (fun y => r y < 1 - ε) with hBaddef
  set Good : Finset Y := Finset.univ.filter (fun y => 1 - ε ≤ r y) with hGooddef
  have hpart : Good.card + Bad.card = Fintype.card Y := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun y => 1 - ε ≤ r y)
    rw [Finset.card_univ] at h
    have hBad_eq : Finset.univ.filter (fun y => ¬1 - ε ≤ r y) = Bad := by
      ext y
      rw [hBaddef]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hy <;> linarith
    rw [hBad_eq] at h
    exact h
  have hBadsum : ε * (Bad.card : ℝ) ≤ ∑ y ∈ Bad, |r y - 1| := by
    calc ε * (Bad.card : ℝ) = ∑ _y ∈ Bad, ε := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Bad, |r y - 1| := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy' : r y < 1 - ε := (Finset.mem_filter.mp hy).2
          have h1 : ε < 1 - r y := by linarith
          have h2 : |r y - 1| = 1 - r y := by
            rw [abs_of_neg (by linarith : r y - 1 < 0)]
            ring
          rw [h2]
          exact h1.le
  have hsub : (∑ y ∈ Bad, |r y - 1|) ≤ ∑ y : Y, |r y - 1| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
      (fun y _ _ => abs_nonneg _)
  have hBadle : ε * (Bad.card : ℝ) ≤ δ * (Fintype.card Y : ℝ) :=
    le_trans hBadsum (le_trans hsub hL1)
  have hBadcard : (Bad.card : ℝ) ≤ (δ / ε) * (Fintype.card Y : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have e1 : (Bad.card : ℝ) * ε = ε * (Bad.card : ℝ) := by ring
    have e2 : δ * (Fintype.card Y : ℝ) = δ * (Fintype.card Y : ℝ) := rfl
    rw [e1]
    exact hBadle
  have hpartR : ((Good.card : ℝ)) + ((Bad.card : ℝ)) =
      (Fintype.card Y : ℝ) := by exact_mod_cast hpart
  have hgood : ((Good.card : ℝ)) ≥
      (Fintype.card Y : ℝ) - (δ / ε) * (Fintype.card Y : ℝ) := by linarith
  have e3 : (1 - δ / ε) * (Fintype.card Y : ℝ) =
      (Fintype.card Y : ℝ) - (δ / ε) * (Fintype.card Y : ℝ) := by ring
  rw [e3]
  exact hgood

/-- **Marginals do not imply intersection (Fin 4 datum).**  Two subsets
of `Fin 4` can each have density `1/2` — the marginal lower bound
`dens ≥ γ(1-ε)` with `γ = 1/2`, `ε = 0` — yet be disjoint.  Hence the
row count `#{m ∈ Q : m ∈ X₀, 2m-x ∈ X₀}`, an intersection of two
marginally-dense sets, cannot be lower-bounded from Dens489 marginals
alone (the subtractive bound `(2γ(1-ε)-1)|Q|` is negative for
`γ < 1/2`); Row489 needs joint/correlation equidistribution
(`discNorm442`-type), isolated in `Row489`/`RowL1` form in §6–§7. -/
theorem marginals_not_intersection489 :
    ∃ A B : Finset (Fin 4), (A.card : ℝ) = 2 ∧ (B.card : ℝ) = 2 ∧
      (A ∩ B).card = 0 := by
  have hcard1 : (({0, 1} : Finset (Fin 4)).card : ℝ) = 2 := by
    have h : ({0, 1} : Finset (Fin 4)).card = 2 :=
      Finset.card_pair (by decide)
    exact_mod_cast h
  have hcard2 : (({2, 3} : Finset (Fin 4)).card : ℝ) = 2 := by
    have h : ({2, 3} : Finset (Fin 4)).card = 2 :=
      Finset.card_pair (by decide)
    exact_mod_cast h
  have hinter : (({0, 1} : Finset (Fin 4)) ∩ {2, 3}) = ∅ := by
    ext x
    fin_cases x <;> simp
  refine ⟨{0, 1}, {2, 3}, hcard1, hcard2, ?_⟩
  rw [hinter]
  simp

/-- Inclusion–exclusion floor for two good-shift sets: at density
`α/2` each (Sub515 first moment at two scales), the intersection
guarantee `(α-1)·N` is negative — the two good sets may a priori be
disjoint.  Dens489 on a *common* good set `𝒢` is exactly the missing
simultaneity. -/
theorem card_inter_floor489 {Y : Type*} [Fintype Y] [DecidableEq Y] {A B : Finset Y} :
    (A.card : ℝ) + (B.card : ℝ) - (Fintype.card Y : ℝ) ≤
      ((A ∩ B).card : ℝ) := by
  have h1 : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ Fintype.card Y := Finset.card_le_univ _
  have h1R : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) =
      (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast h1
  have h2R : ((A ∪ B).card : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast h2
  linarith

/-- `weightedExpect` of `kernel455` against uniform weight is the
`rowMean438` against the full frozen target (unfolding check). -/
theorem weightedExpect_kernel455_eq_rowMean489 {k N : ℕ} [NeZero N]
    (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (i j : Fin k)
    (x : ↥(X' i)) :
    weightedExpect uniformWeight (kernel455 X' W γ i j x) =
      rowMean438 (kernel455 X' W γ) (fun _ => Finset.univ) i j x := by
  unfold weightedExpect uniformWeight rowMean438
  simp only [Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [one_div, div_eq_mul_inv, mul_comm]

/-- Under pointwise `Row489`, every row passes the trim test
`rowMean438 ≥ 1 - 1/(9216k²)` against the full frozen target: the
kept set is everything (kept mass `|X'_i| ≥ (1-η)|X'_i|` for the
trim budget `η = 1/(10000·9216k²)`), no carrier branch.  Stated at
the `rowMean438` level (`kept438` would need a `Nonempty ↥(X' i)`
instance). -/
theorem rowMean_of_row489 {k N : ℕ} [NeZero N]
    {X' W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ}
    (hRow : Row489 X' W γ) (i j : Fin k) (hij : i < j) (x : ↥(X' i)) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
      rowMean438 (kernel455 X' W γ) (fun _ => Finset.univ) i j x := by
  have h := hRow i j hij x
  rwa [weightedExpect_kernel455_eq_rowMean489] at h

#print axioms densAt489_eq_of_add_coordKer489
#print axioms abs_dens489_false489
#print axioms norm_sq_le_card_mul_l2sq489
#print axioms defect_pointwise_sq_le489
#print axioms epsp_sq_le489
#print axioms log_inv_epsp_ge489
#print axioms DexpMin_gt_log489
#print axioms sampler_density_lt_one489
#print axioms spectral_price_ge489
#print axioms good_at_subscale489
#print axioms dens489_range489
#print axioms same_centre_dom438_of_489
#print axioms kept_card_ge_of_l1_489
#print axioms marginals_not_intersection489
#print axioms card_inter_floor489
#print axioms weightedExpect_kernel455_eq_rowMean489
#print axioms rowMean_of_row489

end

end Erdos787Analytic.Sub520Equi2
