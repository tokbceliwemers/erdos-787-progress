import Erdos787Analytic.Sub312Bridges
import Erdos787Analytic.Sub302KmAssembly

/-!
# Sub268: B3 mismatches M1--M6 of `Sub302KmAssembly.KmInputs265.hB3stage3`

Scratch only: `C:\Temp\opencode\sub268_b3.lean`
(+ report `C:\Temp\opencode\sub268_b3.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub268_b3.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).
Namespace `Erdos787Analytic.Sub316B3`. Consumes Sub312Bridges
(`stage3_prog267` core components: `exists_properProg_product267`,
`rankBudget267`, `record_sbound_le267`, `doubling_of_ratio267`) and
Sub302KmAssembly's `KmInputs265` / `Stage3Input810` (Sub294).

Contents, by Sub267 report §3.2 item:
* **M1b (proved)**: translate averaging. From
  `innerExp (conv (conv densP densX) densY) f ≤ δ` produce a translate
  `P.image (·+t)` with `innerExp (dens P') f ≤ δ`
  (`exists_translate_inner_le268`, and the Sub294 `Stage3AssemblyGap810`
  third-conjunct form `stage3_translate268`). Proof: convolution
  associativity (`convR260_assoc268`, via `castFun260_convR260` +
  in-tree `convExp_assoc`), the adjoint identity
  `innerExp (conv densP H) f = avgOn_P (innerExp H (f(p+·)))`
  (`innerExp_conv_dens_eq_avgOn268`, counting form of Sub291's
  `innerExp_translate_star263`/`convAvg` identities), avgOn swap, and
  min-≤-average pigeonhole over `x∈X`, `y∈Y`.
* **M1a (proved modulo the exact pairing-invariance hypothesis)**:
  pointwise invariance of `f` under shifts by `B'` paired against the
  density `densX*densY` implies the triple bound
  (`triple_le_of_pointwise_invariance268`, via the generic
  pointwise→pairing lemma `innerExp_shift_le_of_pointwise268`).
  Package: `stage3_translate_package268`. Remaining exact bridge:
  h85's invariance is for the complex indicator triple
  `convExp (convExp (indFun263 A) (indFun263 X)) (indFun263 Y)`, not
  for `f = subInd262 A2 (1/16)`; no in-tree lemma converts it
  (see report).
* **M2 (proved)**: scratch-local record clone `KmInputs268` = old
  record `base265` plus `1 ≤ C10`, `1 ≤ Cd2`, `1 ≤ Cr` fields;
  projection `KmInputs268.toKmInputs265`; WLOG construction
  `kmInputs268_of_kmInputs265` (constants `max C 1`) and
  `kmInputs268_atLeast_of_kmInputs265` (constants `≥` any prescribed
  `L`), via monotonicity of the B3 field in `C10, Cd2, Cr`
  (`KmInputs265_mono_constants268`, `sbound_mono268`: larger constants
  only shrink `|G|·2^{-E}`). With all constants `0`, `sbound` LHS is
  `|G|` (`sbound_eq_card_of_zero268`) — the obstruction of Sub267 §3.2.
  Conditional exponent domination `exponent_domination268`
  (`C10 ≥ K63`, `Cd2 ≥ 1`, `R ≤ (r'+1) + K63(d0+2)^8`,
  `logb₂(2πR/ρ') ≤ (d0+2)^2` ⟹ `R·logb₂(2πR/ρ') ≤ E`) combined with
  Sub312 `record_sbound_le267` (`sbound_le_of_exponent_domination268`);
  plus the ρ′ floor algebra `rho'_ge_of_floor268`. Remaining: deriving
  `logb₂(2πR/ρ') ≤ (d0+2)^2` from the floor needs a lower bound on the
  outer radius `ρ0` that the B3 field does not assume (see report).
* **M3 (proved)**: parameter selection. `exists_params268`: given
  `Dpar` with `(Dpar:ℝ) ≤ d0` (caller) and the fit condition
  `2^{-Dpar} ≤ η` (`η = |Mm|/|Ll|`), choose `ε = 1/2`,
  `ν = min 1 (√η/4)`, `k = Dpar+2` satisfying every parameter
  hypothesis of Sub312 `stage3_prog267` (including the ν lower bound
  `√(2^{-Dpar})/4 ≤ ν` needed for the ρ′ floor), and
  `exists_params_tenth268` (`ε = 1/10` under `8 ≤ Dpar`).
  `exists_Dpar_iff268` characterizes the fit condition by
  `2^{-⌊d0⌋₊} ≤ η` — strictly stronger than `η ≥ 2^{-d0}`; closing
  that from stage-2 data (`2dk'+1 ≤ ⌊d0⌋₊`) is the remaining M3 input.
  Centerpiece `stage3_core268` plugs the selected parameters into the
  B3-field ∀-inputs (M6) and *exports* what `stage3_prog267` discards:
  `Δ, ρ′` with `P ⊆ Bohr(Γ₀∪Δ, ρ′)`, regularity, the ρ′ floor, the
  spectrum-closeness clause, and the h85 invariance clause for
  `F₀ = 1_{A2}*1_{Mm}*1_{Ll}` at `ε`-scale, plus the record rank bound
  via Sub312 `rankBudget267`.
* **M4 (one regular dilate step proved)**: `bohr_sum_subset268`
  (`Y + Bohr(Γ,ρB) ⊆ Bohr(Γ,ρY+ρB)` via `add_mem_bohrSet`),
  `doubling_bohr268` (instantiation of Sub312 `doubling_of_ratio267`
  at `S = Bohr(Γ,ρY+ρB)`), and `doubling_bohr_regular_step268`
  (`Y ⊆ Bohr(Γ,δr)`, `Bη = Bohr(Γ,r)`, `δ ≤ 1/(100·#Γ)` regular step:
  `|Y+Bη| ≤ 2^{D+1}|Y|`). Remaining: iterating the regular step to a
  factor-2 dilate / the paper's `η ∈ [δ²/2, δ²]` choice, and the second
  doubling `|X+Y+Bη| ≤ 2^{O(dk)}|X|`.
* **M5 (reduction proved; uniformity itself flagged)**: for nonempty
  `X, Y` only `1/|G| ≤ |X|/|Y|` is available
  (`eta_ge_card_inv268`), which does not give the `Dpar ≤ d0` fit for
  arbitrary trigger pairs; `Stage3Input810` is definitionally the
  ∀-pair statement with `rbound, sbound` fixed beforehand
  (`stage3Input810_iff268`, `stage3Input810_of_uniform268`).
  `stage3_core268` is per-pair (stage-2 `Mm, Ll`); the rank bound it
  exports is uniform, but the Prop. 7.7 size (hence any `sbound`
  derived from `ρ′`) is pair-dependent through `ν, η`. No monotonicity
  of the trigger condition in `X, Y` is available (normalized
  densities `densR259` — see report for a `ZMod 2` counterexample to
  superset-monotonicity). Exact ∀-gap stated in report.
* **M6 (interface)**: `stage3_core268` consumes `h85`, `hSS51`, `h77`
  in exactly the B3-field ∀-forms. Upstream: `h85` from Sub298
  `exists_km85_of_ss51_output264` given `Ss51Output264`; `hSS51` is
  field `hB1ss51` (B1/N2, undischarged); `h77` from Sub297
  `prop77_of_succMin264` given `SuccMinData264` (field `hSuccMin`/N1,
  undischarged; CRT primitivity discharged in Sub312); `hRelG` is not
  consumed by the core (it is consumed upstream by `hB1ss51`).
  `#check` evidence at the end of file.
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
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub312Bridges
open scoped Function

namespace Erdos787Analytic.Sub316B3

/-! ## §0. Generic average / pigeonhole lemmas (real finsets) -/

/-- Min ≤ average: if the sum-average of `g` on a nonempty finset is
`≤ δ`, some term is `≤ δ`. -/
theorem exists_le_of_sum_div_le268 {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ} {δ : ℝ} (h : (∑ i ∈ s, g i) / (s.card : ℝ) ≤ δ) :
    ∃ i ∈ s, g i ≤ δ := by
  by_contra hcon
  push_neg at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty hs hcon
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hcpos : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hle := (div_le_iff₀ hcpos).mp h
  linarith [hlt, hle]

/-- Average ≤ bound if every term is: the `avgOn262` form. -/
theorem avgOn_le_of_forall268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {s : Finset G} (hs : s.Nonempty) {g : G → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, g i ≤ c) : avgOn262 s g ≤ c := by
  have hcpos : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  unfold avgOn262
  rw [div_le_iff₀ hcpos]
  calc (∑ i ∈ s, g i) ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = c * (s.card : ℝ) := by ring

/-- Min ≤ average, `avgOn262` form. -/
theorem exists_le_of_avgOn_le268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {s : Finset G} (hs : s.Nonempty) {g : G → ℝ} {δ : ℝ}
    (h : avgOn262 s g ≤ δ) : ∃ i ∈ s, g i ≤ δ := by
  unfold avgOn262 at h
  exact exists_le_of_sum_div_le268 hs h

/-- AvgOn swap (Fubini for the counting average). -/
theorem avgOn_swap268 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s t : Finset G} (g : G → G → ℝ) :
    avgOn262 s (fun i => avgOn262 t (fun j => g i j))
      = avgOn262 t (fun j => avgOn262 s (fun i => g i j)) := by
  unfold avgOn262
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div,
    mul_comm (t.card : ℝ) (s.card : ℝ)]

/-! ## §1. M1b: translate averaging (adjoint identity + pigeonhole) -/

/-- Real convolution associativity, from `castFun260_convR260`
(Sub276) and in-tree `convExp_assoc` (SamplerAssembly). -/
theorem convR260_assoc268 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g h : G → ℝ) : convR260 (convR260 f g) h = convR260 f (convR260 g h) := by
  funext x
  have hcast : ((convR260 (convR260 f g) h x : ℝ) : ℂ)
      = ((convR260 f (convR260 g h) x : ℝ) : ℂ) := by
    calc ((convR260 (convR260 f g) h x : ℝ) : ℂ)
        = convExp (convExp (castFun260 f) (castFun260 g)) (castFun260 h) x := by
          have h1 := congrFun (castFun260_convR260 (convR260 f g) h) x
          rw [castFun260_convR260 f g] at h1
          exact h1
      _ = convExp (castFun260 f) (convExp (castFun260 g) (castFun260 h)) x :=
          convExp_assoc _ _ _ x
      _ = ((convR260 f (convR260 g h) x : ℝ) : ℂ) := by
          have h2 := congrFun (castFun260_convR260 f (convR260 g h)) x
          rw [castFun260_convR260 g h] at h2
          exact h2.symm
  exact Complex.ofReal_inj.mp hcast

/-- **Adjoint identity** (counting form of Sub291's
`innerExp_translate_star263` + `innerExp_conv_eq_convAvg263`):
`⟨densP * H, f⟩ = avg_{p∈P} ⟨H, f(p+·)⟩`. -/
theorem innerExp_conv_dens_eq_avgOn268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {P : Finset G} (hP : P.Nonempty) (H f : G → ℝ) :
    innerExp259 (convR260 (densR259 P) H) f
      = avgOn262 P (fun p => innerExp259 H (fun z => f (p + z))) := by
  classical
  have hshift : ∀ p : G, innerExp259 H (fun z => f (p + z))
      = expectReal259 (fun a => H (a - p) * f a) := by
    intro p
    unfold innerExp259 expectReal259
    congr 1
    calc (∑ z : G, H z * f (p + z))
        = ∑ z : G, (fun a => H (a - p) * f a) (z + p) := by
          apply Finset.sum_congr rfl
          intro z _
          show H z * f (p + z) = H (z + p - p) * f (z + p)
          have e1 : z + p - p = z := by abel
          rw [e1, add_comm z p]
      _ = ∑ a : G, H (a - p) * f a :=
          Equiv.sum_comp (Equiv.addRight p) (fun a => H (a - p) * f a)
  calc innerExp259 (convR260 (densR259 P) H) f
      = expectReal259 (fun a => (∑ p ∈ P, H (a - p)) / (P.card : ℝ) * f a) := by
        unfold innerExp259
        congr 1
        funext a
        rw [convR_dens_eq263 hP H a]
    _ = (∑ p ∈ P, expectReal259 (fun a => H (a - p) * f a)) / (P.card : ℝ) := by
        have hterm : ∀ a : G,
            (∑ p ∈ P, H (a - p)) / (P.card : ℝ) * f a
              = (∑ p ∈ P, H (a - p) * f a) / (P.card : ℝ) := by
          intro a
          rw [div_mul_eq_mul_div, Finset.sum_mul]
        have hsum : (∑ a : G, (∑ p ∈ P, H (a - p)) / (P.card : ℝ) * f a)
            = (∑ p ∈ P, ∑ a : G, H (a - p) * f a) / (P.card : ℝ) := by
          rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_div,
            Finset.sum_comm]
        unfold expectReal259
        rw [hsum, ← mul_div_assoc, Finset.mul_sum]
    _ = avgOn262 P (fun p => innerExp259 H (fun z => f (p + z))) := by
        unfold avgOn262
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        show expectReal259 (fun a => H (a - p) * f a)
          = innerExp259 H (fun z => f (p + z))
        exact (hshift p).symm

/-- Inner product with a translated subset density is the average of
`f` over the untranslated set: `⟨dens(P+t), f⟩ = avg_{p∈P} f(p+t)`. -/
theorem innerExp_dens_image_add_eq_avgOn268 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {P : Finset G} (hP : P.Nonempty) (t : G)
    (f : G → ℝ) :
    innerExp259 (densR259 (P.image (fun p => p + t))) f
      = avgOn262 P (fun p => f (p + t)) := by
  have hne : (P.image (fun p => p + t)).Nonempty := hP.image _
  calc innerExp259 (densR259 (P.image (fun p => p + t))) f
      = avgOn262 (P.image (fun p => p + t)) f := (avgOn_eq_innerExp263 hne f).symm
    _ = avgOn262 P (fun p => f (p + t)) := by
        unfold avgOn262
        rw [card_image_add262, Finset.sum_image]
        intro x _ y _ hxy
        exact add_right_cancel hxy

/-- **M1b translate averaging**: if the triple convolution pairing
`⟨densP * densX * densY, f⟩ ≤ δ`, some translate of `P` (by `x+y`,
`x∈X`, `y∈Y`) has pairing `≤ δ` against `f`. This is exactly the
third conjunct of Sub294 `Stage3AssemblyGap810` (for general `f, δ`). -/
theorem exists_translate_inner_le268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {P X Y : Finset G} (hP : P.Nonempty) (hX : X.Nonempty)
    (hY : Y.Nonempty) {f : G → ℝ} {δ : ℝ}
    (h : innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y)) f
      ≤ δ) :
    ∃ t : G, innerExp259 (densR259 (P.image (fun p => p + t))) f ≤ δ := by
  classical
  have hstep2 : ∀ p : G, innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun z => f (p + z))
      = avgOn262 X (fun x => avgOn262 Y (fun y => f (p + (x + y)))) := by
    intro p
    calc innerExp259 (convR260 (densR259 X) (densR259 Y)) (fun z => f (p + z))
        = avgOn262 X (fun x => innerExp259 (densR259 Y) (fun z => f (p + (x + z)))) :=
          innerExp_conv_dens_eq_avgOn268 hX (densR259 Y) (fun z => f (p + z))
      _ = avgOn262 X (fun x => avgOn262 Y (fun y => f (p + (x + y)))) := by
          congr 1
          funext x
          rw [← avgOn_eq_innerExp263 hY]
  have hstep1 : innerExp259 (convR260 (convR260 (densR259 P) (densR259 X))
        (densR259 Y)) f
      = avgOn262 X (fun x => avgOn262 Y
          (fun y => avgOn262 P (fun p => f (p + (x + y))))) := by
    calc innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y)) f
        = innerExp259 (convR260 (densR259 P) (convR260 (densR259 X) (densR259 Y))) f := by
          rw [convR260_assoc268]
      _ = avgOn262 P (fun p => innerExp259 (convR260 (densR259 X) (densR259 Y))
            (fun z => f (p + z))) :=
          innerExp_conv_dens_eq_avgOn268 hP _ f
      _ = avgOn262 P (fun p => avgOn262 X
            (fun x => avgOn262 Y (fun y => f (p + (x + y))))) := by
          congr 1
          funext p
          exact hstep2 p
      _ = avgOn262 X (fun x => avgOn262 P
            (fun p => avgOn262 Y (fun y => f (p + (x + y))))) :=
          avgOn_swap268 (fun p x => avgOn262 Y (fun y => f (p + (x + y))))
      _ = avgOn262 X (fun x => avgOn262 Y
            (fun y => avgOn262 P (fun p => f (p + (x + y))))) := by
          congr 1
          funext x
          exact avgOn_swap268 (fun p y => f (p + (x + y)))
  rw [hstep1] at h
  obtain ⟨x, hx, hxle⟩ := exists_le_of_avgOn_le268 hX h
  obtain ⟨y, hy, hyle⟩ := exists_le_of_avgOn_le268 hY hxle
  refine ⟨x + y, ?_⟩
  rw [innerExp_dens_image_add_eq_avgOn268 hP (x + y) f]
  exact hyle

/-- M1b in the exact `Stage3AssemblyGap810` third-conjunct shape
(Sub294 §6): from `⟨P*X*Y, subInd262 A (ε0/4)⟩ ≤ (ε0/4)/4`, a
translate `P'` of `P` with the same bound. -/
theorem stage3_translate268 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {ε0 : ℝ} {P X Y : Finset G} (hP : P.Nonempty) (hX : X.Nonempty)
    (hY : Y.Nonempty)
    (h : innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y))
        (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 4) :
    ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 4 := by
  obtain ⟨t, ht⟩ := exists_translate_inner_le268 hP hX hY h
  exact ⟨P.image (fun p => p + t), t, rfl, hP.image _, ht⟩

/-! ## §2. M1a: pointwise invariance → pairing bound → triple bound -/

/-- Pointwise invariance of `Φ` under `t`-shifts, paired against any
nonnegative density `W` (`𝔼 W = 1`), moves the pairing by `≤ e`. -/
theorem innerExp_shift_le_of_pointwise268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {W Φ : G → ℝ} (hW : ∀ x, 0 ≤ W x) (hE : expectReal259 W = 1)
    {t : G} {e : ℝ} (hΦ : ∀ x, |Φ (x + t) - Φ x| ≤ e) :
    innerExp259 W (fun x => Φ (x + t)) ≤ innerExp259 W Φ + e := by
  classical
  have hdiff : innerExp259 W (fun x => Φ (x + t)) - innerExp259 W Φ
      = ((Fintype.card G : ℝ))⁻¹ * ∑ x, W x * (Φ (x + t) - Φ x) := by
    unfold innerExp259 expectReal259
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  have habs : |innerExp259 W (fun x => Φ (x + t)) - innerExp259 W Φ| ≤ e := by
    rw [hdiff]
    have hGnn : (0 : ℝ) ≤ ((Fintype.card G : ℝ))⁻¹ := by positivity
    calc |((Fintype.card G : ℝ))⁻¹ * ∑ x, W x * (Φ (x + t) - Φ x)|
        = ((Fintype.card G : ℝ))⁻¹ * |∑ x, W x * (Φ (x + t) - Φ x)| := by
          rw [abs_mul, abs_of_nonneg hGnn]
      _ ≤ ((Fintype.card G : ℝ))⁻¹ * ∑ x, |W x * (Φ (x + t) - Φ x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hGnn
      _ ≤ ((Fintype.card G : ℝ))⁻¹ * ∑ x, (W x * e) := by
          apply mul_le_mul_of_nonneg_left _ hGnn
          apply Finset.sum_le_sum
          intro x _
          rw [abs_mul, abs_of_nonneg (hW x)]
          exact mul_le_mul_of_nonneg_left (hΦ x) (hW x)
      _ = e := by
          rw [← Finset.sum_mul]
          have hE' : ((Fintype.card G : ℝ))⁻¹ * (∑ x, W x) = 1 := hE
          calc ((Fintype.card G : ℝ))⁻¹ * ((∑ x, W x) * e)
              = (((Fintype.card G : ℝ))⁻¹ * (∑ x, W x)) * e := by ring
            _ = e := by rw [hE', one_mul]
  have h2 := (abs_le.mp habs).2
  linarith

/-- Triple bound from pairing invariance: if `P ⊆ B'` and every
`B'`-shift moves the pairing `⟨densX*densY, f(·+t)⟩` by `≤ e` above
`⟨densX*densY, f⟩`, then `⟨densP*densX*densY, f⟩ ≤ ⟨densX*densY, f⟩ + e`
(average over `p ∈ P` of the shifted pairings, M1b adjoint). -/
theorem triple_le_of_pairing_inv268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {P X Y B' : Finset G} (hP : P.Nonempty) (hPsub : P ⊆ B')
    {f : G → ℝ} {e : ℝ}
    (hpair : ∀ t ∈ B', innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => f (x + t)) ≤ innerExp259 (convR260 (densR259 X) (densR259 Y)) f + e) :
    innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y)) f
      ≤ innerExp259 (convR260 (densR259 X) (densR259 Y)) f + e := by
  classical
  have hterm : ∀ p ∈ P, innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun z => f (p + z))
      ≤ innerExp259 (convR260 (densR259 X) (densR259 Y)) f + e := by
    intro p hp
    have heq : (fun z => f (p + z)) = (fun z => f (z + p)) := by
      funext z
      rw [add_comm p z]
    rw [heq]
    exact hpair p (hPsub hp)
  calc innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y)) f
      = innerExp259 (convR260 (densR259 P) (convR260 (densR259 X) (densR259 Y))) f := by
        rw [convR260_assoc268]
    _ = avgOn262 P (fun p => innerExp259 (convR260 (densR259 X) (densR259 Y))
          (fun z => f (p + z))) :=
        innerExp_conv_dens_eq_avgOn268 hP _ f
    _ ≤ innerExp259 (convR260 (densR259 X) (densR259 Y)) f + e :=
        avgOn_le_of_forall268 hP hterm

/-- Triple bound from *pointwise* invariance of `f` under `B'`-shifts
(the weight `densX*densY` is a density: `convDens262_nonneg`,
`expect_convDens262`, via `convDens_eq_convR263`). -/
theorem triple_le_of_pointwise_invariance268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {P X Y B' : Finset G} (hP : P.Nonempty) (hX : X.Nonempty)
    (hY : Y.Nonempty) (hPsub : P ⊆ B') {f : G → ℝ} {e : ℝ}
    (hinv : ∀ t ∈ B', ∀ x, |f (x + t) - f x| ≤ e) :
    innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y)) f
      ≤ innerExp259 (convR260 (densR259 X) (densR259 Y)) f + e := by
  classical
  have hHnn : ∀ x, 0 ≤ convR260 (densR259 X) (densR259 Y) x := by
    intro x
    have h1 := convDens262_nonneg hX hY x
    rwa [convDens_eq_convR263] at h1
  have hHexp : expectReal259 (convR260 (densR259 X) (densR259 Y)) = 1 := by
    have h1 := expect_convDens262 hX hY
    rwa [convDens_eq_convR263] at h1
  apply triple_le_of_pairing_inv268 hP hPsub
  intro t ht
  exact innerExp_shift_le_of_pointwise268 hHnn hHexp (hinv t ht)

/-- **M1 package (conditional)**: trigger bound `⟨X*Y, f⟩ ≤ δ0` +
pointwise `B'`-invariance of `f` at scale `e` + `P ⊆ B'` ⟹ a translate
`P'` of `P` with `⟨P', f⟩ ≤ δ0 + e`. With `f = subInd262 A (ε0/4)`,
`δ0 = (ε0/4)/8` (Stage3Input810 trigger) and `e ≤ (ε0/4)/8` this gives
the Stage3Input810 translate bound `(ε0/4)/4`. The remaining bridge
(h85's `F₀`-invariance ⟹ `f`-invariance) is flagged in the report. -/
theorem stage3_translate_package268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {P X Y B' : Finset G} (hP : P.Nonempty) (hX : X.Nonempty)
    (hY : Y.Nonempty) (hPsub : P ⊆ B') {f : G → ℝ} {δ0 e : ℝ}
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y)) f ≤ δ0)
    (hinv : ∀ t ∈ B', ∀ x, |f (x + t) - f x| ≤ e) :
    ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ innerExp259 (densR259 P') f ≤ δ0 + e := by
  have htriple := triple_le_of_pointwise_invariance268 hP hX hY hPsub hinv
  have hle : innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y)) f
      ≤ δ0 + e := by linarith [htriple, htrig]
  obtain ⟨t, ht⟩ := exists_translate_inner_le268 hP hX hY hle
  exact ⟨P.image (fun p => p + t), t, rfl, hP.image _, ht⟩

/-! ## §3. M2: the amended record `KmInputs268` and `sbound` -/

/-- Scratch-local amended record: the old `KmInputs265` at the same
constants plus the lower bounds `1 ≤ C10`, `1 ≤ Cd2`, `1 ≤ Cr` that
Sub267 §3.2 (M2) shows are necessary for the record `sbound` form. -/
structure KmInputs268 (K63 : ℕ) (Cprog Csize C10 Cd2 Cr Css : ℝ) where
  base265 : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css
  hC10ge1 : 1 ≤ C10
  hCd2ge1 : 1 ≤ Cd2
  hCrge1 : 1 ≤ Cr

/-- Projection `KmInputs268 → KmInputs265` (drop the lower bounds). -/
def KmInputs268.toKmInputs265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs268 K63 Cprog Csize C10 Cd2 Cr Css) :
    KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css :=
  h.base265

/-- The record `sbound` left side is monotone decreasing in each of
`C10, Cd2, Cr`: enlarging the constants only shrinks
`|G|·2^{-E}`, so the B3 conclusion gets easier. (Uses
`(d0+2)^10, (d0+2)^2 ≥ 0` and `logb₂(r'+1) ≥ 0`.) -/
theorem sbound_mono268 {N sbound C10 Cd2 Cr C10' Cd2' Cr' d0 : ℝ} {r' : ℕ}
    (h10 : C10 ≤ C10') (hd2 : Cd2 ≤ Cd2') (hr : Cr ≤ Cr') (hN : 0 ≤ N)
    (h : N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
        + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1))) ≤ sbound) :
    N * (2 : ℝ) ^ (-(C10' * (d0 + 2) ^ 10
        + Cd2' * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr' * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1))) ≤ sbound := by
  have ht1 := mul_le_mul_of_nonneg_right h10 (show (0 : ℝ) ≤ (d0 + 2) ^ 10 by positivity)
  have ht2 := mul_le_mul_of_nonneg_right hd2
    (show (0 : ℝ) ≤ (d0 + 2) ^ 2 * ((r' : ℝ) + 1) by positivity)
  have ht3 := mul_le_mul_of_nonneg_right hr
    (show (0 : ℝ) ≤ ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) from
      mul_nonneg (by positivity)
        (Real.logb_nonneg (by norm_num)
          (by have hnn := Nat.cast_nonneg (α := ℝ) r'; linarith)))
  have hE : C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
      ≤ C10' * (d0 + 2) ^ 10 + Cd2' * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr' * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
    linarith [ht1, ht2, ht3]
  have hpowle : (2 : ℝ) ^ (-(C10' * (d0 + 2) ^ 10
        + Cd2' * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr' * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
        + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hE])
  exact le_trans (mul_le_mul_of_nonneg_left hpowle hN) h

/-- With `C10 = Cd2 = Cr = 0` the record `sbound` left side is `|G|`
itself (Sub267 §3.2 obstruction at zero constants). -/
theorem sbound_eq_card_of_zero268 {N d0 : ℝ} {r' : ℕ} :
    N * (2 : ℝ) ^ (-((0 : ℝ) * (d0 + 2) ^ 10
        + 0 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + 0 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1))) = N := by
  simp

/-- Monotonicity of the whole record in `C10, Cd2, Cr` (only the B3
field's `sbound` clause mentions them; every other field is copied by
structure update). -/
noncomputable def KmInputs265_mono_constants268
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css C10' Cd2' Cr' : ℝ}
    (h10 : C10 ≤ C10') (hd2 : Cd2 ≤ Cd2') (hr : Cr ≤ Cr')
    (hKm : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    KmInputs265 K63 Cprog Csize C10' Cd2' Cr' Css := by
  refine { hKm with hC10 := ?_, hCd2 := ?_, hCr := ?_, hB3stage3 := ?_ }
  · exact le_trans hKm.hC10 h10
  · exact le_trans hKm.hCd2 hd2
  · exact le_trans hKm.hCr hr
  · intro r' Ns' _inst Γ ρ A2 k' d0 hprime hinj hreg hρpos hρle hΓcard hΓle
      hA2 hdens hk' h85 h77 hSS51 hRelG
    obtain ⟨rbound, sbound, hstage, hrbound, hsb⟩ :=
      hKm.hB3stage3 hprime hinj hreg hρpos hρle hΓcard hΓle hA2 hdens hk'
        h85 h77 hSS51 hRelG
    exact ⟨rbound, sbound, hstage, hrbound,
      sbound_mono268 h10 hd2 hr (by positivity) hsb⟩

/-- **WLOG `≥ 1`**: from any `KmInputs265` at `C10, Cd2, Cr`, the
amended record at `max C 1` (Sub267 M2 amendment). -/
noncomputable def kmInputs268_of_kmInputs265
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    KmInputs268 K63 Cprog Csize (max C10 1) (max Cd2 1) (max Cr 1) Css where
  base265 := KmInputs265_mono_constants268 (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) h
  hC10ge1 := le_max_right _ _
  hCd2ge1 := le_max_right _ _
  hCrge1 := le_max_right _ _

/-- **WLOG `≥ L` for any prescribed `L`** (same monotonicity, constants
`max C (max L 1)`): the record constants can be taken above any bound
the exponent-domination step needs (e.g. `C10 ≥ K63`, §4 below). -/
noncomputable def kmInputs268_atLeast_of_kmInputs265
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (L : ℝ) :
    KmInputs268 K63 Cprog Csize (max C10 (max L 1)) (max Cd2 (max L 1))
      (max Cr (max L 1)) Css where
  base265 := KmInputs265_mono_constants268 (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) h
  hC10ge1 := le_trans (le_max_right L 1) (le_max_right _ _)
  hCd2ge1 := le_trans (le_max_right L 1) (le_max_right _ _)
  hCrge1 := le_trans (le_max_right L 1) (le_max_right _ _)

/-- Existential form of the `≥ L` WLOG, with the lower bounds named. -/
theorem exists_kmInputs268_ge268
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (L : ℝ) :
    ∃ C10' Cd2' Cr' : ℝ,
      KmInputs268 K63 Cprog Csize C10' Cd2' Cr' Css
        ∧ 1 ≤ C10' ∧ L ≤ C10' ∧ 1 ≤ Cd2' ∧ L ≤ Cd2' ∧ 1 ≤ Cr' ∧ L ≤ Cr' :=
  ⟨max C10 (max L 1), max Cd2 (max L 1), max Cr (max L 1),
    kmInputs268_atLeast_of_kmInputs265 h L,
    le_trans (le_max_right L 1) (le_max_right _ _),
    le_trans (le_max_left L 1) (le_max_right _ _),
    le_trans (le_max_right L 1) (le_max_right _ _),
    le_trans (le_max_left L 1) (le_max_right _ _),
    le_trans (le_max_right L 1) (le_max_right _ _),
    le_trans (le_max_left L 1) (le_max_right _ _)⟩

/-- **Conditional exponent domination** (M2 core): with `C10 ≥ K63`,
`Cd2 ≥ 1`, `Cr ≥ 0`, the rank bound
`R ≤ (r'+1) + K63·(d0+2)^8` (from `Γ.card ≤ r'` + Sub312 rank budget),
and the log bound `logb₂(2πR/ρ') ≤ (d0+2)^2`, the record exponent
dominates: `R·logb₂(2πR/ρ') ≤ E(C10,Cd2,Cr)`. The last hypothesis is
the remaining ρ′-floor input (see `rho'_ge_of_floor268` and report). -/
theorem exponent_domination268 {C10 Cd2 Cr d0 ρ' : ℝ} {K63 : ℕ} {r' R : ℕ}
    (hC10 : (K63 : ℝ) ≤ C10) (hCd2 : 1 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') ≤ (d0 + 2) ^ 2) :
    (R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
  classical
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hpow2nn : (0 : ℝ) ≤ (d0 + 2) ^ 2 := by positivity
  have hterm1 : ((r' : ℝ) + 1) * (d0 + 2) ^ 2
      ≤ Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hCd2
      (show (0 : ℝ) ≤ (d0 + 2) ^ 2 * ((r' : ℝ) + 1) by positivity)
    simp only [one_mul] at h1
    linarith [h1]
  have hterm2 : (K63 : ℝ) * (d0 + 2) ^ 10 ≤ C10 * (d0 + 2) ^ 10 :=
    mul_le_mul_of_nonneg_right hC10 (by positivity)
  have hterm3 : (0 : ℝ)
      ≤ Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg hCr (by positivity))
    exact Real.logb_nonneg (by norm_num)
      (by have hnn := Nat.cast_nonneg (α := ℝ) r'; linarith)
  calc (R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ (R : ℝ) * (d0 + 2) ^ 2 := mul_le_mul_of_nonneg_left hlog hRnn
    _ ≤ (((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8) * (d0 + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hR hpow2nn
    _ = ((r' : ℝ) + 1) * (d0 + 2) ^ 2 + (K63 : ℝ) * (d0 + 2) ^ 10 := by ring
    _ ≤ Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) + C10 * (d0 + 2) ^ 10 :=
        add_le_add hterm1 hterm2
    _ ≤ C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
        linarith [hterm3]

/-- Record `sbound` from the Prop. 7.7 size, under the explicit
log bound of `exponent_domination268` (Sub312 `record_sbound_le267`
composed). -/
theorem sbound_le_of_exponent_domination268 {C10 Cd2 Cr d0 ρ' N : ℝ}
    {K63 : ℕ} {r' R : ℕ}
    (hρ' : 0 < ρ') (hRpos : 0 < R) (hN : 0 ≤ N)
    (hC10 : (K63 : ℝ) ≤ C10) (hCd2 : 1 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') ≤ (d0 + 2) ^ 2) :
    N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
        + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (ρ' / (2 * Real.pi * (R : ℝ))) ^ R * N :=
  record_sbound_le267 hρ' hRpos hN
    (exponent_domination268 hC10 hCd2 hCr hR hlog)

/-- ρ′ floor algebra (h85 clause): from
`(ρ0·ν·(1/2)²)/(10⁶·Γ²·(1+D263)) ≤ 2ρ'` extract
`ρ0·ν/(8·10⁶·Γ²·(1+D263)) ≤ ρ'`. Deriving
`logb₂(2πR/ρ') ≤ (d0+2)^2` from this additionally needs lower bounds
on `ρ0` (absent from the B3 field) and on `ν` (supplied by M3),
upper bounds on `Γ, R, D263` — see report M2. -/
theorem rho'_ge_of_floor268 {ρ0 ν ρ' Γcard D263 : ℝ}
    (hden : 0 < 1000000 * Γcard ^ 2 * (1 + D263))
    (hfloor : ((ρ0 * ν * (1 / 2 : ℝ) ^ 2)
        / (1000000 * Γcard ^ 2 * (1 + D263))) ≤ 2 * ρ') :
    ρ0 * ν / (8000000 * Γcard ^ 2 * (1 + D263)) ≤ ρ' := by
  have hpos2 : (0 : ℝ) < 8000000 * Γcard ^ 2 * (1 + D263) := by
    have h8 : (0 : ℝ) < 8 * (1000000 * Γcard ^ 2 * (1 + D263)) := by
      linarith [hden]
    have heq : (8:ℝ) * (1000000 * Γcard ^ 2 * (1 + D263))
        = 8000000 * Γcard ^ 2 * (1 + D263) := by ring
    rwa [heq] at h8
  rw [div_le_iff₀ hden] at hfloor
  rw [div_le_iff₀ hpos2]
  ring_nf at hfloor ⊢
  linarith [hfloor]

/-! ## §4. M3: parameter selection -/

/-- `√η ≥ (1/2)^D` from `η ≥ 1/2^D` (via `(1/2)^D ≤ √((1/2)^D)`). -/
theorem sqrt_ge_pow_half268 {D : ℕ} {η : ℝ} (hη : (1 : ℝ) / (2 : ℝ) ^ D ≤ η) :
    (1 / 2 : ℝ) ^ D ≤ Real.sqrt η := by
  classical
  have ha0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ D := by positivity
  have ha1 : (1 / 2 : ℝ) ^ D ≤ 1 := by
    have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) (Nat.zero_le D)
    simpa using h
  have hsq : ((1 / 2 : ℝ) ^ D) ^ 2 ≤ (1 / 2 : ℝ) ^ D := by
    calc ((1 / 2 : ℝ) ^ D) ^ 2 = (1 / 2 : ℝ) ^ D * (1 / 2 : ℝ) ^ D := by ring
      _ ≤ (1 / 2 : ℝ) ^ D * 1 := mul_le_mul_of_nonneg_left ha1 ha0
      _ = (1 / 2 : ℝ) ^ D := mul_one _
  have hasqrt : (1 / 2 : ℝ) ^ D ≤ Real.sqrt ((1 / 2 : ℝ) ^ D) := by
    calc (1 / 2 : ℝ) ^ D = Real.sqrt (((1 / 2 : ℝ) ^ D) ^ 2) :=
          (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ D) := Real.sqrt_le_sqrt hsq
  have haeq : ((1 / 2 : ℝ) ^ D) = (1 : ℝ) / (2 : ℝ) ^ D := by
    rw [div_pow, one_pow]
  calc (1 / 2 : ℝ) ^ D ≤ Real.sqrt ((1 / 2 : ℝ) ^ D) := hasqrt
    _ = Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ D) := by rw [haeq]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt hη

/-- **M3 parameter selection** (`ε = 1/2` form): given `η > 0` with the
fit condition `2^{-Dpar} ≤ η`, the parameters
`ε = 1/2`, `ν = min 1 (√η/4)`, `k = Dpar + 2` satisfy every parameter
hypothesis of Sub312 `stage3_prog267` / the B3-field `h85`/`hSS51`
∀-inputs, including a `Dpar`-explicit ν lower bound
`√(2^{-Dpar})/4 ≤ ν` for the ρ′ floor. (No `η ≤ 1` needed: the `min`
caps `ν`.) The remaining M3 input is producing `Dpar` with
`(Dpar:ℝ) ≤ d0` and the fit condition from stage-2 data — see
`exists_Dpar_iff268`. -/
theorem exists_params268 {Dpar : ℕ} {η : ℝ} (hηpos : 0 < η)
    (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η) :
    ∃ (ε ν : ℝ) (k : ℕ),
      0 ≤ ε ∧ (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε ∧ (k : ℝ) ≤ (Dpar : ℝ) + 2
      ∧ 0 < ν ∧ ν ≤ 1 ∧ ν ≤ ε * Real.sqrt η
      ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 4 ≤ ν
      ∧ 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η
      ∧ (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) := by
  classical
  have hsqrtη : (1 / 2 : ℝ) ^ Dpar ≤ Real.sqrt η := sqrt_ge_pow_half268 hηge
  have hsle : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt η :=
    Real.sqrt_le_sqrt hηge
  have hs1 : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ 1 := by
    have hle1 : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ 1 := by
      have heq : ((1 : ℝ) / (2 : ℝ) ^ Dpar) = (1 / 2 : ℝ) ^ Dpar := by
        rw [div_pow, one_pow]
      rw [heq]
      have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num) (Nat.zero_le Dpar)
      simpa using h
    calc Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
      _ = 1 := Real.sqrt_one
  refine ⟨1 / 2, min 1 (Real.sqrt η / 4), Dpar + 2, by norm_num, ?_, ?_,
    lt_min (by norm_num) (by positivity), min_le_left _ _, ?_, ?_, ?_,
    ⟨1, by norm_num, le_refl 1, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)⟩⟩
  · exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by have hnn := Nat.cast_nonneg (α := ℝ) Dpar; linarith)
  · push_cast
    exact le_refl _
  · calc min 1 (Real.sqrt η / 4) ≤ Real.sqrt η / 4 := min_le_right _ _
      _ ≤ (1 / 2 : ℝ) * Real.sqrt η := by
          have hnn := Real.sqrt_nonneg η
          linarith
  · apply le_min
    · linarith [hs1]
    · linarith [hsle]
  · have hLHS : 2 * (1 / 2 : ℝ) ^ (Dpar + 2) = (1 / 2 : ℝ) ^ Dpar / 2 := by
      rw [pow_add]
      ring
    calc 2 * (1 / 2 : ℝ) ^ (Dpar + 2) = (1 / 2 : ℝ) ^ Dpar / 2 := hLHS
      _ ≤ Real.sqrt η / 2 := by linarith [hsqrtη]
      _ = (1 / 2 : ℝ) * Real.sqrt η := by ring

/-- **M3 parameter selection, `ε = 1/10` form** (the paper's
`ε ≈ ε₀/16` regime): under `8 ≤ Dpar` (so `1/(Dpar+2) ≤ 1/10` and
`(1/2)^{Dpar} ≤ 1/256`, giving the decay at `k = Dpar+2`), choose
`ε = 1/10`, `ν = min 1 (√η/20)`, `k = Dpar+2`. -/
theorem exists_params_tenth268 {Dpar : ℕ} (hD8 : 8 ≤ Dpar) {η : ℝ} (hηpos : 0 < η)
    (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η) :
    ∃ (ε ν : ℝ) (k : ℕ),
      0 ≤ ε ∧ (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε ∧ (k : ℝ) ≤ (Dpar : ℝ) + 2
      ∧ 0 < ν ∧ ν ≤ 1 ∧ ν ≤ ε * Real.sqrt η
      ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 20 ≤ ν
      ∧ 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η
      ∧ (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) := by
  classical
  have hsqrtη : (1 / 2 : ℝ) ^ Dpar ≤ Real.sqrt η := sqrt_ge_pow_half268 hηge
  have hsle : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt η :=
    Real.sqrt_le_sqrt hηge
  have hs1 : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ 1 := by
    have hle1 : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ 1 := by
      have heq : ((1 : ℝ) / (2 : ℝ) ^ Dpar) = (1 / 2 : ℝ) ^ Dpar := by
        rw [div_pow, one_pow]
      rw [heq]
      have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num) (Nat.zero_le Dpar)
      simpa using h
    calc Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
      _ = 1 := Real.sqrt_one
  -- `5a ≤ √a` for `a = (1/2)^Dpar ≤ 1/256`.
  set a : ℝ := (1 / 2 : ℝ) ^ Dpar with hadef
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have ha256 : a ≤ (1 : ℝ) / 256 := by
    have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) hD8
    have h8 : (1 / 2 : ℝ) ^ 8 = (1 : ℝ) / 256 := by norm_num
    rwa [h8] at h
  have hsqa : Real.sqrt a ≤ 1 / 16 := by
    calc Real.sqrt a ≤ Real.sqrt ((1 : ℝ) / 256) := Real.sqrt_le_sqrt ha256
      _ = 1 / 16 := by
          rw [show ((1 : ℝ) / 256) = (1 / 16 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h5 : 5 * a ≤ Real.sqrt a := by
    have hah : a ≤ Real.sqrt a / 16 := by
      calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha0).symm
        _ ≤ Real.sqrt a * (1 / 16) :=
            mul_le_mul_of_nonneg_left hsqa (Real.sqrt_nonneg a)
        _ = Real.sqrt a / 16 := by ring
    have hsnn := Real.sqrt_nonneg a
    linarith [hah, hsnn]
  refine ⟨1 / 10, min 1 (Real.sqrt η / 20), Dpar + 2, by norm_num, ?_, ?_,
    lt_min (by norm_num) (by positivity), min_le_left _ _, ?_, ?_, ?_,
    ⟨1, by norm_num, le_refl 1, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)⟩⟩
  · apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10)
    have hcast : (8 : ℝ) ≤ (Dpar : ℝ) := by exact_mod_cast hD8
    linarith
  · push_cast
    exact le_refl _
  · calc min 1 (Real.sqrt η / 20) ≤ Real.sqrt η / 20 := min_le_right _ _
      _ ≤ (1 / 10 : ℝ) * Real.sqrt η := by
          have hnn := Real.sqrt_nonneg η
          linarith
  · apply le_min
    · linarith [hs1, Real.sqrt_nonneg ((1 : ℝ) / (2 : ℝ) ^ Dpar)]
    · linarith [hsle]
  · have hLHS : 2 * (1 / 2 : ℝ) ^ (Dpar + 2) = a / 2 := by
      rw [hadef, pow_add]
      ring
    have hsqrtage : Real.sqrt a ≤ Real.sqrt η := by
      have haeq : a = (1 : ℝ) / (2 : ℝ) ^ Dpar := by
        rw [hadef, div_pow, one_pow]
      rw [haeq]
      exact Real.sqrt_le_sqrt hηge
    calc 2 * (1 / 2 : ℝ) ^ (Dpar + 2) = a / 2 := hLHS
      _ ≤ (1 / 10 : ℝ) * Real.sqrt η := by
          linarith [h5, hsqrtage, Real.sqrt_nonneg a, hsqrtη]

/-- The `Dpar ≤ d0` fit condition for `η`, characterized: some
`D : ℕ` with `(D:ℝ) ≤ d0` and `2^{-D} ≤ η` exists iff
`2^{-⌊d0⌋₊} ≤ η`. Since `2^{-d0} ≤ 2^{-⌊d0⌋₊}` (rpow), the weaker
stage-2-shaped bound `η ≥ 2^{-d0}` does *not* suffice — this is the
exact remaining M3 fit input (`2dk'+1 ≤ ⌊d0⌋₊` from stage 2). -/
theorem exists_Dpar_iff268 {d0 η : ℝ} (hd0 : 0 ≤ d0) :
    (∃ D : ℕ, (D : ℝ) ≤ d0 ∧ (1 : ℝ) / (2 : ℝ) ^ D ≤ η)
      ↔ (1 : ℝ) / (2 : ℝ) ^ (Nat.floor d0) ≤ η := by
  constructor
  · rintro ⟨D, hDle, hDη⟩
    have hDfloor : D ≤ Nat.floor d0 := Nat.le_floor hDle
    have hpowle : (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (Nat.floor d0) :=
      pow_le_pow_right₀ (by norm_num) hDfloor
    exact le_trans (one_div_le_one_div_of_le (by positivity) hpowle) hDη
  · intro h
    exact ⟨Nat.floor d0, Nat.floor_le hd0, h⟩

/-! ## §5. M3+M6 centerpiece: stage-3 core with selected parameters,
exporting `Δ, ρ'`, the floor, closeness, and `F₀`-invariance -/

/-- **Stage-3 progression core with parameters selected (M3), consuming
the B3-field ∀-inputs verbatim (M6)**: `h85` (Sub298 ∀-form), `hSS51`
(B1 ∀-form at the product group), `h77` (cyclic ∀-form, Sub297 shape).
Unlike Sub312 `stage3_prog267` (which takes `ε1 ν η k Dpar` as
hypotheses and discards the h85 invariance/floor packages), this
version selects `ε ν k` by `exists_params268` from the fit condition
`2^{-Dpar} ≤ |Mm|/|Ll|` with `(Dpar:ℝ) ≤ d0`, and exports: the regular
Bohr set `Bohr(Γ₀∪Δ, ρ')` containing `P`, the ρ′ floor at the chosen
`ν`, the spectrum-closeness clause, and the h85 invariance clause for
`F₀ = convExp (convExp (indFun263 A2) (indFun263 Mm)) (indFun263 Ll)`
at `4ε`-scale. Rank bound is the record bound (Sub312
`rankBudget267`); size is the Prop. 7.7 size at `ρ'`. The
`Stage3Input810` translate clause is *not* claimed here (M1a bridge
from this `F₀`-invariance to `subInd262`-invariance remains — see
`stage3_translate_package268` for the conditional form). -/
theorem stage3_core268
    {K63 : ℕ} {Css : ℝ} (hCss : 0 ≤ Css)
    (hK63ge : 512 * Css + 16 ≤ (K63 : ℝ))
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
    (hreg0 : IsRegularBohr Γ0 ρ0) (hρ0pos : 0 < ρ0) (hρ0le1 : ρ0 ≤ 1)
    (hΓ0card : 1 ≤ Γ0.card)
    {A2 Mm Ll : Finset (∀ i, ZMod (Ns' i))}
    (hA2 : A2.Nonempty) (hMm : Mm.Nonempty) (hLl : Ll.Nonempty)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Dpar : ℕ} (hDpar : (Dpar : ℝ) ≤ d0)
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (Mm.card : ℝ) / (Ll.card : ℝ))
    (h85 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
      {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
      {ε ν η Dexp D263 : ℝ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
      M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
      η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
      2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
      Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
        k ε Dexp →
      2 * Dexp + 4 * Real.log 2 ≤ D263 →
      ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
        (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
        T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
        0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
        ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
        (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
            (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
        (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
            ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
          ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
        (∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
              ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
        (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
          ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
            convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
            4 * ε * (((A.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
              ((M.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
        (∀ x,
          ‖convExp (iterConv (densityOfSubset X) k)
              (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
            convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
            ε * (((A.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
              ((M.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
        (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
          2 * Real.log 2 ≤ D263))
    (hSS51 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
      {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp)
    (h77 : ∀ {Nmon : ℕ} [NeZero Nmon]
      {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
      Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
      0 ≤ ρ0 → ρ0 ≤ 1 →
      ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
        (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
        P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
        (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) ≤ (P.card : ℝ)) :
    ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ε ν : ℝ) (k : ℕ)
      (XT P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
      IsProperProg262 P R ∧ P ⊆ bohrSet (Γ0 ∪ Δ) ρ' ∧ P ⊆ bohrSet Γ0 ρ0 ∧
      (R : ℝ) ≤ (Γ0.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
      (ρ' / (2 * Real.pi * (R : ℝ))) ^ R * ((∏ i, Ns' i : ℕ) : ℝ)
        ≤ (P.card : ℝ) ∧
      ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ)
        + 4 * (2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
      0 < ν ∧ ν ≤ 1 ∧ ν ≤ ε * Real.sqrt ((Mm.card : ℝ) / (Ll.card : ℝ))
      ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 4 ≤ ν ∧
      0 ≤ ε ∧ (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε ∧ (k : ℝ) ≤ (Dpar : ℝ) + 2
      ∧ 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt ((Mm.card : ℝ) / (Ll.card : ℝ)) ∧
      (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
          (1000000 * (Γ0.card : ℝ) ^ 2
            * (1 + (2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
      (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
        ‖convExp (convExp (indFun263 A2) (indFun263 Mm)) (indFun263 Ll) (x + t) -
          convExp (convExp (indFun263 A2) (indFun263 Mm)) (indFun263 Ll) x‖ ≤
          4 * ε * (((A2.card : ℝ) /
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
            ((Mm.card : ℝ) /
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
      (∀ γ ∈ Finset.univ.filter
          (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
            ‖fourierCoeff (densityOfSubset XT) ψ‖),
        ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) := by
  classical
  have hΓ0pos : 0 < (Γ0.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hΓ0card)
  have hηpos : 0 < (Mm.card : ℝ) / (Ll.card : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hMm)
      (by exact_mod_cast Finset.card_pos.mpr hLl)
  obtain ⟨ε1, ν, k, hε0, hεge, hkle, hν0, hν1, hνle, hνlow, hdecay, hKex⟩ :=
    exists_params268 hηpos hηfit
  obtain ⟨Dexp, hDexp, hSS⟩ :=
    hSS51 hρ0pos (le_trans hρ0le1 (by norm_num)) hreg0 hΓ0pos
      hA2 hMm hLl hε0 hkle hεge hKex hηfit
  have hD263bd : 2 * Dexp + 4 * Real.log 2
      ≤ 2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2 := by
    linarith [hDexp]
  obtain ⟨Δ, ρ', _T, XT, _z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    hrank', hfloor, _hsizeB', hclose, hinvar, _hcs, _hD263T⟩ :=
    h85 hρ0pos (le_trans hρ0le1 (by norm_num)) hreg0 hΓ0pos
      hMm hLl hε0 hν0 hν1 rfl hνle hdecay hSS hD263bd
  have hρ'le1 : ρ' ≤ 1 := le_trans hρ'le hρ0le1
  obtain ⟨P, R, hPprog, hPsubB', hR_eq, hPsize⟩ :=
    exists_properProg_product267 (Ns' := Ns') hprime hinj h77
      (Γ' := Γ0 ∪ Δ) hρ'pos.le hρ'le1
  have hPsubΓ0 : P ⊆ bohrSet Γ0 ρ0 := by
    intro x hx
    have hxB' : x ∈ bohrSet (Γ0 ∪ Δ) ρ' := hPsubB' hx
    rw [mem_bohrSet] at hxB' ⊢
    intro γ hγ
    have h := hxB' γ (Finset.mem_union_left Δ hγ)
    linarith [hρ'le]
  have hRcast : (R : ℝ) = ((Γ0 ∪ Δ).card : ℝ) + 1 := by
    rw [hR_eq]
    push_cast
    ring
  have hbudget := rankBudget267 (K63n := K63) hCss hK63ge hd0 hDpar
  have hRbound : (R : ℝ) ≤ (Γ0.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
    rw [hRcast]
    linarith [hrank', hbudget]
  exact ⟨Δ, ρ', ε1, ν, k, XT, P, R, hρ'pos, hρ'le, hreg', hPprog, hPsubB',
    hPsubΓ0, hRbound, hPsize, hrank', hν0, hν1, hνle, hνlow, hε0, hεge, hkle,
    hdecay, hfloor, hinvar, hclose⟩

/-! ## §6. M4: regular-dilate / doubling instantiation (one step) -/

/-- `Y + Bohr(Γ,ρB) ⊆ Bohr(Γ,ρY+ρB)` for `Y ⊆ Bohr(Γ,ρY)`
(`add_mem_bohrSet` pointwise). -/
theorem bohr_sum_subset268 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Γ : Finset (AddChar G ℂ)} {ρY ρB : ℝ} {Y : Finset G}
    (hYsub : Y ⊆ bohrSet Γ ρY) :
    ((Y ×ˢ bohrSet Γ ρB).image (fun p => p.1 + p.2)) ⊆ bohrSet Γ (ρY + ρB) := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  have hp' := Finset.mem_product.mp hp
  exact add_mem_bohrSet (hYsub hp'.1) hp'.2

/-- **M4 instantiation**: Sub312 `doubling_of_ratio267` at
`Bη = Bohr(Γ,ρB)`, `S = Bohr(Γ,ρY+ρB)`: the sumset inclusion is
`bohr_sum_subset268`; the size ratio `|S| ≤ 2^{D'}|Bη|` remains the
regularity input. -/
theorem doubling_bohr268 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Γ : Finset (AddChar G ℂ)} {ρY ρB : ℝ} {Y : Finset G} {D D' : ℝ}
    (hYsub : Y ⊆ bohrSet Γ ρY)
    (hS : ((bohrSet Γ (ρY + ρB)).card : ℝ)
      ≤ (2 : ℝ) ^ D' * ((bohrSet Γ ρB).card : ℝ))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ ρB).card : ℝ) ≤ (Y.card : ℝ)) :
    (((Y ×ˢ bohrSet Γ ρB).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (2 : ℝ) ^ (D + D') * (Y.card : ℝ) :=
  doubling_of_ratio267 (bohr_sum_subset268 hYsub) hS hratio

/-- **M4, one regular dilate step**: at a regular radius `r` with
`Y ⊆ Bohr(Γ, δr)`, `δ ≤ 1/(100·#Γ)`, the regular dilate
`Bohr(Γ,(1+δ)r)` has `|·| ≤ (1+100δ·#Γ)|Bohr(Γ,r)| ≤ 2|Bohr(Γ,r)|`
(IsRegularBohr at `δ`), so `|Y + Bohr(Γ,r)| ≤ 2^{D+1}|Y|` given the
stage-2 ratio `2^{-D}|Bohr(Γ,r)| ≤ |Y|`. Iterating this step to reach
a factor-2 dilate (and the paper's `η ∈ [δ²/2, δ²]` window, plus the
second doubling for `X+Y+Bη`) is the remaining M4 work. -/
theorem doubling_bohr_regular_step268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r δ : ℝ} {Y : Finset G} {D : ℝ}
    (hΓcard : 0 < Γ.card) (hδpos : 0 < δ) (hδle : δ ≤ 1 / (100 * (Γ.card : ℝ)))
    (hreg : IsRegularBohr Γ r) (hYsub : Y ⊆ bohrSet Γ (δ * r))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (Y.card : ℝ)) :
    (((Y ×ˢ bohrSet Γ r).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (2 : ℝ) ^ (D + 1) * (Y.card : ℝ) := by
  classical
  have hΓpos : (0 : ℝ) < 100 * (Γ.card : ℝ) :=
    mul_pos (by norm_num) (by exact_mod_cast hΓcard)
  have hfactor : 100 * δ * (Γ.card : ℝ) ≤ 1 := by
    have h1 := (le_div_iff₀ hΓpos).mp hδle
    linarith [h1]
  have hS : ((bohrSet Γ (δ * r + r)).card : ℝ)
      ≤ (2 : ℝ) ^ (1 : ℝ) * ((bohrSet Γ r).card : ℝ) := by
    have hregδ := (hreg δ hδpos hδle).2
    have heq : δ * r + r = (1 + δ) * r := by ring
    rw [heq, Real.rpow_one]
    refine le_trans hregδ ?_
    have hcardnn : (0 : ℝ) ≤ ((bohrSet Γ r).card : ℝ) := Nat.cast_nonneg _
    have h2 : (1 : ℝ) + 100 * δ * (Γ.card : ℝ) ≤ 2 := by linarith [hfactor]
    exact mul_le_mul_of_nonneg_right h2 hcardnn
  exact doubling_bohr268 hYsub hS hratio

/-! ## §7. M5: uniformity over trigger pairs -/

/-- For arbitrary nonempty `X, Y` in a finite group, only
`1/|G| ≤ |X|/|Y|` holds — no bound in terms of `d0`. Arbitrary
trigger pairs can have `|X|/|Y|` as small as `1/|G|`, for which the
M3 fit condition `2^{-Dpar} ≤ η` with `(Dpar:ℝ) ≤ d0` fails whenever
`⌊d0⌋₊ < log₂|G|`. This is the quantitative content of the M5
∀-gap (see report). -/
theorem eta_ge_card_inv268 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (1 : ℝ) / ((Fintype.card G : ℝ)) ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  have hYle : (Y.card : ℝ) ≤ ((Fintype.card G : ℝ)) := by
    have h1 := Finset.card_le_univ Y
    exact_mod_cast h1
  have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hY
  have hGpos : (0 : ℝ) < ((Fintype.card G : ℝ)) := by
    exact_mod_cast Fintype.card_pos (α := G)
  rw [div_le_iff₀ hGpos, div_mul_eq_mul_div, le_div_iff₀ hYpos]
  calc (1 : ℝ) * (Y.card : ℝ) = (Y.card : ℝ) := one_mul _
    _ ≤ ((Fintype.card G : ℝ)) := hYle
    _ = 1 * ((Fintype.card G : ℝ)) := (one_mul _).symm
    _ ≤ (X.card : ℝ) * ((Fintype.card G : ℝ)) :=
        mul_le_mul_of_nonneg_right hX1 hGpos.le

/-- `Stage3Input810` (Sub294 §5) *is* the ∀-trigger-pair statement,
with `rbound, sbound` fixed before `(X, Y)` are quantified. -/
theorem stage3Input810_iff268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) (k : ℕ) (ε0 rbound sbound : ℝ) :
    Stage3Input810 A B k ε0 rbound sbound ↔
      ∀ {X Y : Finset G}, X.Nonempty → Y.Nonempty
        → innerExp259 (convR260 (densR259 X) (densR259 Y))
            (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8
        → ∃ P : Finset G, ∃ r' : ℕ, ∃ θ' : G, IsProperProg262 P r'
            ∧ P ⊆ B.image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
            ∧ sbound ≤ (P.card : ℝ)
            ∧ ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t)
                ∧ P'.Nonempty
                ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4))
                    ≤ (ε0 / 4) / 4 := by
  unfold Stage3Input810
  exact Iff.rfl

/-- Uniform construction ⟹ `Stage3Input810`. The per-pair
construction must produce bounds `rbound, sbound` independent of the
trigger pair; `stage3_core268` (per stage-2 pair) gives a uniform
*rank* bound but a pair-dependent Prop. 7.7 `sbound` (through `ρ′`),
so M5 remains open without the M2 log-bound uniformly over pairs
(see report). -/
theorem stage3Input810_of_uniform268 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B : Finset G} {k : ℕ} {ε0 rbound sbound : ℝ}
    (hpair : ∀ {X Y : Finset G}, X.Nonempty → Y.Nonempty
      → innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8
      → ∃ P : Finset G, ∃ r' : ℕ, ∃ θ' : G, IsProperProg262 P r'
          ∧ P ⊆ B.image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
          ∧ sbound ≤ (P.card : ℝ)
          ∧ ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t)
              ∧ P'.Nonempty
              ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4))
                  ≤ (ε0 / 4) / 4) :
    Stage3Input810 A B k ε0 rbound sbound :=
  (stage3Input810_iff268 A B k ε0 rbound sbound).mpr hpair

end Erdos787Analytic.Sub316B3

-- M6 upstream-interface evidence (see report §M6):
#check @Erdos787Analytic.Sub298CrootSisask.exists_km85_of_ss51_output264
#check @Erdos787Analytic.Sub297OneStep.prop77_of_succMin264
#check @Erdos787Analytic.Sub312Bridges.stage3_prog267
#check @Erdos787Analytic.Sub312Bridges.record_sbound_le267

#print axioms Erdos787Analytic.Sub316B3.convR260_assoc268
#print axioms Erdos787Analytic.Sub316B3.innerExp_conv_dens_eq_avgOn268
#print axioms Erdos787Analytic.Sub316B3.exists_translate_inner_le268
#print axioms Erdos787Analytic.Sub316B3.stage3_translate268
#print axioms Erdos787Analytic.Sub316B3.innerExp_shift_le_of_pointwise268
#print axioms Erdos787Analytic.Sub316B3.triple_le_of_pointwise_invariance268
#print axioms Erdos787Analytic.Sub316B3.stage3_translate_package268
#print axioms Erdos787Analytic.Sub316B3.sbound_mono268
#print axioms Erdos787Analytic.Sub316B3.KmInputs265_mono_constants268
#print axioms Erdos787Analytic.Sub316B3.kmInputs268_of_kmInputs265
#print axioms Erdos787Analytic.Sub316B3.exponent_domination268
#print axioms Erdos787Analytic.Sub316B3.sbound_le_of_exponent_domination268
#print axioms Erdos787Analytic.Sub316B3.exists_params268
#print axioms Erdos787Analytic.Sub316B3.exists_params_tenth268
#print axioms Erdos787Analytic.Sub316B3.exists_Dpar_iff268
#print axioms Erdos787Analytic.Sub316B3.stage3_core268
#print axioms Erdos787Analytic.Sub316B3.doubling_bohr_regular_step268
#print axioms Erdos787Analytic.Sub316B3.eta_ge_card_inv268
#print axioms Erdos787Analytic.Sub316B3.stage3Input810_of_uniform268
