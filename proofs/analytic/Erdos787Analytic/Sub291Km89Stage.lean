import Erdos787Analytic.Sub288Km8
import Erdos787Analytic.Sub285Km7
import Erdos787Analytic.Sub284Km411

/-!
# Sub263 (KM §8 assignment): discharge of stage1 + stage2 of
`Sub288Km8.lemma84_of_inputs262`, plus doubled-cube safety for Prop 8.9

Scratch only: `C:\Temp\opencode\sub263_km89stage.lean` (+ report
`C:\Temp\opencode\sub263_km89stage.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub263_km89stage.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Contents:
* §0 bridges (locExpect/innerExp, subInd/sublevelInd, conv commutation,
  counting bridges for avgOn/convAvg of Sub285);
* §1 doubled-cube safety (`doubledCube_safe263`, `doubledCube_isSafe288263`):
  the `{2φ(b) : b ∈ C_m}` set of paper Prop 8.9 is 2-safe, via Sub285
  Prop 7.17 for the full interval box of length `4m+1` + translate/subset
  transfer, under the explicit hypothesis `4m+1 ≤ δN`;
* §2 stage1 discharge (`stage1_package_of_smoothing263`,
  `stage1_package_km263`, `stage1_of_isRegular263`): Cor 7.10 smoothing
  (Sub285, KM `12r` counting form and in-tree `100r` form) + the
  `⟨B⋆B,g⟩ = ⟨B, B*g⟩` identity + θ-pigeonhole, giving Sub288's stage1
  package with `Bδ = Bohr(Γ,ηρ)`, `C = {θ-b : b ∈ B}`;
* §3 stage2 discharge (`stage2_of_cor413263`): Sub284 Cor 4.13 instantiated
  into Sub288's stage2 signature (needs `ε0 > 0` to choose `k'`);
* §4 assembly (`stage1_and_stage2_of_isRegular263`,
  `lemma84_of_stage12_263`, `prop89_then_lemma84_of_stage12_263`):
  stage1 ∧ stage2 from in-tree inputs; only Sub288's stage3
  (Lem 8.5 + Prop 7.7) remains.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8

namespace Erdos787Analytic.Sub291Km89Stage

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Bridges -/

/-- `locExpect261` (Sub282) and `innerExp259` (Sub270) are definitionally
the same (`Sub288.innerExp_eq_locExpect262` is the same `rfl`). -/
theorem locExpect_eq_innerExp263 (W f : G → ℝ) :
    locExpect261 W f = innerExp259 W f := rfl

/-- Sub288's `subInd262` and Sub284's `sublevelInd262` are the same
function (`𝟙{(A⋆A) ≤ 1+ε}`), definitionally. -/
theorem subInd_eq_sublevel263 (A : Finset G) (ε : ℝ) :
    subInd262 A ε = sublevelInd262 A ε := rfl

/-- Sub284's `convDens262 B C` is definitionally Sub288's weight
`convR260 (densR259 B) (densR259 C)`. -/
theorem convDens_eq_convR263 (B C : Finset G) :
    convDens262 B C = convR260 (densR259 B) (densR259 C) := rfl

/-- Convolution commutes: `(f*g)(x) = (g*f)(x)` (reindex `y ↦ x-y`). -/
theorem convR260_comm263 (f g : G → ℝ) (x : G) :
    convR260 f g x = convR260 g f x := by
  have hsum : (∑ y : G, f y * g (x - y)) = ∑ y : G, g y * f (x - y) := by
    rw [← Equiv.sum_comp (Equiv.subLeft x) (fun y => g y * f (x - y))]
    refine Finset.sum_congr rfl fun y _ => ?_
    show f y * g (x - y) = g (x - y) * f (x - (x - y))
    have heq : x - (x - y) = y := by abel
    rw [heq, mul_comm]
  unfold convR260 expectReal259
  rw [hsum]

/-- Counting average `avgOn262` (Sub285) is the density inner product
`⟨densR_S, f⟩`. -/
theorem avgOn_eq_innerExp263 {S : Finset G} (hS : S.Nonempty) (f : G → ℝ) :
    avgOn262 S f = innerExp259 (densR259 S) f := by
  classical
  have hterm : ∀ x : G, densR259 S x * f x
      = if x ∈ S then ((Fintype.card G : ℝ) / (S.card : ℝ)) * f x else 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [densR259, hx]
  unfold avgOn262 innerExp259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x),
    Finset.sum_ite_mem Finset.univ S
      (fun x => ((Fintype.card G : ℝ) / (S.card : ℝ)) * f x),
    Finset.univ_inter, ← Finset.mul_sum]
  have hSne : (S.card : ℝ) ≠ 0 := cardA_ne259 hS
  have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
  field_simp

/-- Convolution with a subset density, in counting terms:
`(densR_B * g)(x) = (Σ_{b∈B} g(x-b))/|B|`. -/
theorem convR_dens_eq263 {B : Finset G} (hB : B.Nonempty) (g : G → ℝ) (x : G) :
    convR260 (densR259 B) g x = (∑ b ∈ B, g (x - b)) / (B.card : ℝ) := by
  classical
  have hterm : ∀ y : G, densR259 B y * g (x - y)
      = if y ∈ B then ((Fintype.card G : ℝ) / (B.card : ℝ)) * g (x - y) else 0 := by
    intro y
    by_cases hy : y ∈ B <;> simp [densR259, hy]
  unfold convR260 expectReal259
  rw [Finset.sum_congr rfl (fun y _ => hterm y),
    Finset.sum_ite_mem Finset.univ B
      (fun y => ((Fintype.card G : ℝ) / (B.card : ℝ)) * g (x - y)),
    Finset.univ_inter, ← Finset.mul_sum]
  have hBne : (B.card : ℝ) ≠ 0 := cardA_ne259 hB
  have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
  field_simp

/-- The density inner product with a convolution of subset densities is
Sub285's counting convolution average `convAvg262`. -/
theorem innerExp_conv_eq_convAvg263 {S T : Finset G} (hS : S.Nonempty)
    (hT : T.Nonempty) (f : G → ℝ) :
    innerExp259 (convR260 (densR259 S) (densR259 T)) f = convAvg262 S T f := by
  calc innerExp259 (convR260 (densR259 S) (densR259 T)) f
      = (∑ b ∈ S, ∑ c ∈ T, f (b + c)) / ((S.card : ℝ) * (T.card : ℝ)) := by
        exact innerExp_convDens262 hS hT f
    _ = convAvg262 S T f := by
        unfold convAvg262
        congr 1
        exact (Finset.sum_product' S T (fun b c => f (b + c))).symm

/-- **The `⟨B⋆B,g⟩ = ⟨B, B*g⟩` identity** (paper Lem 8.4 proof, first
display), in the bridge form used by stage1: the `B⋆B`-average of `g`
is the `B`-average of the convolution `densR_B * g`. Proof via the
counting forms (`innerExp_starDens259`, `convR_dens_eq263`). -/
theorem innerExp_star_eq_avgOn_conv263 {B : Finset G} (hB : B.Nonempty)
    (g : G → ℝ) :
    innerExp259 (starDens259 B) g
      = avgOn262 B (convR260 (densR259 B) g) := by
  rw [innerExp_starDens259 hB]
  unfold avgOn262
  rw [Finset.sum_congr rfl (fun a _ => convR_dens_eq263 hB g a),
    ← Finset.sum_div, div_div, pow_two]

/-- **θ-pigeonhole for `convAvg262`**: some `θ ∈ S` has slice average
`avgOn_T (fun t => f (θ+t)) ≥ convAvg_S,T f`. -/
theorem exists_slice_ge_convAvg263 {S T : Finset G} (hS : S.Nonempty)
    (hT : T.Nonempty) (f : G → ℝ) :
    ∃ θ ∈ S, convAvg262 S T f ≤ avgOn262 T (fun t => f (θ + t)) := by
  by_contra hcon
  push_neg at hcon
  have hsum := Finset.sum_lt_sum_of_nonempty hS (fun θ hθ => hcon θ hθ)
  have hL : (∑ θ ∈ S, avgOn262 T (fun t => f (θ + t)))
      = (S.card : ℝ) * convAvg262 S T f := by
    unfold avgOn262 convAvg262
    have hprod : (∑ p ∈ S ×ˢ T, f (p.1 + p.2))
        = ∑ θ ∈ S, ∑ t ∈ T, f (θ + t) :=
      Finset.sum_product' S T (fun θ t => f (θ + t))
    rw [← Finset.sum_div, ← hprod]
    have hSne : (S.card : ℝ) ≠ 0 := cardA_ne259 hS
    have hTne : (T.card : ℝ) ≠ 0 := cardA_ne259 hT
    field_simp
  have hR : (∑ _θ ∈ S, convAvg262 S T f) = (S.card : ℝ) * convAvg262 S T f := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hL, hR] at hsum
  exact lt_irrefl _ hsum

/-- **Slice identity** (paper Lem 8.4, "for some fixed `θ`, the translate
`C := -B + θ` satisfies `⟨B_δ * C, g⟩ ≥ …`"): with
`Cθ = {θ - b : b ∈ B0}` and `h = densR_{B0} * g`,
`avgOn_{Bδ} (fun t => h (θ+t)) = ⟨densR_{Bδ} * densR_{Cθ}, g⟩`. -/
theorem avgOn_slice_eq_innerExp_conv263 {B0 Bδ : Finset G} (hB0 : B0.Nonempty)
    (hBδ : Bδ.Nonempty) (θ : G) (g : G → ℝ) :
    avgOn262 Bδ (fun t => convR260 (densR259 B0) g (θ + t))
      = innerExp259 (convR260 (densR259 Bδ)
          (densR259 (B0.image (fun b => θ - b)))) g := by
  classical
  have hCne : (B0.image (fun b => θ - b)).Nonempty := hB0.image _
  have hinj : ∀ b ∈ B0, ∀ b' ∈ B0, θ - b = θ - b' → b = b' := by
    intro b _ b' _ h
    have h2 := congrArg (fun y : G => θ - y) h
    simpa using h2
  have hCcard : ((B0.image (fun b => θ - b)).card : ℝ) = (B0.card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn hinj
  calc avgOn262 Bδ (fun t => convR260 (densR259 B0) g (θ + t))
      = (∑ t ∈ Bδ, ∑ b ∈ B0, g (θ + t - b))
          / ((Bδ.card : ℝ) * (B0.card : ℝ)) := by
        unfold avgOn262
        rw [Finset.sum_congr rfl (fun t _ => convR_dens_eq263 hB0 g (θ + t)),
          ← Finset.sum_div, div_div, mul_comm (B0.card : ℝ) (Bδ.card : ℝ)]
    _ = (∑ t ∈ Bδ, ∑ b ∈ B0, g (t + (θ - b)))
          / ((Bδ.card : ℝ) * (B0.card : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
        have heq : θ + t - b = t + (θ - b) := by abel
        rw [heq]
    _ = (∑ t ∈ Bδ, ∑ c ∈ B0.image (fun b => θ - b), g (t + c))
          / ((Bδ.card : ℝ) * (B0.card : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_image hinj]
    _ = convAvg262 Bδ (B0.image (fun b => θ - b)) g := by
        unfold convAvg262
        rw [hCcard]
        congr 1
        exact (Finset.sum_product' Bδ (B0.image (fun b => θ - b))
          (fun t c => g (t + c))).symm
    _ = innerExp259 (convR260 (densR259 Bδ)
          (densR259 (B0.image (fun b => θ - b)))) g :=
        (innerExp_conv_eq_convAvg263 hBδ hCne g).symm

/-- **Translate-of-`B⋆B` averaging identity** (the form Prop 8.9 needs):
`⟨T_θ(B⋆B), f⟩ = (Σ_{a,b∈B} f((a-b)+θ))/|B|²`, where
`translate261 D θ = fun x => D (x-θ)` (Sub282). With
`θ = 2φ(v)` and `B = {2φ(b)}` this is the paper's
`𝔼_{b,b'} |(φA*φA)(2φ(v)+2φ(b)-2φ(b'))-1|^k` average (paper's
`T_{-2φ(v)}` under the opposite translate sign convention). -/
theorem innerExp_translate_star263 {B : Finset G} (hB : B.Nonempty) (θ : G)
    (f : G → ℝ) :
    innerExp259 (translate261 (starDens259 B) θ) f
      = (∑ a ∈ B, ∑ b ∈ B, f ((a - b) + θ)) / ((B.card : ℝ) ^ 2) := by
  have hshift : innerExp259 (translate261 (starDens259 B) θ) f
      = innerExp259 (starDens259 B) (fun x => f (x + θ)) := by
    unfold innerExp259 expectReal259 translate261
    rw [← Equiv.sum_comp (Equiv.addRight θ)
      (fun x => starDens259 B (x - θ) * f x)]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    show starDens259 B (y + θ - θ) * f (y + θ)
      = starDens259 B y * (fun x => f (x + θ)) y
    simp
  rw [hshift, innerExp_starDens259 hB]

/-! ## §1. Doubled-cube safety for Prop 8.9 (Sub285 Prop 7.17 variant)

Paper Prop 8.9 (lines 2529-2541): with `C_m = ∏[-m_i,m_i] ⊆ ℤ^r`,
`B := {2φ(b) : b ∈ C_m} ⊆ G = ∏ℤ_{N_i}` is 2-safe w.r.t. `φ : U → G`
(and hence w.r.t. `φ : A → G` for `A ⊆ U`), "by Prop 7.17"
(`safe_bohr`). The set `B` is a subset of a translate of the full
interval box `∏([4m_i+1] mod N_i)`, which is safe by Sub285's
`prop717_safe_subset262` under `4m_i+1 ≤ δN_i` (in the paper's
constants `m_i ≈ δ_paper·N_i/3` and `U` has lower bound
`2δ_paper·N_i`, so `4m_i+1 ≤ δ_{285}N_i` with `δ_{285} = 2δ_paper`).
Safety is preserved under translating and shrinking `B`. -/

section DoubledCube

variable {r : ℕ} {N : Fin r → ℕ} {m : Fin r → ℕ}

/-- The centered cube `C_m = ∏ᵢ[-mᵢ,mᵢ] ⊆ ℤʳ` (paper Prop 8.9). -/
noncomputable def cubeBox263 (m : Fin r → ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (-(m i : ℤ)) (m i : ℤ))

theorem mem_cubeBox263 {x : Fin r → ℤ} :
    x ∈ cubeBox263 m ↔ ∀ i, -(m i : ℤ) ≤ x i ∧ x i ≤ (m i : ℤ) := by
  simp [cubeBox263, Fintype.mem_piFinset, Finset.mem_Icc]

/-- **Paper's set `B = {2φ(b) : b ∈ C_m}`** of Prop 8.9, where
`φ = modMap262 N` is Sub285's natural embedding. -/
noncomputable def doubledCube263 (N m : Fin r → ℕ) : Finset (∀ i, ZMod (N i)) :=
  (cubeBox263 m).image (fun b => modMap262 N (fun i => 2 * b i))

/-- The shift `-s` with `s i = (2mᵢ+1) mod Nᵢ` sending the full interval
box `∏[1,4mᵢ+1]` onto a box containing {2φ(b)}. -/
noncomputable def shift263 (N m : Fin r → ℕ) : ∀ i, ZMod (N i) :=
  fun i => ((2 * (m i : ℤ) + 1 : ℤ) : ZMod (N i))

/-- Inclusion: the doubled cube is contained in a translate of Sub285's
full interval box `coordBox262 (4m+1) N`. -/
theorem doubledCube_subset_coordBox_translate263 :
    doubledCube263 N m ⊆
      (coordBox262 (fun i => 4 * m i + 1) N).image
        (fun c => c + (-(shift263 N m))) := by
  classical
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_cubeBox263] at hb
  refine Finset.mem_image.mpr
    ⟨fun i => ((2 * b i + 2 * (m i : ℤ) + 1 : ℤ) : ZMod (N i)), ?_, ?_⟩
  · rw [mem_coordBox262]
    intro i
    refine Finset.mem_image.mpr
      ⟨2 * b i + 2 * (m i : ℤ) + 1, ?_, rfl⟩
    rw [Finset.mem_Icc]
    have hcast : ((4 * m i + 1 : ℕ) : ℤ) = 4 * (m i : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    constructor <;> have h := hb i <;> omega
  · funext i
    simp only [Pi.add_apply, Pi.neg_apply, shift263, modMap262]
    push_cast
    ring

/-- Safety (`IsTSafe262`) is preserved under translating `B`. -/
theorem isTSafe_translate263 {H K' : Type*} [AddCommGroup H] [AddCommGroup K']
    [DecidableEq H] [DecidableEq K'] {t : ℕ} {A : Finset H} {φ : H → K'}
    {B : Finset K'} (h : IsTSafe262 t A φ B) (u : K') :
    IsTSafe262 t A φ (B.image (fun b => b + u)) := by
  intro θ
  have hfilter : A.filter (fun a => φ a - θ ∈ B.image (fun b => b + u))
      = A.filter (fun a => φ a - (θ + u) ∈ B) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ha, b, hb, heq⟩
      refine ⟨ha, ?_⟩
      have heq2 : φ a - (θ + u) = b := by
        have h1 : φ a - (θ + u) = (φ a - θ) - u := by abel
        rw [h1, ← heq]
        abel
      rw [heq2]
      exact hb
    · rintro ⟨ha, hb⟩
      refine ⟨ha, φ a - (θ + u), hb, ?_⟩
      abel
  rw [hfilter]
  exact h (θ + u)

/-- Safety (`IsTSafe262`) is monotone in shrinking `B`. -/
theorem isTSafe_of_subsetB263 {H K' : Type*} [AddCommGroup H] [AddCommGroup K']
    [DecidableEq H] [DecidableEq K'] {t : ℕ} {A : Finset H} {φ : H → K'}
    {B B' : Finset K'} (h : IsTSafe262 t A φ B) (hB : B' ⊆ B) :
    IsTSafe262 t A φ B' := by
  intro θ
  apply (h θ).restrict262
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hB hx.2⟩

/-- At `t = 2`, Sub285's `IsFreimanHom262` and Sub288's
`Freiman2HomG262` coincide. -/
theorem isFreimanHom2_iff_freiman2G263 {H K' : Type*}
    [AddCommGroup H] [AddCommGroup K'] {A : Finset H} {φ : H → K'} :
    IsFreimanHom262 2 A φ ↔ Freiman2HomG262 A φ := by
  constructor
  · intro h x hx y hy u hu v hv hsum
    have h' := h ![x, y] ![u, v]
      (by intro j; fin_cases j <;> simp [hx, hy])
      (by intro j; fin_cases j <;> simp [hu, hv])
      (by simp [Fin.sum_univ_two, hsum])
    simpa [Fin.sum_univ_two] using h'
  · intro h X Y hX hY hsum
    have h' := h (X 0) (hX 0) (X 1) (hX 1) (Y 0) (hY 0) (Y 1) (hY 1)
      (by simpa [Fin.sum_univ_two] using hsum)
    simpa [Fin.sum_univ_two] using h'

/-- Sub285's `IsTSafe262` at `t = 2` implies Sub288's `IsSafe262`
(the form consumed by `prop89_then_lemma84_pullback262`). -/
theorem isSafe_of_isTSafe2_263 {H K' : Type*} [AddCommGroup H] [AddCommGroup K']
    [DecidableEq H] [DecidableEq K']
    {A : Finset H} {φ : H → K'} {B : Finset K'}
    (h : IsTSafe262 2 A φ B) : IsSafe262 A φ B := by
  intro θ
  have hfilter : A.filter (fun x => φ x ∈ B.image (fun b => b + θ))
      = A.filter (fun a => φ a - θ ∈ B) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ha, b, hb, heq⟩
      refine ⟨ha, ?_⟩
      have heq2 : φ a - θ = b := by
        rw [← heq]
        abel
      rw [heq2]
      exact hb
    · rintro ⟨ha, hb⟩
      refine ⟨ha, φ a - θ, hb, ?_⟩
      abel
  rw [hfilter]
  exact isFreimanHom2_iff_freiman2G263.mp (h θ)

/-- **Doubled-cube safety (paper Prop 8.9, `B` is 2-safe)**: under
`4mᵢ+1 ≤ δNᵢ`, `δ ≤ 1/2` and `A ⊆ upperBox262 δ N` (paper: `A ⊆ U`),
the set `B = {2φ(b) : b ∈ C_m}` is 2-safe w.r.t. `φ : A → G`. -/
theorem doubledCube_safe263 (hN : ∀ i, 0 < N i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hm : ∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ))
    {A : Finset (Fin r → ℤ)} (hA : A ⊆ upperBox262 δ N) :
    IsTSafe262 2 A (modMap262 N) (doubledCube263 N m) := by
  have hfull : IsTSafe262 2 A (modMap262 N)
      (coordBox262 (fun i => 4 * m i + 1) N) :=
    prop717_safe_subset262 hN hδ0 hδle
      (by simp only [Nat.cast_ofNat]; linarith) hm hA
  exact isTSafe_of_subsetB263
    (isTSafe_translate263 hfull (-(shift263 N m)))
    doubledCube_subset_coordBox_translate263

/-- Doubled-cube safety in Sub288's `IsSafe262` form (the hypothesis
`hsafe` of `prop89_then_lemma84_pullback262`). -/
theorem doubledCube_isSafe288263 (hN : ∀ i, 0 < N i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hm : ∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ))
    {A : Finset (Fin r → ℤ)} (hA : A ⊆ upperBox262 δ N) :
    IsSafe262 A (modMap262 N) (doubledCube263 N m) :=
  isSafe_of_isTSafe2_263 (doubledCube_safe263 hN hδ0 hδle hm hA)

end DoubledCube

/-! ## §2. Stage1 discharge (Cor 7.10 smoothing)

Paper Lem 8.4 proof (lines 2399-2406): from
`⟨B⋆B, |A⋆A|^k⟩ = ⟨B, B*(A⋆A)^k⟩ ≥ (1+ε₀)^k`, Cor 7.10 smoothing
gives `⟨B_{1+δ}*B_δ, B*(A⋆A)^k⟩ ≳ (1+ε₀)^k`, hence
`⟨B_{1+δ}*B_δ, B*(A⋆A)^k⟩^{1/k} ≥ 1+ε₀/2`, and some translate
`C = -B+θ` (here `{θ-b : b ∈ B}`) satisfies
`⟨B_δ*C, (A⋆A)^k⟩^{1/k} ≥ 1+ε₀/2` — Sub288's stage1 package with
`Bδ := B_δ = Bohr(Γ,δρ)`. The loss factor is parametrized by `loss`:
KM form `loss = 12δr` (`cor710_counting262`, hypothesis `hsize`) or
in-tree form `loss = 100δr` (`cor710_of_isRegular262`). Both give the
`1+ε₀/2` conclusion after shrinking `δ` (`δ = ε₀/(400r)` in-tree),
since `(1-loss)(1+ε₀)^k ≥ (1+ε₀/2)^k` whenever `loss ≤ ε₀/4`
(`pow_gap263`). -/

/-- Power step: `(1+ε₀/2)^k ≤ (1-loss)(1+ε₀)^k` when `loss ≤ ε₀/4`,
`ε₀ ∈ [0,1]`, `k ≥ 1` (via `((1+ε₀/2)/(1+ε₀))^k ≤ (1+ε₀/2)/(1+ε₀)
≤ 1-ε₀/4`). -/
theorem pow_gap263 {ε0 loss : ℝ} {k : ℕ} (hε0 : 0 ≤ ε0) (hε1 : ε0 ≤ 1)
    (hk : 1 ≤ k) (hloss0 : 0 ≤ loss) (hloss : loss ≤ ε0 / 4) :
    (1 + ε0 / 2) ^ k ≤ (1 - loss) * (1 + ε0) ^ k := by
  have hq0 : 0 ≤ (1 + ε0 / 2) / (1 + ε0) :=
    div_nonneg (by linarith) (by linarith)
  have hq1 : (1 + ε0 / 2) / (1 + ε0) ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < 1 + ε0)]
    linarith
  have hqle : (1 + ε0 / 2) / (1 + ε0) ≤ 1 - ε0 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε0)]
    nlinarith [mul_nonneg hε0 (show (0 : ℝ) ≤ 1 - ε0 by linarith)]
  have hpowq : ((1 + ε0 / 2) / (1 + ε0)) ^ k ≤ 1 - ε0 / 4 := by
    have h := pow_le_pow_of_le_one hq0 hq1 hk
    rw [pow_one] at h
    exact le_trans h hqle
  have hfact : (0 : ℝ) ≤ (1 + ε0) ^ k := by positivity
  have h1 : ((1 + ε0 / 2) / (1 + ε0)) ^ k * (1 + ε0) ^ k
      ≤ (1 - ε0 / 4) * (1 + ε0) ^ k :=
    mul_le_mul_of_nonneg_right hpowq hfact
  have heq : ((1 + ε0 / 2) / (1 + ε0)) ^ k * (1 + ε0) ^ k
      = (1 + ε0 / 2) ^ k := by
    rw [div_pow]
    have hne : ((1 + ε0) ^ k : ℝ) ≠ 0 :=
      pow_ne_zero k (by linarith : (1 + ε0 : ℝ) ≠ 0)
    field_simp
  have h2 : (1 - ε0 / 4) * (1 + ε0) ^ k ≤ (1 - loss) * (1 + ε0) ^ k :=
    mul_le_mul_of_nonneg_right (by linarith) hfact
  rw [heq] at h1
  exact le_trans h1 h2

/-- **Stage1, parametrized by the smoothing loss**: given any loss
`loss ∈ [0,1]` with the smoothing inequality at dilate `η` and
`(1+ε₀/2)^k ≤ (1-loss)(1+ε₀)^k`, from
`‖A⋆A‖_{k,⟨star⟩B} ≥ 1+ε₀` for `B = Bohr(Γ,ρ)` one gets
`θ ∈ B_{1+η}` with `‖A⋆A‖_{k, B_η * Cθ} ≥ 1+ε₀/2`,
`Cθ = {θ-b : b ∈ B}` (paper's `-B+θ`). -/
theorem stage1_package_of_smoothing263 {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ η loss ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hk : 1 ≤ k) (hε0 : 0 ≤ ε0)
    (hloss0 : 0 ≤ loss) (hloss1 : loss ≤ 1)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k)
    (hsmooth : ∀ f : G → ℝ, (∀ x, 0 ≤ f x) →
      (1 - loss) * avgOn262 (bohrSet Γ ρ) f
        ≤ convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f)
    (hpow : (1 + ε0 / 2) ^ k ≤ (1 - loss) * (1 + ε0) ^ k) :
    ∃ θ ∈ bohrSet Γ ((1 + η) * ρ),
      1 + ε0 / 2 ≤ knormLoc261
        (convR260 (densR259 (bohrSet Γ (η * ρ)))
          (densR259 ((bohrSet Γ ρ).image (fun b => θ - b))))
        (starDens259 A) k := by
  classical
  have hB0ne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hBδne : (bohrSet Γ (η * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg hη hρ)⟩
  have hB1ne : (bohrSet Γ ((1 + η) * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg (by linarith) hρ)⟩
  -- `g = |A⋆A|^k ≥ 0`, `h = densR_B * g ≥ 0`.
  have hgnn : ∀ x, 0 ≤ |starDens259 A x| ^ k :=
    fun x => pow_nonneg (abs_nonneg _) _
  have hhnn : ∀ x, 0 ≤ convR260 (densR259 (bohrSet Γ ρ))
      (fun x => |starDens259 A x| ^ k) x := by
    intro x
    rw [convR_dens_eq263 hB0ne]
    exact div_nonneg (Finset.sum_nonneg fun b _ => hgnn _) (by positivity)
  -- Initial norm in power form: `(1+ε₀)^k ≤ ⟨B⋆B, g⟩`.
  have hinner_ge : (1 + ε0) ^ k
      ≤ innerExp259 (starDens259 (bohrSet Γ ρ))
          (fun x => |starDens259 A x| ^ k) := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + ε0) hnorm k
    rw [knormLoc261_pow (fun x => starDens259_nonneg hB0ne x)
      (starDens259 A) k (by omega)] at h
    exact h
  -- Smoothing chain: `(1+ε₀/2)^k ≤ convAvg_{B_{1+η},B_η} h`.
  have hconv_ge : (1 + ε0 / 2) ^ k
      ≤ convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ))
          (convR260 (densR259 (bohrSet Γ ρ))
            (fun x => |starDens259 A x| ^ k)) := by
    calc (1 + ε0 / 2) ^ k ≤ (1 - loss) * (1 + ε0) ^ k := hpow
      _ ≤ (1 - loss) * avgOn262 (bohrSet Γ ρ)
            (convR260 (densR259 (bohrSet Γ ρ))
              (fun x => |starDens259 A x| ^ k)) := by
          rw [← innerExp_star_eq_avgOn_conv263 hB0ne]
          exact mul_le_mul_of_nonneg_left hinner_ge (by linarith)
      _ ≤ convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ))
            (convR260 (densR259 (bohrSet Γ ρ))
              (fun x => |starDens259 A x| ^ k)) :=
          hsmooth _ hhnn
  obtain ⟨θ, hθmem, hθslice⟩ :=
    exists_slice_ge_convAvg263 hB1ne hBδne
      (convR260 (densR259 (bohrSet Γ ρ)) (fun x => |starDens259 A x| ^ k))
  have hCne : ((bohrSet Γ ρ).image (fun b => θ - b)).Nonempty :=
    hB0ne.image _
  have hWnn : ∀ x, 0 ≤ convR260 (densR259 (bohrSet Γ (η * ρ)))
      (densR259 ((bohrSet Γ ρ).image (fun b => θ - b))) x :=
    fun x => convDens262_nonneg hBδne hCne x
  have hslice_eq := avgOn_slice_eq_innerExp_conv263 hB0ne hBδne θ
    (fun x => |starDens259 A x| ^ k)
  have hpowθ : (1 + ε0 / 2) ^ k
      ≤ (knormLoc261 (convR260 (densR259 (bohrSet Γ (η * ρ)))
          (densR259 ((bohrSet Γ ρ).image (fun b => θ - b))))
          (starDens259 A) k) ^ k := by
    rw [knormLoc261_pow hWnn (starDens259 A) k (by omega)]
    exact le_trans hconv_ge (le_trans hθslice (le_of_eq hslice_eq))
  refine ⟨θ, hθmem, ?_⟩
  exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0)
    (knormLoc261_nonneg hWnn (starDens259 A) k) hpowθ

/-- **Stage1, KM constants (`12r`)**: from Sub285's
`cor710_counting262` under the KM-form size hypothesis `hsize`
`|B_{1+η}| ≤ (1+12ηr)|B|` (KM Def 7.5 regularity of the base Bohr set;
not implied by in-tree `IsRegularBohr`, which has constant `100r`)
and `12ηr ≤ ε₀/4`. -/
theorem stage1_package_km263 {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ η ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hk : 1 ≤ k)
    (hε0 : 0 ≤ ε0) (hε1 : ε0 ≤ 1)
    (hsize : ((bohrSet Γ ((1 + η) * ρ)).card : ℝ)
      ≤ (1 + 12 * η * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ))
    (hloss12 : 12 * η * (Γ.card : ℝ) ≤ ε0 / 4)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k) :
    ∃ θ ∈ bohrSet Γ ((1 + η) * ρ),
      1 + ε0 / 2 ≤ knormLoc261
        (convR260 (densR259 (bohrSet Γ (η * ρ)))
          (densR259 ((bohrSet Γ ρ).image (fun b => θ - b))))
        (starDens259 A) k := by
  have hloss0 : (0 : ℝ) ≤ 12 * η * (Γ.card : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hη) (Nat.cast_nonneg _)
  refine stage1_package_of_smoothing263 hA hρ hη hk hε0 hloss0
    (by linarith) hnorm ?_ ?_
  · intro f hf
    exact cor710_counting262 hρ hη hloss0 hsize hf
  · exact pow_gap263 hε0 hε1 hk hloss0 hloss12

/-- **Stage1 discharge (Sub288 stage1 package, in-tree constants)**:
from `IsRegularBohr Γ ρ` (in-tree regularity, constant `100·#Γ`),
rank `#Γ ≥ 1`, `ε₀ ∈ (0,1]`, `k ≥ 1` and
`‖A⋆A‖_{k,B⋆B} ≥ 1+ε₀`, Sub285's `cor710_of_isRegular262` at
`η = ε₀/(400·#Γ)` (loss `100ηr = ε₀/4`, admissible since
`η ≤ 1/(100r)` as `ε₀ ≤ 4`) yields Sub288's stage1 existential with
`Bδ = Bohr(Γ,ηρ)`, `C = {θ-b}`. Note the paper's `δ₀ = ε₀/(100r)`
with the in-tree `100r` constant would give loss `ε₀` (too big for
the `1+ε₀/2` target at `k=1`); the factor-4 shrink above fixes it. -/
theorem stage1_of_isRegular263 {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k) :
    ∃ Bδ C : Finset G, Bδ.Nonempty ∧ C.Nonempty
      ∧ 1 + ε0 / 2 ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C))
          (starDens259 A) k := by
  classical
  set r : ℝ := (Γ.card : ℝ) with hrdef
  have hrpos : (0 : ℝ) < r := by
    rw [hrdef]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hΓ)
  set η : ℝ := ε0 / (400 * r) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]
    exact div_pos hε0 (mul_pos (by norm_num) hrpos)
  have hηle : η ≤ 1 / (100 * r) := by
    have heq : (1 : ℝ) / (100 * r) = 4 / (400 * r) := by
      field_simp
      ring
    rw [hηdef, heq]
    have hpos400 : (0 : ℝ) < 400 * r := mul_pos (by norm_num) hrpos
    rw [div_le_div_iff_of_pos_right hpos400]
    linarith
  have hloss_eq : 100 * η * r = ε0 / 4 := by
    rw [hηdef]
    field_simp
    ring
  have hB0ne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  obtain ⟨θ, _hθmem, hnormθ⟩ :=
    stage1_package_of_smoothing263 hA hρ hηpos.le hk hε0.le
      (by rw [hloss_eq]; linarith) (by rw [hloss_eq]; linarith)
      hnorm
      (fun f hf => cor710_of_isRegular262 hρ hηpos hηle hreg hf)
      (pow_gap263 hε0.le hε1 hk (by rw [hloss_eq]; linarith)
        (by rw [hloss_eq]))
  exact ⟨bohrSet Γ (η * ρ), (bohrSet Γ ρ).image (fun b => θ - b),
    ⟨0, zero_mem_bohrSet (mul_nonneg hηpos.le hρ)⟩, hB0ne.image _, hnormθ⟩

/-! ## §3. Stage2 discharge (Cor 4.13 into Sub288's stage2)

Sub288 stage2 (verbatim):
```
∀ {Bδ C}, Bδ.Nonempty → C.Nonempty
  → 1 + 2*(ε0/4) ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C)) (starDens259 A) k
  → ∃ X Y, X ⊆ C ∧ Y ⊆ Bδ ∧ X.Nonempty ∧ Y.Nonempty
      ∧ innerExp259 (convR260 (densR259 X) (densR259 Y)) (subInd262 A (ε0/4)) ≤ (ε0/4)/8
```
Sub284 `cor413_local_witness262` gives `B' ⊆ Bδ`, `C' ⊆ C` with
`⟨B'*C', f⟩ ≤ 2·((1+ε)/(1+2ε))^{k'} ≤ 2·(2^{-ε/2})^{k'}` at
`ε = ε₀/4`, for any `k' ≥ k`. Taking `X = C'`, `Y = B'` (convolution
commutes) and `k'` large (needs `ε₀ > 0`) gives `≤ ε₀/32 = (ε₀/4)/8`.
The hypothesis `|A| = 2^{-d}|G|` of Cor 4.13 is discharged by
`d = log₂(|G|/|A|)`. Nonemptiness of `B',C'` follows from the positive
size ratios in Cor 4.13's conclusion. -/

theorem exists_two_rpow_neg_eq263 {A : Finset G} (hA : A.Nonempty) :
    ∃ d : ℝ, (A.card : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) := by
  refine ⟨Real.logb 2 ((Fintype.card G : ℝ) / (A.card : ℝ)), ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) / (A.card : ℝ) :=
    div_pos cardG_posR259 (cardA_posR259 hA)
  have h2 : (2 : ℝ) ^ (Real.logb 2 ((Fintype.card G : ℝ) / (A.card : ℝ)))
      = (Fintype.card G : ℝ) / (A.card : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), h2]
  have hAne : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
  have hGne : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259 (G := G)
  field_simp

theorem nonempty_of_ratio_pos263 {B' B : Finset G} (hB : B.Nonempty)
    (hpos : (0 : ℝ) < (B'.card : ℝ) / (B.card : ℝ)) : B'.Nonempty := by
  have h := mul_pos hpos (cardA_posR259 hB)
  rw [div_mul_cancel₀ _ (cardA_ne259 hB)] at h
  exact Finset.card_pos.mp (by exact_mod_cast h)

/-- **Stage2 discharge**: Sub284 Cor 4.13 instantiated into Sub288's
stage2 signature. Requires `ε₀ > 0` (to choose `k'` with
`2·(2^{-ε₀/8})^{k'} ≤ ε₀/32`; at `ε₀ = 0` the required bound `≤ 0`
is not supplied by Cor 4.13). -/
theorem stage2_of_cor413263 {A : Finset G} (hA : A.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {ε0 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) :
    ∀ {Bδ C : Finset G}, Bδ.Nonempty → C.Nonempty
      → 1 + 2 * (ε0 / 4) ≤ knormLoc261
          (convR260 (densR259 Bδ) (densR259 C)) (starDens259 A) k
      → ∃ X Y : Finset G, X ⊆ C ∧ Y ⊆ Bδ ∧ X.Nonempty ∧ Y.Nonempty
          ∧ innerExp259 (convR260 (densR259 X) (densR259 Y))
              (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8 := by
  intro Bδ C hBδ hC hnormstage
  obtain ⟨d, hd⟩ := exists_two_rpow_neg_eq263 hA
  set ε : ℝ := ε0 / 4 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  have hεle1 : ε ≤ 1 := by rw [hεdef]; linarith
  -- Choose `k' ≥ k` with `2 * (2^{-ε/2})^{k'} ≤ ε/8`.
  set a : ℝ := (2 : ℝ) ^ (-(ε / 2)) with hadef
  have ha0 : 0 ≤ a := by
    rw [hadef]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha1 : a < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have heq : a = ((2 : ℝ) ^ (ε / 2))⁻¹ := by
      rw [hadef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 16 by linarith) ha1
  set k' : ℕ := max k n with hk'def
  have hk'ge : k ≤ k' := le_max_left _ _
  have hnge : n ≤ k' := le_max_right _ _
  have hapow : a ^ k' ≤ a ^ n := pow_le_pow_of_le_one ha0 ha1.le hnge
  have hbound : 2 * a ^ k' ≤ ε / 8 := by linarith [hn, hapow]
  obtain ⟨B', C', hB'sub, hC'sub, _hw1, hw2, _hsizeprod, hsizeB, hsizeC⟩ :=
    cor413_local_witness262 hA hBδ hC hk hk'ge hεpos.le hεle1 hd
      (by exact hnormstage)
  have hsizepos : (0 : ℝ) < (1 / 2) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hB'ne : B'.Nonempty :=
    nonempty_of_ratio_pos263 hBδ (lt_of_lt_of_le hsizepos hsizeB)
  have hC'ne : C'.Nonempty :=
    nonempty_of_ratio_pos263 hC (lt_of_lt_of_le hsizepos hsizeC)
  refine ⟨C', B', hC'sub, hB'sub, hC'ne, hB'ne, ?_⟩
  calc innerExp259 (convR260 (densR259 C') (densR259 B'))
        (subInd262 A (ε0 / 4))
      = innerExp259 (convDens262 B' C') (sublevelInd262 A ε) := by
        rw [subInd_eq_sublevel263]
        congr 1
        funext x
        exact convR260_comm263 _ _ x
    _ ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k') := hw2
    _ ≤ ε / 8 := hbound
    _ = (ε0 / 4) / 8 := by rw [hεdef]

/-! ## §4. Assembly: stage1 ∧ stage2, and Lem 8.4 modulo stage3 -/

/-- **Stage1 ∧ stage2 discharged from in-tree inputs**: for a regular
Bohr set `B = Bohr(Γ,ρ)` of rank `#Γ ≥ 1`, `ε₀ ∈ (0,1]`, `k ≥ 1`,
`‖A⋆A‖_{k,B⋆B} ≥ 1+ε₀`, the conjunction of Sub288's stage1 and
stage2 hypotheses (verbatim signatures) holds. -/
theorem stage1_and_stage2_of_isRegular263 {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k) :
    (∃ Bδ C : Finset G, Bδ.Nonempty ∧ C.Nonempty
      ∧ 1 + ε0 / 2 ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C))
          (starDens259 A) k)
    ∧ (∀ {Bδ C : Finset G}, Bδ.Nonempty → C.Nonempty
        → 1 + 2 * (ε0 / 4) ≤ knormLoc261
            (convR260 (densR259 Bδ) (densR259 C)) (starDens259 A) k
        → ∃ X Y : Finset G, X ⊆ C ∧ Y ⊆ Bδ ∧ X.Nonempty ∧ Y.Nonempty
            ∧ innerExp259 (convR260 (densR259 X) (densR259 Y))
                (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8) :=
  ⟨stage1_of_isRegular263 hA hρ hΓ hε0 hε1 hk hreg hnorm,
   stage2_of_cor413263 hA hk hε0 hε1⟩

/-- **Lem 8.4 modulo stage3 only**: the conclusion of
`Sub288Km8.lemma84_of_inputs262` from the in-tree inputs above plus
Sub288's stage3 input (verbatim: Lem 8.5 Schoen--Sisask invariance +
Prop 7.7 large progression in a Bohr set, packaged as `hstage3`). -/
theorem lemma84_of_stage12_263 {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k)
    {rbound sbound : ℝ}
    (hstage3 : ∀ {X Y : Finset G}, X.Nonempty → Y.Nonempty
      → innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8
      → ∃ P : Finset G, ∃ r' : ℕ, ∃ θ' : G, IsProperProg262 P r'
          ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
          ∧ sbound ≤ (P.card : ℝ)
          ∧ ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t)
              ∧ P'.Nonempty
              ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4))
                  ≤ (ε0 / 4) / 4) :
    ∃ P : Finset G, ∃ r' : ℕ, ∃ θ : G, IsProperProg262 P r'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + ε0 / 8) * ((A.card : ℝ) / (Fintype.card G : ℝ))
          ≤ ((A ∩ P).card : ℝ) / (P.card : ℝ) := by
  obtain ⟨hstage1, hstage2⟩ :=
    stage1_and_stage2_of_isRegular263 hA hρ hΓ hε0 hε1 hk hreg hnorm
  exact lemma84_of_inputs262 hA ⟨0, zero_mem_bohrSet hρ⟩ hε0.le hε1
    hstage1 hstage2 hstage3

/-- **Prop 8.9 chain modulo stage3 only** (specialization `ε₀ = 1/4`
of the above, through `Sub288Km8.prop89_then_lemma84_pullback262`):
given the Prop 8.9 norm output `‖A⋆A‖_{k,B⋆B} ≥ 1+1/4` for the
regular Bohr set `B`, safety `hsafe : IsSafe262 A0 φ B` and additivity
of `φ`, stages 1+2 are discharged in-tree; the only remaining input
is stage3 (`hstage3` below, verbatim from Sub288) — plus, upstream,
the derivation of the norm output itself from niceness (3)+(4)
(the `B⋆B`-averaging bound; see report) and the identification of
the doubled cube with a Bohr set (Ex 7.3), neither of which is in
tree. `doubledCube_isSafe288263` above supplies `hsafe` for the
doubled-cube set itself. -/
theorem prop89_then_lemma84_of_stage12_263
    {H K : Type*} [AddCommGroup H] [AddCommGroup K]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    {A0 : Finset H} {φ : H → K}
    {Γ : Finset (AddChar K ℂ)} {ρ : ℝ} {A2 : Finset K} {k : ℕ}
    (hA2 : A2.Nonempty) (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hsafe : IsSafe262 A0 φ (bohrSet Γ ρ))
    (hφadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hnorm : 1 + (1 / 4 : ℝ) ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A2) k)
    {rbound sbound : ℝ}
    (hstage3 : ∀ {X Y : Finset K}, X.Nonempty → Y.Nonempty
      → innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 ((1 / 4 : ℝ) / 4)) ≤ ((1 / 4 : ℝ) / 4) / 8
      → ∃ P : Finset K, ∃ r' : ℕ, ∃ θ' : K, IsProperProg262 P r'
          ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
          ∧ sbound ≤ (P.card : ℝ)
          ∧ ∃ P' : Finset K, ∃ t : K, P' = P.image (fun p => p + t)
              ∧ P'.Nonempty
              ∧ innerExp259 (densR259 P') (subInd262 A2 ((1 / 4 : ℝ) / 4))
                  ≤ ((1 / 4 : ℝ) / 4) / 4) :
    ∃ P : Finset K, ∃ r' : ℕ, ∃ θ : K, IsProperProg262 P r'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + 1 / 32) * ((A2.card : ℝ) / (Fintype.card K : ℝ))
          ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ)
      ∧ Freiman2HomG262 (A0.filter (fun x => φ x ∈ P)) φ
      ∧ ∀ z ∈ A0.filter (fun x => φ x ∈ P),
          rPlus262 ((A0.filter (fun x => φ x ∈ P)).image φ) (φ z + φ z)
            = rPlus262 (A0.filter (fun x => φ x ∈ P)) (z + z) := by
  obtain ⟨hstage1, hstage2⟩ :=
    stage1_and_stage2_of_isRegular263 (G := K) hA2 hρ hΓ
      (by norm_num) (by norm_num) hk hreg hnorm
  exact prop89_then_lemma84_pullback262 hA2 ⟨0, zero_mem_bohrSet hρ⟩
    hsafe hφadd hstage1 hstage2 hstage3

end Erdos787Analytic.Sub291Km89Stage

#print axioms Erdos787Analytic.Sub291Km89Stage.convR260_comm263
#print axioms Erdos787Analytic.Sub291Km89Stage.avgOn_eq_innerExp263
#print axioms Erdos787Analytic.Sub291Km89Stage.innerExp_star_eq_avgOn_conv263
#print axioms Erdos787Analytic.Sub291Km89Stage.exists_slice_ge_convAvg263
#print axioms Erdos787Analytic.Sub291Km89Stage.avgOn_slice_eq_innerExp_conv263
#print axioms Erdos787Analytic.Sub291Km89Stage.innerExp_translate_star263
#print axioms Erdos787Analytic.Sub291Km89Stage.doubledCube_subset_coordBox_translate263
#print axioms Erdos787Analytic.Sub291Km89Stage.doubledCube_safe263
#print axioms Erdos787Analytic.Sub291Km89Stage.doubledCube_isSafe288263
#print axioms Erdos787Analytic.Sub291Km89Stage.pow_gap263
#print axioms Erdos787Analytic.Sub291Km89Stage.stage1_package_of_smoothing263
#print axioms Erdos787Analytic.Sub291Km89Stage.stage1_package_km263
#print axioms Erdos787Analytic.Sub291Km89Stage.stage1_of_isRegular263
#print axioms Erdos787Analytic.Sub291Km89Stage.stage2_of_cor413263
#print axioms Erdos787Analytic.Sub291Km89Stage.stage1_and_stage2_of_isRegular263
#print axioms Erdos787Analytic.Sub291Km89Stage.lemma84_of_stage12_263
#print axioms Erdos787Analytic.Sub291Km89Stage.prop89_then_lemma84_of_stage12_263
