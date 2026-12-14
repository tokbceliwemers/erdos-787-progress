import Erdos787Analytic.Sub424Kernel
import Erdos787Analytic.Sub422InsideHunt
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub216L2Pair
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub226CosetClique
import Erdos787Analytic.Sub287Km85
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.BohrSets

/-!
# Sub425 (scratch): `Inside424` — ann⊆Bohr (true), conditional discharge from an
# explicit uniform coset-density/`L∞` hypothesis, and why in-tree sampling does
# NOT supply that hypothesis

Scratch only: `C:\Temp\opencode\sub425_inside424.lean`. No edits to `proofs/`.
Verify with `lake env lean C:\Temp\opencode\sub425_inside424.lean` from
`proofs\analytic` (retry once). No `lake build`, no `sorry`.

## Reading of the in-tree scalings (verbatim, §1 below)

* `Inside424 kf` (Sub424Kernel:347-373): at produced tuples, for the
  `D219`-data (`η,D` with the αη/α/2 outside-`closure(D)` bounds and
  `TailGain217`), for `1 ≤ r < kf`,
  `main0_422 S τ₁ K r - (1/4)·α·τ(r)·#good_r ≤ part216 S τ₁ K r D`,
  `S = X''.image f`, `α = |S|/N`, `τ₁ = tau1Canon S`, `K = 8·exp(363 kf)`.
* `main0_422` (Sub422:187-191): `Σ_{y∈good_r} α·|E_y|`.
* `part216_eq_kernelCount424` (Sub424:301-306, = Sub218
  `part216_eq_weightedTriple218`): for odd `N`,
  `part216 = (|M_D|/N)·weightedTriple218`, and
  `weightedTriple218 = Σ_y Triple_y/|E_y|` with
  `Triple_y = #{t∈2S, a,b∈E_y : a+b-t ∈ ann(M_D)}`
  (`tripleCount218`, Sub218:126-129; `annihilator216`, Sub216:840-842:
  `∀ψ∈M_D, ψx=1`; `M_D = mainSet215 D = {ψ : ψ+ψ∈closure(D)}`, Sub215:922-925).
  The `s∈S` form (`errPart_mainSet_eq_kernel424_s424`, Sub424:240-254) has
  kernel argument `a+b-(s+s)`, `s∈S`, via injectivity of doubling (odd `N`).
* `|ann|·|M_D| = N` (Sub226 `card_ann_mul_card_mainSet225`).

## What is proved here

* §2: `ann(M_D) ⊆ bohrSet Γ ρ` for **every** `Γ ⊆ M_D` and every `ρ ≥ 0`
  (in particular `Γ = Spec_η(μ_S) ⊆ M_D` at D219 data, and `Γ = M_D` itself):
  `bohrSet Γ ρ = {x | ∀γ∈Γ, ‖γx-1‖ ≤ ρ}` (BohrSets:27-28), and `ψx=1` on `M_D`
  for `x∈ann`. This half of the plan is exactly true.
* §3: halving-invariance of `ann` for odd `N`, the `s`-form of the triple
  count as a coset count `|S ∩ coset(u)|`, `2u=a+b`, and the resulting
  **conditional** discharge: if the uniform coset-density lower bound
  `∀h∈ann, ∀x, α - τ(r)/(4N) ≤ (1_S(x+h)).re` (the `L∞` defect hypothesis
  with parameter `δ' = ατ(r)/(4|S|) = τ(r)/(4N)`) holds, then
  `main0 - (1/4)ατ(r)#good_r ≤ Part216` at that level, hence `Inside424 kf`
  from that hypothesis at produced tuples (`inside424_discharge425_of_Linf425`).
  The parameter arithmetic is exact: `δ'·Σ|E_y| ≤ δ'·|S|#good_r`
  (`|E_y|≤|S|`) `= (1/4)ατ(r)#good_r`.
* §4: the true spectrum-`L²` defect on `ann` (Sub287
  `l2sq_translate_sub_le262` at `Γ=M_D`, `ν=0`): for `h∈ann`,
  `𝔼‖τ_h μ_S - μ_S‖² ≤ 4η·Σ_ψ‖μ̂_S ψ‖`, `μ_S = densityOfSubset S`.
  Also the signed outside-`M_D` Fourier bound is the Sub424
  `insideAbsPart424_le_of_norm_le424` (restated §4): if `‖Ŝ(2ψ)‖≤αη` on `Φ`
  then `N²Σ_Φ‖Ŝ‖B ≤ |S|η#good_r` (Parseval `Σ_all B = #good/N`).
* §5: why §3's hypothesis is **not** supplied in-tree: (a)
  `LpSampling267`/`Ss51Output264` (verbatim restatements of Sub317
  `lpSampling267_proved268`/`ss51_unconditional268`) produce a set
  `T ⊆ bohrSet Γ₀ ρ` and a defect for a **convolution**
  `convExp (indFun263 A) (indFun263 L)` (resp. the triple convolution), for
  tuple shifts from `T` — not for `ind215 S`, and not for all of `ann`;
  `ann⊆Bohr` and `T⊆Bohr` do not imply `ann⊆T` (abstract counterexample).
  (b) The uniform density conclusion itself is false in general: if `S` is
  `ann`-periodic (e.g. `S={1,4,7}⊆ZMod 9`, `ann={0,3,6}`, `α=1/3`), the
  translate defect `τ_h 1_S - 1_S` is `0` for `h∈ann` yet coset densities are
  `1,0,0` and `|(1+h)1_S-α|∞ = 2/3 > α/2` (`sub425_numeric.py`). So no
  sampling theorem for `1_S` with defect `≤ατ/(4|S|)` to the constant `α` on
  all of `ann` can hold as stated; a correct input must be about the
  convolution/smoothed object, correlated with the fibres `E_y`.
  (c) Quantitatively, §4 with `L¹(μ_S)≤√(N/α)` gives only relative `L²`
  defect `≤4η√|S|`; `η²≤term219(1)`, `τ≤|S|`, `#good≤|S|` do not imply the
  needed `≤(τ/(4|S|))²` (scalar counterexample at `r=1`, §5).

**Status: `Inside424` is NOT discharged unconditionally here.** What is
discharged is `Inside424` modulo the explicit `L∞` coset-density hypothesis
of §3, plus the true ann⊆Bohr inclusion of §2. The remaining gap is exactly
that hypothesis at D219 data (uniform density is false in general, §5(b);
the correct remaining input must be fibre-correlated, cf. Sub222 numerics:
per-fibre ratio `R_y ≥ 3/4` at tiny `η` on good fibres in computed cases).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub263SignedMain
open Erdos787Analytic.Sub419CoreS
open Erdos787Analytic.Sub422InsideHunt
open Erdos787Analytic.Sub424Kernel
open Erdos787Analytic.Sub226CosetClique
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub299Ss51
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub425Inside424

set_option maxRecDepth 8192

/-! ## §1. Verbatim scalings -/

/-- `main0 = Σ_{good} α|E_y|` (Sub422:187-191), unfolded. -/
theorem main0_422_eq_sum425 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ) :
    main0_422 S τ₁ K r
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
  rfl

/-- `main0 = α · Σ_{good}|E_y|`. -/
theorem main0_422_eq_alpha_mul_sum425 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) :
    main0_422 S τ₁ K r
      = ((S.card : ℝ) / (N : ℝ))
        * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  rw [main0_422_eq_sum425, Finset.mul_sum]

/-- Kernel-count identity (Sub424 `part216_eq_kernelCount424`):
`Part216 = (|M_D|/N)·weightedTriple218` for odd `N`. -/
theorem part216_eq_kernelCount425 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    part216 S τ₁ K r D
      = ((mainSet215 D).card : ℝ) / (N : ℝ) * weightedTriple218 S τ₁ K r D :=
  part216_eq_kernelCount424 hNodd S τ₁ K r D

/-- `|ann(M_D)|·|M_D| = N` (Sub226 `card_ann_mul_card_mainSet225`). -/
theorem card_ann_mul_card_main425 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (annihilator216 D).card * (mainSet215 D).card = N :=
  card_ann_mul_card_mainSet225 D

/-! ## §2. `ann(M_D) ⊆ Bohr(Γ,ρ)` for every `Γ ⊆ M_D`, every `ρ ≥ 0` -/

/-- Membership in the annihilator, unfolded. -/
theorem mem_annihilator216_425 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    {x : ZMod N} :
    x ∈ annihilator216 D ↔ ∀ ψ ∈ mainSet215 D, ψ x = 1 := by
  simp [annihilator216]

/-- **ann ⊆ Bohr(Γ,ρ)**: if `Γ ⊆ M_D` then every `h ∈ ann(M_D)` satisfies
`ψ h = 1` for all `ψ ∈ Γ`, hence `‖ψ h - 1‖ = 0 ≤ ρ`. Holds for the largest
frequency set `Γ = M_D` itself. -/
theorem annihilator216_subset_bohrSet425 {N : ℕ} [NeZero N]
    {D : Finset (AddChar (ZMod N) ℂ)} {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓ : Γ ⊆ mainSet215 D) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    annihilator216 D ⊆ bohrSet Γ ρ := by
  intro x hx
  rw [mem_bohrSet]
  intro ψ hψ
  have hx1 : ψ x = 1 := (mem_annihilator216_425.mp hx) ψ (hΓ hψ)
  rw [hx1]
  simpa using hρ

/-- The density large spectrum at threshold `η` (the filter in Sub219's
`hspan`/`exists_eta_D219`). -/
noncomputable def specEta425 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (η : ℝ) :
    Finset (AddChar (ZMod N) ℂ) :=
  Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ =>
    η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖)

/-- **`Spec_η ⊆ M_D` at D219 data**: if the η-large density spectrum lies in
`closure(D)` (Sub219 `exists_eta_D219` clause `hmem_of_ge`), then it lies in
`M_D = {ψ : ψ+ψ ∈ closure(D)}` (closure is a subgroup). -/
theorem specEta425_subset_mainSet425 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {D : Finset (AddChar (ZMod N) ℂ)} {η : ℝ}
    (hspan : ∀ χ : AddChar (ZMod N) ℂ,
      η ≤ ‖fourierCoeff (densityOfSubset S) χ‖ →
        χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    specEta425 S η ⊆ mainSet215 D := by
  intro ψ hψ
  have hle : η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ :=
    (Finset.mem_filter.mp hψ).2
  have hmem := hspan ψ hle
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, add_mem hmem hmem⟩

/-- **`ann(M_D) ⊆ Bohr(Spec_η, ρ)` for every `ρ ≥ 0`** at D219 data. -/
theorem annihilator216_subset_bohrSpec425 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {D : Finset (AddChar (ZMod N) ℂ)} {η ρ : ℝ}
    (hspan : ∀ χ : AddChar (ZMod N) ℂ,
      η ≤ ‖fourierCoeff (densityOfSubset S) χ‖ →
        χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
    (hρ : 0 ≤ ρ) :
    annihilator216 D ⊆ bohrSet (specEta425 S η) ρ :=
  annihilator216_subset_bohrSet425 (specEta425_subset_mainSet425 hspan) hρ

/-- Strongest form: `ann(M_D) ⊆ Bohr(M_D, ρ)` for every `ρ ≥ 0`. -/
theorem annihilator216_subset_bohrMain425 {N : ℕ} [NeZero N]
    {D : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    annihilator216 D ⊆ bohrSet (mainSet215 D) ρ :=
  annihilator216_subset_bohrSet425 (Finset.Subset.refl _) hρ

/-! ## §3. Halving invariance, coset form of the triple count, conditional discharge -/

/-- **Halving invariance of `ann` for odd `N`**: `z+z ∈ ann(M_D) ⟹ z ∈ ann(M_D)`.
Proof: for `ψ∈M_D`, `ψ(z)² = ψ(z+z) = 1` and `ψ(z)^N = ψ(N•z) = 1`; with
`N = 2k+1` odd, `ψ(z)^N = (ψ(z)²)^k·ψ(z) = ψ(z)`. -/
theorem mem_annihilator216_of_add_self425 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {D : Finset (AddChar (ZMod N) ℂ)} {z : ZMod N}
    (hz : z + z ∈ annihilator216 D) :
    z ∈ annihilator216 D := by
  classical
  obtain ⟨k, hk⟩ := hNodd
  rw [mem_annihilator216_425] at hz ⊢
  intro ψ hψ
  have h2 : ψ (z + z) = 1 := hz ψ hψ
  rw [AddChar.map_add_eq_mul] at h2
  have hsq : (ψ z) ^ 2 = 1 := by rw [pow_two]; exact h2
  have hNz : N • z = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hNpow : (ψ z) ^ N = 1 := by
    have h := (AddChar.map_nsmul_eq_pow ψ N z).symm
    rw [hNz] at h
    simpa using h
  have hodd : (ψ z) ^ N = ψ z := by
    have hNexp : (ψ z) ^ N = (ψ z) ^ (2 * k + 1) :=
      congrArg (fun m : ℕ => (ψ z) ^ m) hk
    rw [hNexp, pow_succ, pow_mul, hsq]
    simp
  rw [hodd] at hNpow
  exact hNpow

/-- Membership in an `ann`-coset, unfolded (Sub226 `cosetfun225`). -/
theorem mem_cosetfun225_iff425 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    {u s : ZMod N} :
    s ∈ cosetfun225 D u ↔ s - u ∈ annihilator216 D := by
  classical
  unfold cosetfun225
  constructor
  · intro hs
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    rwa [add_sub_cancel_left]
  · intro hs
    exact Finset.mem_image.mpr ⟨s - u, hs, by abel⟩

/-- The `s`-form pair count: `#{s∈S : a+b-(s+s) ∈ ann}`. -/
noncomputable def pairCount425 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) (a b : ZMod N) : ℝ :=
  (((S.filter (fun s => a + b - (s + s) ∈ annihilator216 D)).card : ℕ) : ℝ)

/-- **Triple count in `s`-form** (odd `N`): reindex `t∈2S` by `t=s+s`, `s∈S`
(Sub424 `errPart_mainSet_eq_kernel424_s424` counting form). -/
theorem tripleCount218_eq_sum_pairCount425 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    tripleCount218 S T D
      = ∑ a ∈ T, ∑ b ∈ T, pairCount425 S D a b := by
  classical
  have hinj : ∀ x ∈ S, ∀ y ∈ S, (fun z : ZMod N => z + z) x
      = (fun z : ZMod N => z + z) y → x = y :=
    fun x _ y _ hxy => injective_add_self_of_odd hNodd hxy
  have htwo : (∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
        (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0))
      = ∑ s ∈ S, ∑ a ∈ T, ∑ b ∈ T,
          (if a + b - (s + s) ∈ annihilator216 D then (1 : ℝ) else 0) := by
    unfold Sub38ExtensionEnergy.twoS38
    rw [Finset.sum_image hinj]
  have hswap : (∑ s ∈ S, ∑ a ∈ T, ∑ b ∈ T,
        (if a + b - (s + s) ∈ annihilator216 D then (1 : ℝ) else 0))
      = ∑ a ∈ T, ∑ b ∈ T, ∑ s ∈ S,
          (if a + b - (s + s) ∈ annihilator216 D then (1 : ℝ) else 0) := by
    calc (∑ s ∈ S, ∑ a ∈ T, ∑ b ∈ T,
          (if a + b - (s + s) ∈ annihilator216 D then (1 : ℝ) else 0))
        = ∑ a ∈ T, ∑ s ∈ S, ∑ b ∈ T,
            (if a + b - (s + s) ∈ annihilator216 D then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ a ∈ T, ∑ b ∈ T, ∑ s ∈ S,
            (if a + b - (s + s) ∈ annihilator216 D then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
  unfold tripleCount218
  rw [htwo, hswap]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold pairCount425
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **`pairCount` as a coset count**: for `2u = a+b` (odd `N`),
`#{s∈S : a+b-2s∈ann} = |S ∩ (u+ann)|`. Uses halving invariance. -/
theorem pairCount425_eq_cosetCard425 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) {a b u : ZMod N}
    (hu : u + u = a + b) :
    pairCount425 S D a b
      = (((S ∩ cosetfun225 D u).card : ℕ) : ℝ) := by
  classical
  have hfilter : S.filter (fun s => a + b - (s + s) ∈ annihilator216 D)
      = S ∩ cosetfun225 D u := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_inter]
    rw [mem_cosetfun225_iff425]
    constructor
    · rintro ⟨hsS, hsann⟩
      refine ⟨hsS, ?_⟩
      have heq : a + b - (s + s) = (u - s) + (u - s) := by rw [← hu]; abel
      rw [heq] at hsann
      have h1 : u - s ∈ annihilator216 D :=
        mem_annihilator216_of_add_self425 hNodd hsann
      have h2 := neg_mem_ann225 h1
      rwa [neg_sub] at h2
    · rintro ⟨hsS, hsann⟩
      refine ⟨hsS, ?_⟩
      have heq : a + b - (s + s) = (u - s) + (u - s) := by rw [← hu]; abel
      rw [heq]
      have h1 : u - s ∈ annihilator216 D := by
        have h2 := neg_mem_ann225 hsann
        rwa [neg_sub] at h2
      exact add_mem_ann225 h1 h1
  unfold pairCount425
  rw [hfilter]

/-- **Coset count from the `L∞` lower defect**: if
`∀h∈ann, ∀x, α-δ' ≤ (1_S(x+h)).re`, then every ann-coset inside-count is
`≥ |ann|·(α-δ')`. (Averaging `1_S(u+·)` over `h∈ann` gives the density of
`S` in the coset of `u`.) -/
theorem cosetCard_ge_of_Linf425 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) {α δ' : ℝ}
    (hInf : ∀ h ∈ annihilator216 D, ∀ x : ZMod N,
      α - δ' ≤ (ind215 S (x + h)).re)
    (u : ZMod N) :
    ((annihilator216 D).card : ℝ) * (α - δ')
      ≤ (((S ∩ cosetfun225 D u).card : ℕ) : ℝ) := by
  classical
  have hbij : ((annihilator216 D).filter (fun h => u + h ∈ S)).card
      = (S ∩ cosetfun225 D u).card := by
    apply Finset.card_bij (fun h _ => u + h)
    · intro h hh
      rw [Finset.mem_filter] at hh
      exact Finset.mem_inter.mpr ⟨hh.2,
        Finset.mem_image.mpr ⟨h, hh.1, rfl⟩⟩
    · intro x _ y _ hxy
      exact add_left_cancel hxy
    · intro y hy
      rw [Finset.mem_inter] at hy
      obtain ⟨h, hh1, rfl⟩ := Finset.mem_image.mp hy.2
      exact ⟨h, Finset.mem_filter.mpr ⟨hh1, hy.1⟩, rfl⟩
  have hsum_eq : (((S ∩ cosetfun225 D u).card : ℕ) : ℝ)
      = ∑ h ∈ annihilator216 D, (ind215 S (u + h)).re := by
    rw [← hbij, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro h _
    unfold ind215
    split_ifs <;> simp
  rw [hsum_eq]
  calc ((annihilator216 D).card : ℝ) * (α - δ')
      = ∑ _h ∈ annihilator216 D, (α - δ') := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ annihilator216 D, (ind215 S (u + h)).re :=
        Finset.sum_le_sum (fun h hh => hInf h hh u)

/-- **Per-pair count from the `L∞` defect** (odd `N`): choose `u` with
`2u=a+b`; the count is the coset count of `u`. -/
theorem pairCount425_ge_of_Linf425 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) {α δ' : ℝ}
    (hInf : ∀ h ∈ annihilator216 D, ∀ x : ZMod N,
      α - δ' ≤ (ind215 S (x + h)).re)
    (a b : ZMod N) :
    ((annihilator216 D).card : ℝ) * (α - δ') ≤ pairCount425 S D a b := by
  classical
  have hbij : Function.Bijective (fun z : ZMod N => z + z) :=
    (injective_add_self_of_odd hNodd).bijective_of_finite
  obtain ⟨u, hu⟩ := hbij.2 (a + b)
  rw [pairCount425_eq_cosetCard425 hNodd S D hu]
  exact cosetCard_ge_of_Linf425 S D hInf u

/-- **Per-fibre triple lower bound from the `L∞` defect**:
`Triple_y ≥ |E_y|²·|ann|·(α-δ')`. -/
theorem tripleCount218_ge_of_Linf425 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) {α δ' : ℝ}
    (hInf : ∀ h ∈ annihilator216 D, ∀ x : ZMod N,
      α - δ' ≤ (ind215 S (x + h)).re) :
    (T.card : ℝ) ^ 2 * (((annihilator216 D).card : ℝ) * (α - δ'))
      ≤ tripleCount218 S T D := by
  classical
  rw [tripleCount218_eq_sum_pairCount425 hNodd S T D]
  have hconst : (∑ a ∈ T, ∑ b ∈ T,
        ((annihilator216 D).card : ℝ) * (α - δ'))
      = (T.card : ℝ) ^ 2 * (((annihilator216 D).card : ℝ) * (α - δ')) := by
    simp [Finset.sum_const, nsmul_eq_mul, pow_two]
    ring
  rw [← hconst]
  exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
    pairCount425_ge_of_Linf425 hNodd S D hInf a b))

/-- **Level discharge from the `L∞` defect** (the exact parameter
`δ' = τ(r)/(4N) = ατ(r)/(4|S|)`): if
`∀h∈ann(M_D), ∀x, α - τ(r)/(4N) ≤ (1_S(x+h)).re`, then
`main0 - (1/4)ατ(r)#good_r ≤ Part216` at level `r`.

Arithmetic: per fibre `Triple_y/|E_y| ≥ |E_y|·|ann|(α-δ')`; multiplying by
`|M_D|/N` and using `|M_D||ann|=N` gives `(α-δ')|E_y|`; summing,
`Part ≥ αΣ|E_y| - δ'Σ|E_y| = main0 - δ'Σ|E_y|`; and
`δ'Σ|E_y| ≤ δ'|S|#good_r = (1/4)ατ(r)#good_r` since `|E_y|≤|S|`. -/
theorem insidePart_ge_of_Linf425 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ))
    (hτnn : 0 ≤ Sub44Propagation.tau44 τ₁ K r)
    (hInf : ∀ h ∈ annihilator216 D, ∀ x : ZMod N,
      ((S.card : ℝ) / (N : ℝ))
          - Sub44Propagation.tau44 τ₁ K r / (4 * (N : ℝ))
        ≤ (ind215 S (x + h)).re) :
    main0_422 S τ₁ K r
        - (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ part216 S τ₁ K r D := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set α : ℝ := (S.card : ℝ) / (N : ℝ) with hαdef
  set τr : ℝ := Sub44Propagation.tau44 τ₁ K r with hτrdef
  set δ' : ℝ := τr / (4 * (N : ℝ)) with hδ'def
  set G : Finset (Fin r → ZMod N) :=
    goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r with hGdef
  set sumE : ℝ := ∑ y ∈ G, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) with hsumEdef
  have hδ'nn : 0 ≤ δ' := div_nonneg hτnn (by positivity)
  have hInf' : ∀ h ∈ annihilator216 D, ∀ x : ZMod N,
      α - δ' ≤ (ind215 S (x + h)).re := hInf
  -- Per-fibre weighted lower bound.
  have hper : ∀ y ∈ G,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          * (((annihilator216 D).card : ℝ) * (α - δ'))
        ≤ tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
          * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
    intro y hy
    have htriple := tripleCount218_ge_of_Linf425 hNodd S
      (Sub38ExtensionEnergy.extSet38 S r y) D hInf'
    by_cases hE : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) = 0
    · rw [hE]
      simp
    · have hmul : (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
            * (((annihilator216 D).card : ℝ) * (α - δ')))
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          ≤ tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right htriple (by positivity)
      have heq : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
            * (((annihilator216 D).card : ℝ) * (α - δ'))
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
            * (((annihilator216 D).card : ℝ) * (α - δ')) := by
        field_simp
      rwa [heq] at hmul
  -- Sum over good fibres.
  have hweighted : ((((annihilator216 D).card : ℝ) * (α - δ')) * sumE)
      ≤ weightedTriple218 S τ₁ K r D := by
    unfold weightedTriple218
    rw [hsumEdef, Finset.mul_sum]
    refine Finset.sum_le_sum (fun y hy => ?_)
    have h := hper y hy
    calc (((annihilator216 D).card : ℝ) * (α - δ'))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          * (((annihilator216 D).card : ℝ) * (α - δ')) := by ring
      _ ≤ tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
          * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := h
  -- `|M_D|·|ann| = N`, hence the prefactors collapse to `α`.
  have hcardNM : ((annihilator216 D).card : ℝ) * ((mainSet215 D).card : ℝ)
      = (N : ℝ) := by
    have h := card_ann_mul_card_main425 D
    have hc : (((annihilator216 D).card * (mainSet215 D).card : ℕ) : ℝ)
        = ((N : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc
    exact hc
  have hfactor : (((mainSet215 D).card : ℝ) / (N : ℝ))
        * ((annihilator216 D).card : ℝ) = 1 := by
    rw [div_mul_eq_mul_div, mul_comm ((mainSet215 D).card : ℝ)
      ((annihilator216 D).card : ℝ), hcardNM, div_self hNne]
  have hpart : (α - δ') * sumE ≤ part216 S τ₁ K r D := by
    rw [part216_eq_kernelCount425 hNodd S τ₁ K r D]
    have hge : (((mainSet215 D).card : ℝ) / (N : ℝ))
          * ((((annihilator216 D).card : ℝ) * (α - δ')) * sumE)
        ≤ (((mainSet215 D).card : ℝ) / (N : ℝ))
          * weightedTriple218 S τ₁ K r D :=
      mul_le_mul_of_nonneg_left hweighted (by positivity)
    have heq : (((mainSet215 D).card : ℝ) / (N : ℝ))
          * ((((annihilator216 D).card : ℝ) * (α - δ')) * sumE)
        = (α - δ') * sumE := by
      calc (((mainSet215 D).card : ℝ) / (N : ℝ))
            * ((((annihilator216 D).card : ℝ) * (α - δ')) * sumE)
          = ((((mainSet215 D).card : ℝ) / (N : ℝ))
              * ((annihilator216 D).card : ℝ)) * (α - δ') * sumE := by ring
        _ = (α - δ') * sumE := by rw [hfactor]; ring
    rwa [heq] at hge
  -- `δ'·Σ|E_y| ≤ (1/4)ατ(r)#good_r`.
  have hsumle : sumE ≤ (G.card : ℝ) * (S.card : ℝ) := by
    rw [hsumEdef]
    calc (∑ y ∈ G, ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        ≤ ∑ _y ∈ G, (S.card : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact_mod_cast Finset.card_le_card
            (Sub38ExtensionEnergy.extSet38_subset S r y)
      _ = (G.card : ℝ) * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hδsum : δ' * sumE
      ≤ (1 / 4) * α * τr * (G.card : ℝ) := by
    have heq : δ' * ((G.card : ℝ) * (S.card : ℝ))
        = (1 / 4) * α * τr * (G.card : ℝ) := by
      rw [hδ'def, hαdef]
      field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hsumle hδ'nn
  have hmain0 : main0_422 S τ₁ K r = α * sumE := by
    rw [main0_422_eq_alpha_mul_sum425]
  calc main0_422 S τ₁ K r
        - (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = α * sumE - (1 / 4) * α * τr * (G.card : ℝ) := by
        rw [hmain0]
    _ ≤ α * sumE - δ' * sumE := sub_le_sub_left hδsum _
    _ = (α - δ') * sumE := by ring
    _ ≤ part216 S τ₁ K r D := hpart

/-- **`Inside424` from the `L∞` coset-density hypothesis at produced tuples**
(the conditional discharge; the hypothesis is *not* proved — see §5).
The hypothesis at `(S,D,r)` is exactly the `hInf` of
`insidePart_ge_of_Linf425`. -/
theorem inside424_discharge425_of_Linf425 {kf : ℕ}
    (hInfAll : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∀ (D : Finset (AddChar (ZMod N) ℂ)) (r : ℕ), 1 ≤ r → r < kf →
        ∀ h ∈ annihilator216 D, ∀ x : ZMod N,
          (((X''.image f).card : ℝ) / (N : ℝ))
              - Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ))) r / (4 * (N : ℝ))
            ≤ (ind215 (X''.image f) (x + h)).re) :
    Inside424 kf := by
  intro N instN X Y Y0 Xp X'' d f hprod η D _hηnn _hηle _hdis _hηout _hαhalf
    _hTail r hr1 hrkf
  haveI := instN
  have hprod_copy := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  have hSpos : 0 < (X''.image f).card := by
    have hXp0 : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr _hXpne
    have hX''0 : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXp0]
    have hX''pos : 0 < X''.card := by exact_mod_cast hX''0
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hX''pos
    exact Finset.card_pos.mpr ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hτnn : 0 ≤ Sub44Propagation.tau44
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) r :=
    Sub44Propagation.tau44_nonneg
      (Sub57FinalAssembly.tau1Canon_pos hSpos).le (by positivity) r
  exact insidePart_ge_of_Linf425 hNodd (X''.image f) _ _ r D hτnn
    (hInfAll hprod_copy D r hr1 hrkf)

/-! ## §4. True spectrum defects: `L²` on `ann`, and the signed outside bound -/

/-- **Spectrum-`L²` defect on `ann`** (Sub287 `l2sq_translate_sub_le262` at
`Γ = M_D`, `ν = 0`): for `h ∈ ann(M_D)`, using `‖μ̂_S ψ‖ ≤ η` off `M_D`
(which follows from `‖μ̂_S ψ‖ ≤ η` off `closure(D)`, as `ψ∈closure(D) ⟹ ψ∈M_D`),
`𝔼‖τ_h μ_S - μ_S‖² ≤ 4η·Σ_ψ‖μ̂_S ψ‖`. Note this controls translates
`τ_h μ_S - μ_S`, **not** `τ_h 1_S - α`; if `S` is `ann`-periodic the left side
is `0` while coset densities are `0/1` (§5(b)). -/
theorem l2sq_translate_ann_sub_le425 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {D : Finset (AddChar (ZMod N) ℂ)} {η : ℝ} (hη : 0 ≤ η)
    (hout : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (densityOfSubset S) ψ‖ ≤ η)
    {h : ZMod N} (hh : h ∈ annihilator216 D) :
    l2sq262 (fun x => densityOfSubset S (x + h) - densityOfSubset S x)
      ≤ 4 * η * fourierL1_262 (densityOfSubset S) := by
  have hclose : ∀ ψ ∈ mainSet215 D, ‖ψ h - 1‖ ≤ (0 : ℝ) := by
    intro ψ hψ
    have h1 : ψ h = 1 := (mem_annihilator216_425.mp hh) ψ hψ
    rw [h1]
    simp
  have hoff : ∀ ψ ∉ mainSet215 D,
      ‖fourierCoeff (densityOfSubset S) ψ‖ ≤ η := by
    intro ψ hψ
    apply hout
    intro hc
    exact hψ (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, add_mem hc hc⟩)
  have hmain := l2sq_translate_sub_le262 (f := densityOfSubset S)
    (Γ := mainSet215 D) (ν := (0 : ℝ)) (η := η) le_rfl hη h hclose hoff
  simpa using hmain

/-- **Signed outside bound ≤ absolute bound** (restated route of Sub422
`norm_insideAbs_le_total422`): `‖errSumPart_Φ‖ ≤ N²Σ_Φ‖Ŝ(2ψ)‖B_ψ`
(`errSumPart_eq_wSpec216`, `norm_wSpec216_le`). Combined with Sub424
`insideAbsPart424_le_of_norm_le424` (`≤|S|η#good` if `‖Ŝ(2ψ)‖≤αη` on `Φ`),
this is plan (A)'s outside-Spec part; the remaining spec part
`{ψ∈M_D : 2ψ∈Spec_η}` has no absolute bound (Sub424 §4). -/
theorem norm_errSumPart_le_insideAbs425 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖errSumPart215 S τ₁ K r Φ‖ ≤ insideAbsPart424 S τ₁ K r Φ := by
  classical
  unfold insideAbsPart424
  rw [errSumPart_eq_wSpec216 S τ₁ K r Φ]
  have hnormN : ‖(N : ℂ) ^ 2‖ = (N : ℝ) ^ 2 := by simp
  rw [norm_mul, hnormN]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun ψ _ => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_wSpec216_le S τ₁ K r ψ) (norm_nonneg _)

/-- Outside-Spec absolute bound (Sub424 `insideAbsPart424_le_of_norm_le424`),
restated at the produced scaling: if `‖Ŝ(ψ+ψ)‖ ≤ αη` on `Φ` then the absolute
part is `≤ |S|·η·#good_r` (via Parseval `Σ_Φ B ≤ #good_r/N`). -/
theorem insideAbsPart425_le_of_norm_le {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ)
    (Φ : Finset (AddChar (ZMod N) ℂ)) (η : ℝ) (hη : 0 ≤ η)
    (hΦ : ∀ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
      ≤ ((S.card : ℝ) / (N : ℝ)) * η) :
    insideAbsPart424 S τ₁ K r Φ
      ≤ (S.card : ℝ) * η
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
  insideAbsPart424_le_of_norm_le424 hSpos hτ₁pos hKpos r Φ η hη hΦ

/-! ## §5. Why in-tree sampling does not supply §3's hypothesis -/

/-- **Verbatim `LpSampling267` proved** (Sub317 `lpSampling267_proved268`):
for every `p, epsp, K, Dexp, kk` there is `T ⊆ bohrSet Γ₀ ρ` with
`lpAvgPow267` defect for the **convolution** `convExp (indFun263 A) (indFun263 L)`
at tuple shifts from `T`. The defect function is not `ind215 S`, the shifts
are not all of `ann`, and `T` may be a sparse subset of the Bohr set. -/
theorem lpSampling267_proved268_425 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A L : Finset G}
    (p epsp K Dexp : ℝ) (kk : ℕ) :
    LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L) p epsp K C0268 Dexp kk :=
  lpSampling267_proved268 p epsp K Dexp kk

/-- **Verbatim SS Thm 5.1 output unconditional** (Sub317
`ss51_unconditional268`): `T ⊆ bohrSet Γ₀ ρ` with pointwise defect for the
**triple convolution** `convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)`
at tuple shifts from `T`, bound `ε·(|A|/|G|)(|M|/|G|)`. Again: convolution,
not `ind215 S`; shifts from `T`, not all of `ann`. -/
theorem ss51_unconditional268_425 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A M L : Finset G}
    (hρ : 0 ≤ ρ) {ε K η p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : M.Nonempty)
    (hL : L.Nonempty) (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hpdef : p = 3 * Real.log (2 / η)) (hηle : (M.card : ℝ) ≤ (L.card : ℝ))
    (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ)) {kk : ℕ} :
    Erdos787Analytic.Sub298CrootSisask.Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ)
      (A := A) (M := M) (L := L) kk ε
      (C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / (ε / 2) ^ 2 + 1) :=
  ss51_unconditional268 hρ hε hε1 hM hL hηdef hpdef hηle hK1 hdbl

/-- **Subset logic obstruction**: `ann ⊆ B` and `T ⊆ B` do not imply
`ann ⊆ T`. (Sampling gives `T ⊆ Bohr`; §2 gives `ann ⊆ Bohr`; no in-tree
statement gives `ann ⊆ T` or defect on all of `ann`.) -/
theorem bohr_subset_not_subset425 :
    ¬ ∀ (ann T B : Finset ℤ), ann ⊆ B → T ⊆ B → ann ⊆ T := by
  intro h
  have hsub := h {1} {0} {0, 1} (by decide) (by decide)
  have hmem : (1 : ℤ) ∈ ({0} : Finset ℤ) := hsub (by simp)
  simp at hmem

/-- **Quantitative `L²` obstruction (scalar)**: the relative bound available
from §4, `4η√|S|` (using `L¹(μ_S) ≤ √(N/α)`, `l2sq(μ_S)=1/α`), does not imply
the relative bound `(τ/(4|S|))²` that an `L∞` defect `δ'=τ/(4N)` for
`1_S = αμ_S` would give, already at `r=1` under `η²≤term219(1)` at
`τ=|S|=N=#good=1` (`η=17/100`, cf. Sub424 `eta_le_tau_div_false_r1_424`).
This is an obstruction to that quantitative chain, not to `Inside424`. -/
theorem l2_eta_bound425_not_implies425 :
    ¬ ∀ (η τ s : ℝ), 0 < s → 0 ≤ τ → 0 ≤ η → τ ≤ s →
      η ^ 2 ≤ τ ^ 3 / (32 * s ^ 2) →
      4 * η * Real.sqrt s ≤ (τ / (4 * s)) ^ 2 := by
  intro h
  have h1 := h (17 / 100) 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [Real.sqrt_one] at h1
  norm_num at h1

/-- **Factor-2 `L∞` defect does not give the allowance** (scalar form of the
plan's §"factor 2 short" computation): a coset-density lower bound
`α/2` (i.e. `δ' = α/2`) gives only `Part ≥ main0/2`, and
`main0/2 ≥ main0 - (1/4)ατ#good` would require `2Σ|E_y| ≤ τ#good`, false
whenever `avg|E_y| > τ/2` (in fact `avg|E_y| ≥ τ`). Formally: the two
scalar hypotheses `X ≤ main0` (`X=ατ#good`, from `alpha_tau_card_le_main0216`)
and `Part = main0/2` do not imply `Part ≥ main0 - X/4` unless `main0 ≤ X/2`.
Counterexample at `main0 = X = 4`: `Part = 2 < 3 = main0 - X/4`. -/
theorem half_density_not_implies_allowance425 :
    ¬ ∀ main0 X Part : ℝ, 0 ≤ X → X ≤ main0 → Part = main0 / 2 →
      main0 - (1 / 4) * X ≤ Part := by
  intro h
  have h1 := h 4 4 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

end Erdos787Analytic.Sub425Inside424

#print axioms Erdos787Analytic.Sub425Inside424.main0_422_eq_alpha_mul_sum425
#print axioms Erdos787Analytic.Sub425Inside424.annihilator216_subset_bohrSet425
#print axioms Erdos787Analytic.Sub425Inside424.specEta425_subset_mainSet425
#print axioms Erdos787Analytic.Sub425Inside424.annihilator216_subset_bohrSpec425
#print axioms Erdos787Analytic.Sub425Inside424.mem_annihilator216_of_add_self425
#print axioms Erdos787Analytic.Sub425Inside424.tripleCount218_eq_sum_pairCount425
#print axioms Erdos787Analytic.Sub425Inside424.pairCount425_eq_cosetCard425
#print axioms Erdos787Analytic.Sub425Inside424.cosetCard_ge_of_Linf425
#print axioms Erdos787Analytic.Sub425Inside424.insidePart_ge_of_Linf425
#print axioms Erdos787Analytic.Sub425Inside424.inside424_discharge425_of_Linf425
#print axioms Erdos787Analytic.Sub425Inside424.l2sq_translate_ann_sub_le425
#print axioms Erdos787Analytic.Sub425Inside424.norm_errSumPart_le_insideAbs425
#print axioms Erdos787Analytic.Sub425Inside424.bohr_subset_not_subset425
#print axioms Erdos787Analytic.Sub425Inside424.l2_eta_bound425_not_implies425
