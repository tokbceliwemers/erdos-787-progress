import Erdos787Analytic.Sub488Sub201
import Erdos787Analytic.Sub507Uniform
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub505Basis
import Erdos787Analytic.Sub401Endpoint

/-!
# Sub487 — end-to-end conditional assembly: `Equip487` package ⇒ full bound

Scratch only: `C:\Temp\opencode\sub487_assemble.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub487_assemble.lean` (retry once). No sorry.

## Verdict

* `Equip487 kf γ S α Lam` (§1, coordinated definition) packages, for a produced
  tuple `(kf, N, S = X''.image f)` and `γ : Fin r → AddChar (ZMod N) ℂ` an
  enumeration of the `Γ` produced by `Sub505Basis.exists_basis486[_zmod]` at `S`:
  (normalisation) `S.Nonempty`, `α = |2S|/N`, `0 < α`;
  (B, `avg487`) `∀ V ⊆ S, (α/2)·|V|² ≤ Σ_{a∈V} Σ_{b∈V}
  fiberDens486 γ (2S) (a+b)` — the averaged span-part lower bound, exactly the
  `hspan_ge` form of Sub507 (`pairSet_ge_of_large486`), with the pointwise
  fibre bound of `Equip486(i)` weakened to its averaged consequence;
  (C, `outHalf487`) `∀ ψ ∉ spanChars268 γ, ‖relCoeff264 (2S) ψ‖ ≤ 1/2`;
  (A, `uniform487` = the named hypothesis `UniformIntZMod487 S Lam`)
  `∀ V ⊆ S, |V|² ≤ Lam · pairSet241c S V`, plus `Lam ≤ (Dd kf)^198`.
* **FLAGGED (Agent A reproof not done here):** the uniform field is *assumed*
  as part of `Equip487`, not reproved from (B)+(C). The Sub507 `θ`-route cannot
  close from (C): (C) gives only `Σ_{out} ‖rel_{2S}‖² ≤ N/4`
  (`outL2_le_of_outHalf487`, §2), whence Sub507's `Lam486 = 4/α + 16θN` is
  `≲ 4N²`, and `16θN ≤ (Dd kf)^198/2` would need `θ ≲ (Dd kf)^198/(32N)` —
  (C) is weaker by a factor `≳ N²/(Dd kf)^198`. Also (B) is strictly weaker
  than `Equip486(i)`, so `Equip486` itself is not recovered. A proof of the
  uniform field must use more basis structure (closeness / counting) than
  (B)+(C) as standalone statements; that is Agent A's remaining output,
  encoded here as the named field `UniformIntZMod487`.
* Chain (§3, all names checked in-tree): `Equip487.uniform487`
  ⇒ `UniformInt252 X'' Lam` (`Sub503Transfer.uniformIntZ_of_uniformZMod486_produced`)
  ⇒ `YTransfer253485 X'' Y (Lam-1)`
  (`Sub499Sampler.yTransfer485_of_uniform485`: indeed
  `UniformInt252 X'' lam ⇒ YTransfer253485 X'' Y (lam-1)`)
  ⇒ `YTransfer253 X'' Y ((Dd kf)^198)` (`yTransfer485_mono`, since
  `Lam-1 ≤ Lam ≤ (Dd kf)^198`; `yTransfer253485_iff`)
  ⇒ `WeightedAt kf` eventually (`Sub497Hno.weightedAt484_of_yTransfer` at
  `C1 = 198`, `198+2 ≤ 200`, budget `hkfBig` eventual by
  `Sub237HFNum.exists_kf0_scale237` at `C = 1`)
  ⇒ `∃ W, ∀ kf ≥ W, WeightedAt kf`
  ⇒ full bound (§4). This bypasses `Equip486(ii)`/`θ` entirely, adapting
  Sub507's `yTransfer486_of_equip`/`weightedAt486_of_equip` with
  `Equip487 ⇒ UniformInt` direct.
* `WeightedAt` input form reconciliation: Sub488's consumer
  `Sub488Sub201.g787_lower_bound483` takes exactly
  `hW : ∃ W, ∀ kf ≥ W, WeightedAt kf` (no `∃C` exposed; the KM constant is
  supplied internally by `Sub488Sub201.km_uncond483` = Sub412). The combined
  `g787 ∧ g787Real` conclusion is `Sub401Endpoint.g787_and_g787Real_of_KM_and_weighted287`
  at the same `hW`, with `B287 n = (1/204800)·(log n)^{14/13}·(log log n)^{-22/13}`
  (`Sub401Endpoint.B287_eq287`, `rfl`). Sub488-shaped corollaries are also given.
* `γ` vs `Γ` (§2): all `Equip487` fields depend on `γ` only through
  `Finset.univ.image γ` (`coordKer`/`spanChars268`/`fiberDens486` invariance
  lemmas), and `spanChars268 γ = Sub505Basis.spanChars486 (univ.image γ)`;
  `exists_basis_enumeration487` transports `Sub505Basis.exists_basis486_zmod`
  to an enumerating `γ`, so agents B/C may work with either form.

Main theorem: `bound_of_equip487` (§4).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub509Assemble

set_option maxRecDepth 8192

/-! ## §1. The coordinated `Equip487` package -/

/-- **Agent A's named output** (`UniformIntZMod487`, FLAGGED): the uniform
ZMod pair bound at loss `Lam`. Assumed as a field of `Equip487` (see header);
not reproved here from the averaged/out-half fields. -/
abbrev UniformIntZMod487 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (Lam : ℝ) : Prop :=
  ∀ V ⊆ S, (V.card : ℝ) ^ 2 ≤ Lam * Sub241cPairstep.pairSet241c S V

/-- **`Equip487 kf γ S α Lam`** — the remaining equidistribution package at a
produced tuple `(kf, N, S = X''.image f)`, for `γ` enumerating the basis `Γ`
from `Sub505Basis.exists_basis486` at `S` (any enumeration works, §2):
* normalisation: `S.Nonempty`, `α = |2S|/N` (the `Equip486` normalisation;
  at odd `N`, `|2S| = |S|` so `α = alpha250 S`), `0 < α`;
* (B) `avg487`: `∀ V ⊆ S, (α/2)·|V|² ≤ Σ_{a∈V} Σ_{b∈V} fiberDens486 γ (2S)
  (a+b)` (`Sub507Uniform.fiberDens486`, `Sub38ExtensionEnergy.twoS38`);
* (C) `outHalf487`: `∀ ψ ∉ spanChars268 γ, ‖relCoeff264 (2S) ψ‖ ≤ 1/2`;
* (A) `uniform487`: `UniformIntZMod487 S Lam` (named hypothesis, flagged);
* loss: `Lam ≤ (Dd kf)^198` (`Sub69MdblBound.Dd`). -/
def Equip487 {N : ℕ} [NeZero N] {r : ℕ} (kf : ℕ)
    (γ : Fin r → AddChar (ZMod N) ℂ) (S : Finset (ZMod N)) (α Lam : ℝ) : Prop :=
  S.Nonempty ∧
  ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) / (N : ℝ) = α ∧
  0 < α ∧
  (∀ V ⊆ S, (α / 2) * (V.card : ℝ) ^ 2
    ≤ ∑ a ∈ V, ∑ b ∈ V,
      Sub507Uniform.fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b)) ∧
  (∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
    ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2) ∧
  UniformIntZMod487 S Lam ∧
  Lam ≤ (Sub69MdblBound.Dd kf) ^ 198

/-- `Equip487` at every produced tuple of level `kf` (the hypothesis shape of
Sub507 `weightedAt486_of_equip`, with `Equip486 + θ`-smallness replaced by
`Equip487`; the existential `γ` lets Agents B/C supply an enumeration of the
basis `Γ`). -/
abbrev Equip487AllProduced (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∃ r : ℕ, ∃ γ : Fin r → AddChar (ZMod N) ℂ, ∃ α Lam : ℝ,
      Equip487 kf γ (X''.image f) α Lam

theorem equip487_avg487 {N : ℕ} [NeZero N] {r : ℕ} {kf : ℕ}
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α Lam : ℝ}
    (hE : Equip487 kf γ S α Lam) :
    ∀ V ⊆ S, (α / 2) * (V.card : ℝ) ^ 2
      ≤ ∑ a ∈ V, ∑ b ∈ V,
        Sub507Uniform.fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b) :=
  hE.2.2.2.1

theorem equip487_outHalf487 {N : ℕ} [NeZero N] {r : ℕ} {kf : ℕ}
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α Lam : ℝ}
    (hE : Equip487 kf γ S α Lam) :
    ∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2 :=
  hE.2.2.2.2.1

theorem equip487_uniform487 {N : ℕ} [NeZero N] {r : ℕ} {kf : ℕ}
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α Lam : ℝ}
    (hE : Equip487 kf γ S α Lam) : UniformIntZMod487 S Lam :=
  hE.2.2.2.2.2.1

theorem equip487_lam_le487 {N : ℕ} [NeZero N] {r : ℕ} {kf : ℕ}
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α Lam : ℝ}
    (hE : Equip487 kf γ S α Lam) : Lam ≤ (Sub69MdblBound.Dd kf) ^ 198 :=
  hE.2.2.2.2.2.2

/-! ## §2. `γ` vs `Γ`: enumeration invariance and the basis bridge -/

/-- Every finset of characters is the image of an injective enumeration
`γ : Fin r → AddChar (ZMod N) ℂ`. -/
theorem exists_gamma_image_eq487 {N : ℕ} (Γ : Finset (AddChar (ZMod N) ℂ)) :
    ∃ r : ℕ, ∃ γ : Fin r → AddChar (ZMod N) ℂ,
      Function.Injective γ ∧ Finset.univ.image γ = Γ := by
  classical
  refine ⟨Fintype.card Γ,
    fun i => (((Fintype.equivFin Γ).symm i) : AddChar (ZMod N) ℂ), ?_, ?_⟩
  · intro i j hij
    apply (Fintype.equivFin Γ).symm.injective
    apply Subtype.ext
    exact hij
  · ext ψ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin Γ).symm i).2
    · intro hψ
      refine ⟨(Fintype.equivFin Γ) ⟨ψ, hψ⟩, ?_⟩
      simp

/-- `coordKer γ` depends only on `univ.image γ`. -/
theorem coordKer_eq_of_image_eq487 {N r r' : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {γ' : Fin r' → AddChar (ZMod N) ℂ}
    (himg : Finset.univ.image γ = Finset.univ.image γ') :
    coordKer γ = coordKer γ' := by
  ext x
  simp only [mem_coordKer]
  constructor
  · intro hx i
    have hmem : γ' i ∈ Finset.univ.image γ' :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [← himg] at hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rw [← hj]
    exact hx j
  · intro hx i
    have hmem : γ i ∈ Finset.univ.image γ :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [himg] at hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rw [← hj]
    exact hx j

/-- `spanChars268 γ` depends only on `univ.image γ`. -/
theorem spanChars268_eq_of_image_eq487 {N r r' : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {γ' : Fin r' → AddChar (ZMod N) ℂ}
    (himg : Finset.univ.image γ = Finset.univ.image γ') :
    spanChars268 γ = spanChars268 γ' := by
  ext ψ
  simp only [mem_spanChars268, coordKer_eq_of_image_eq487 himg]

/-- `fiberDens486 γ` depends only on `univ.image γ`. -/
theorem fiberDens486_eq_of_image_eq487 {N r r' : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {γ' : Fin r' → AddChar (ZMod N) ℂ}
    (himg : Finset.univ.image γ = Finset.univ.image γ')
    (A : Finset (ZMod N)) (t : ZMod N) :
    Sub507Uniform.fiberDens486 γ A t = Sub507Uniform.fiberDens486 γ' A t := by
  unfold Sub507Uniform.fiberDens486
  rw [coordKer_eq_of_image_eq487 himg]

/-- `spanChars268 γ = Sub505Basis.spanChars486 (univ.image γ)` when
`univ.image γ = Γ`: the `Fin r`-family and finset annihilator forms agree. -/
theorem spanChars268_eq_spanChars486487 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {Γ : Finset (AddChar (ZMod N) ℂ)}
    (himg : Finset.univ.image γ = Γ) :
    spanChars268 γ = Sub505Basis.spanChars486 Γ := by
  ext ψ
  rw [mem_spanChars268, Sub505Basis.mem_spanChars486]
  constructor
  · intro h t ht
    apply h t
    rw [mem_coordKer]
    intro i
    apply ht
    rw [← himg]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · intro h y hy
    apply h y
    intro γ' hγ'
    have hmem : γ' ∈ Finset.univ.image γ := by
      rw [himg]
      exact hγ'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    rw [mem_coordKer] at hy
    rw [← hi]
    exact hy i

/-- **`Equip487` is enumeration-invariant**: changing the enumeration of the
same finset `Γ` does not affect any field. Hence Agents A/B/C may use any
enumeration of the basis `Γ` from `Sub505Basis.exists_basis486`. -/
theorem equip487_of_image_eq487 {N r r' : ℕ} [NeZero N] {kf : ℕ}
    {γ : Fin r → AddChar (ZMod N) ℂ} {γ' : Fin r' → AddChar (ZMod N) ℂ}
    {S : Finset (ZMod N)} {α Lam : ℝ}
    (himg : Finset.univ.image γ = Finset.univ.image γ')
    (hE : Equip487 kf γ S α Lam) : Equip487 kf γ' S α Lam := by
  obtain ⟨hSne, hαeq, hαpos, havg, hout, hunif, hlam⟩ := hE
  refine ⟨hSne, hαeq, hαpos, ?_, ?_, hunif, hlam⟩
  · intro V hV
    have heq : (∑ a ∈ V, ∑ b ∈ V,
          Sub507Uniform.fiberDens486 γ' (Sub38ExtensionEnergy.twoS38 S) (a + b))
        = ∑ a ∈ V, ∑ b ∈ V,
          Sub507Uniform.fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact (fiberDens486_eq_of_image_eq487 himg _ _).symm
    rw [heq]
    exact havg V hV
  · intro ψ hψ
    apply hout ψ
    rw [spanChars268_eq_of_image_eq487 himg]
    exact hψ

/-- **Basis bridge**: `Sub505Basis.exists_basis486_zmod` at `S`, transported
to an injective enumeration `γ` of its `Γ` (dissociated, inside `spec486 S`,
signed-spanning the `1/2`-spectrum, span membership in `spanChars268 γ`
form, sharp Bohr closeness, card bound `≤ 16·log(1/α)`). -/
theorem exists_basis_enumeration487 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty) :
    ∃ r : ℕ, ∃ γ : Fin r → AddChar (ZMod N) ℂ,
      Function.Injective γ ∧
      DissociatedSet (Finset.univ.image γ) ∧
      Finset.univ.image γ ⊆ Sub505Basis.spec486 S ∧
      (∀ χ ∈ Sub505Basis.spec486 S, SignedSum (Finset.univ.image γ) χ) ∧
      (∀ χ ∈ Sub505Basis.spec486 S, χ ∈ spanChars268 γ) ∧
      (∀ χ ∈ Sub505Basis.spec486 S, ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ t : ZMod N,
        t ∈ bohrSet (Finset.univ.image γ) ρ' →
          ‖χ t - 1‖ ≤ ((Finset.univ.image γ).card : ℝ) * ρ') ∧
      ((Finset.univ.image γ).card : ℝ)
        ≤ 16 * Real.log (1 / ((S.card : ℝ) / (N : ℝ))) := by
  obtain ⟨Γ, hdis, hsub, hsigned, _hclosure, hclose, _hcard1, _hcard2,
    hcard16⟩ := Sub505Basis.exists_basis486_zmod hNodd hSne
  obtain ⟨r, γ, hinj, himg⟩ := exists_gamma_image_eq487 Γ
  rw [← himg] at hdis hsub hsigned hclose hcard16
  refine ⟨r, γ, hinj, hdis, hsub, hsigned, ?_, hclose, hcard16⟩
  intro χ hχ
  have hspan := Sub505Basis.mem_spanChars486_of_signedSum486 (hsigned χ hχ)
  have heq := spanChars268_eq_spanChars486487
    (γ := γ) (Γ := Finset.univ.image γ) rfl
  rwa [heq]

/-! ## §3. Why the uniform field is flagged: (C) ⇒ `θ ≤ N/4` only -/

/-- **Diagnostic**: field (C) (`outHalf487`) alone gives the out-of-span
`L²` bound `θ ≤ N/4` (each of the `≤ N` out-of-span characters contributes
`≤ (1/2)²`). Sub507's loss `Lam486 = 4/α + 16θN` at this `θ` is `≤ 4/α + 4N²`,
and the required smallness `16θN ≤ (Dd kf)^198/2` is *not* implied. Hence
`UniformIntZMod487` is retained as a named field (Agent A), not derived. -/
theorem outL2_le_of_outHalf487 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)}
    (hout : ∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2) :
    (∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ),
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2) ≤ (N : ℝ) / 4 := by
  classical
  set Out : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ)
    with hOutdef
  have hterm : ∀ ψ ∈ Out,
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    intro ψ hψ
    have hψout : ψ ∉ spanChars268 γ := (Finset.mem_filter.mp hψ).2
    exact pow_le_pow_left₀ (norm_nonneg _) (hout ψ hψout) 2
  calc (∑ ψ ∈ Out, ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2)
      ≤ ∑ _ψ ∈ Out, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (Out.card : ℝ) / 4 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (N : ℝ) / 4 := by
        have hcard : Out.card ≤ N := by
          calc Out.card ≤ Finset.univ.card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = Fintype.card (AddChar (ZMod N) ℂ) := Finset.card_univ
            _ = N := by rw [AddChar.card_eq, ZMod.card N]
        have hcardR : (Out.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
        linarith

/-! ## §4. Chain: `Equip487` ⇒ `UniformInt252` ⇒ `YTransfer253` ⇒ `WeightedAt` -/

/-- **Uniform ZMod ⇒ uniform integer** at a produced tuple, from the
`uniform487` field alone: `Sub503Transfer.uniformIntZ_of_uniformZMod486_produced`
(exact in-tree name; generic form `uniformIntZ_of_uniformZMod486` at the
Freiman field `hf`). -/
theorem uniformInt487_of_equip487 {kf N : ℕ} [NeZero N] {r : ℕ}
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {γ : Fin r → AddChar (ZMod N) ℂ} {α Lam : ℝ}
    (hE : Equip487 kf γ (X''.image f) α Lam) :
    Sub252MainTerm.UniformInt252 X'' Lam :=
  Sub503Transfer.uniformIntZ_of_uniformZMod486_produced hprod
    (equip487_uniform487 hE)

/-- **`Equip487` ⇒ `YTransfer253 ((Dd kf)^198)`** at a produced tuple:
`uniform487` ⇒ `UniformInt252 X'' Lam` ⇒ `YTransfer253485 X'' Y (Lam-1)`
(`Sub499Sampler.yTransfer485_of_uniform485` — checked form:
`UniformInt252 X'' lam ⇒ YTransfer253485 X'' Y (lam-1)`)
⇒ `YTransfer253485 X'' Y ((Dd kf)^198)` by mono, using
`Lam - 1 ≤ Lam ≤ (Dd kf)^198`, ⇒ `YTransfer253` (`yTransfer253485_iff`). -/
theorem yTransfer487_of_equip487 {kf N : ℕ} [NeZero N] {r : ℕ}
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {γ : Fin r → AddChar (ZMod N) ℂ} {α Lam : ℝ}
    (hE : Equip487 kf γ (X''.image f) α Lam) :
    Sub253UniformHno.YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ 198) := by
  have hU := uniformInt487_of_equip487 hprod hE
  have hTcopy := Sub499Sampler.yTransfer485_of_uniform485 hprod hU
  have hmono := @Sub499Sampler.yTransfer485_mono X'' Y (Lam - 1)
    ((Sub69MdblBound.Dd kf) ^ 198)
    (by linarith [equip487_lam_le487 hE]) hTcopy
  exact Sub499Sampler.yTransfer253485_iff.mp hmono

/-- **`WeightedAt kf` modulo `Equip487` at every produced tuple** (single
`kf`, explicit Sub237 budget), via
`Sub497Hno.weightedAt484_of_yTransfer` at `C1 = 198` (`198 + 2 ≤ 200`):
the required transfer input is exactly `YTransfer253 ((Dd kf)^198)` at every
produced tuple, supplied by `yTransfer487_of_equip487`. -/
theorem weightedAt487_of_equip487All {kf : ℕ}
    (hkfBig : (1 : ℝ) * (Sub237HFNum.B237 kf
        + 1 * (Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hAll : Equip487AllProduced kf) :
    Sub366Bridge.WeightedAt kf := by
  refine Sub497Hno.weightedAt484_of_yTransfer (C1 := 198) (by norm_num)
    hkfBig ?_
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨r, γ, α, Lam, hE⟩ := hAll hprod
  exact yTransfer487_of_equip487 hprod hE

/-- **Eventual `WeightedAt` modulo `Equip487`** (Sub507 `exists_kf0_weightedAt486`
form, with `Equip487AllProduced` in place of `Equip486 + θ`-smallness). -/
theorem exists_kf0_weightedAt487 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → Equip487AllProduced kf →
      Sub366Bridge.WeightedAt kf := by
  obtain ⟨kf0, hk0⟩ := Sub237HFNum.exists_kf0_scale237
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨kf0, fun kf hkf hAll => ?_⟩
  exact weightedAt487_of_equip487All (hk0 kf hkf).1 hAll

/-- **The exact `WeightedAt` input of Sub488**: from `Equip487` eventually in
`kf`, conclude `∃ W, ∀ kf ≥ W, WeightedAt kf` (the `hW` form consumed by
`Sub488Sub201.g787_lower_bound483` / `forall_real_host_bound483`). -/
theorem exists_W_weightedAt487_of_equip487 {kf0 : ℕ}
    (hEquip : ∀ kf : ℕ, kf0 ≤ kf → Equip487AllProduced kf) :
    ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf := by
  obtain ⟨kfB, hkB⟩ := Sub237HFNum.exists_kf0_scale237
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max kf0 kfB, fun kf hkf =>
    weightedAt487_of_equip487All
      (hkB kf ((le_max_right kf0 kfB).trans hkf)).1
      (hEquip kf ((le_max_left kf0 kfB).trans hkf))⟩

/-! ## §5. Endpoint: `∃ W, ∀ kf ≥ W, WeightedAt kf` ⇒ full `g787` bound -/

/-- **Combined `B287` bound** from eventual `WeightedAt` (Sub401 combined
form; KM supplied by `Sub488Sub201.km_uncond483`, i.e. Sub412 — no `∃C`
hypothesis is exposed at this level). -/
theorem bound287_of_weighted487
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
        ∧ Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) :=
  Sub401Endpoint.g787_and_g787Real_of_KM_and_weighted287
    Sub488Sub201.km_uncond483 hW

/-- **Sub488-shaped integer bound** modulo `Equip487`:
`Sub488Sub201.g787_lower_bound483` verbatim (its `hW` input is
`∃ W, ∀ kf ≥ W, WeightedAt kf` — checked; no form mismatch). -/
theorem g787_lower_bound487_of_equip487 {kf0 : ℕ}
    (hEquip : ∀ kf : ℕ, kf0 ≤ kf → Equip487AllProduced kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  Sub488Sub201.g787_lower_bound483
    (exists_W_weightedAt487_of_equip487 hEquip)

/-- **Sub488-shaped real-host bound** modulo `Equip487`. -/
theorem forall_real_host_bound487_of_equip487 {kf0 : ℕ}
    (hEquip : ∀ kf : ℕ, kf0 ≤ kf → Equip487AllProduced kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℝ, A.card = n →
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ) :=
  Sub488Sub201.forall_real_host_bound483
    (exists_W_weightedAt487_of_equip487 hEquip)

/-- **MAIN THEOREM — `bound_of_equip487`**: `Equip487` at every produced tuple
for all `kf ≥ kf0` implies the full arbitrary-host bound, in the explicit
constant form of Sub401/Sub488 (`B287`, `rfl`-unfolded): there is `c > 0`
(namely `1/204800`) and `N0` such that for all `n ≥ N0`,
`c·(log n)^{14/13}·(log log n)^{-22/13} ≤ g787 n` and `≤ g787Real n`. -/
theorem bound_of_equip487 {kf0 : ℕ}
    (hEquip : ∀ kf : ℕ, kf0 ≤ kf → Equip487AllProduced kf) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
      ∧ c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := bound287_of_weighted487
    (exists_W_weightedAt487_of_equip487 hEquip)
  refine ⟨1 / 204800, by norm_num, N0, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 n hn
  rw [Sub401Endpoint.B287_eq287] at h1 h2
  exact ⟨h1, h2⟩

/-- **Existential-`kf0` form** of `bound_of_equip487`. -/
theorem bound_of_equip487_ex
    (hEquip : ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → Equip487AllProduced kf) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
      ∧ c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨kf0, h⟩ := hEquip
  exact bound_of_equip487 h

end Erdos787Analytic.Sub509Assemble

#print axioms Erdos787Analytic.Sub509Assemble.exists_gamma_image_eq487
#print axioms Erdos787Analytic.Sub509Assemble.coordKer_eq_of_image_eq487
#print axioms Erdos787Analytic.Sub509Assemble.equip487_of_image_eq487
#print axioms Erdos787Analytic.Sub509Assemble.exists_basis_enumeration487
#print axioms Erdos787Analytic.Sub509Assemble.outL2_le_of_outHalf487
#print axioms Erdos787Analytic.Sub509Assemble.uniformInt487_of_equip487
#print axioms Erdos787Analytic.Sub509Assemble.yTransfer487_of_equip487
#print axioms Erdos787Analytic.Sub509Assemble.weightedAt487_of_equip487All
#print axioms Erdos787Analytic.Sub509Assemble.exists_kf0_weightedAt487
#print axioms Erdos787Analytic.Sub509Assemble.exists_W_weightedAt487_of_equip487
#print axioms Erdos787Analytic.Sub509Assemble.bound287_of_weighted487
#print axioms Erdos787Analytic.Sub509Assemble.g787_lower_bound487_of_equip487
#print axioms Erdos787Analytic.Sub509Assemble.bound_of_equip487
