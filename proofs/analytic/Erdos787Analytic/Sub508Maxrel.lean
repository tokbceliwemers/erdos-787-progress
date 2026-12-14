import Erdos787Analytic.Sub505Basis
import Erdos787Analytic.Sub314Iiiv
import Erdos787Analytic.TuranConflict

/-!
# Sub487 — max-form (ii'): out-of-span Fourier coefficients are `≤ 1/2`

Scratch only: `C:\Temp\opencode\sub487_maxrel.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub487_maxrel.lean` (retry once). No sorry.

## Audit (exact in-tree definitions)

* `relCoeff264 X ψ := fourierCoeff (densityOfSubset X) ψ`
  (`Sub296SandersRel.lean:83-84`, namespace `Sub296SandersRel`).
* `densityOfSubset A x = if x ∈ A then (Fintype.card G)/(A.card) else 0`
  (`ChangDissociated.lean:243-244`) and
  `fourierCoeff f ψ = (Fintype.card G)⁻¹ * ∑ x, f x * conj (ψ x)`
  (`FiniteFourier.lean:24-25`), hence for `A.Nonempty`
  `fourierCoeff (densityOfSubset A) χ = (A.card)⁻¹ * ∑ x ∈ A, conj (χ x)`
  (`fourierCoeff_densityOfSubset_apply`, `ChangDissociated.lean:630-633`).
  This is `relCoeff264_apply487` below (proof term is exactly that lemma,
  by definitional unfolding of `relCoeff264`).
* `spec486 S := univ.filter (fun ψ => 1/2 ≤ ‖fourierCoeff
  (densityOfSubset S) ψ‖)` (`Sub505Basis.lean:102-104`; `mem_spec486`
  `:106-109`): definitionally `Spec_{1/2}(S)` for `relCoeff264`.
* `exists_basis486` (`Sub505Basis.lean:376-396`): for `S.Nonempty` there is
  dissociated `Γ ⊆ spec486 S` with every `χ ∈ spec486 S` a `SignedSum Γ χ`
  (`:385`) and `χ ∈ spanChars486 Γ` (`:390`: finset annihilator
  `:113-116`, `mem_spanChars486` `:118-120`).
* `spanChars268 γ := univ.filter (fun ψ => ∀ y ∈ coordKer γ, ψ y = 1)`
  (`Sub314Iiiv.lean:65-67`; `mem_spanChars268` `:69-72`), where
  `coordKer γ = univ.filter (fun x => ∀ i, γ i x = 1)` in the sense of
  `mem_coordKer` (`CoordinateFibers.lean:26-32`).  Lemma
  `spanChars486_image_eq_spanChars268487` below identifies the two forms
  when `Γ = Finset.univ.image γ`.
* `twoS38 S = S.image (fun z => z + z)`
  (`TuranConflict.lean:12127-12128`, namespace `Sub38ExtensionEnergy`;
  the `rfl` form is `twoS38_eq_image487`).
  `card_twoS38` (`TuranConflict.lean:28749-28754`, namespace
  `Sub56PairEnergyDirect`): `|2S| = |S|` for odd `N`, via
  `injective_add_self_of_odd` (`TuranConflict.lean:10538-10549`).

## What is proved

* `relCoeff264_twoS38_eq487`: for odd `N`, nonempty `S ⊆ ZMod N`,
  `relCoeff264 (2S) ψ = relCoeff264 S (ψ + ψ)` (`2ψ = ψ + ψ` in the
  additive group `AddChar (ZMod N) ℂ`).  The sum over `2S` reindexes along
  the injective doubling map `z ↦ z + z`, `(ψ + ψ) s = ψ (s + s)`, and
  `|2S| = |S|`.
* `mem_spanChars268_of_add_self_mem487` /
  `mem_spanChars486_of_add_self_mem487`: for odd `N`,
  `ψ + ψ ∈ span Γ ⇒ ψ ∈ span Γ` (both span forms).  Pointwise: for `y` in
  the annihilator kernel, `(ψ y) * (ψ y) = 1` and `(ψ y)^N = 1`
  (`ψ (N • y) = 1` since `N • y = 0` in `ZMod N`;
  `AddChar.map_nsmul_eq_pow`), and `N = 2k + 1` gives
  `(ψ y)^N = (ψ y)^{2k+1} = ψ y`.  (Same argument as the in-tree
  annihilator recovery `Sub425Inside424.lean:210-231`, reproved here for
  the `268`/`486` definitions.)
* `maxRel487`: assuming the `Spec_{1/2}(S)` covering in `spanChars268 γ`
  form, `‖relCoeff264 S ψ‖ ≤ 1/2` for `ψ ∉ spanChars268 γ`.  Immediate:
  `‖rel_S ψ‖ > 1/2` puts `ψ ∈ spec486 S ⊆ spanChars268 γ`.
* `maxRel2S487`: same covering, odd `N`, nonempty `S`:
  `‖relCoeff264 (2S) ψ‖ ≤ 1/2` for `ψ ∉ spanChars268 γ`.  If `> 1/2`, the
  doubling identity puts `2ψ ∈ spec486 S ⊆ spanChars268 γ`, and odd-`N`
  recovery gives `ψ ∈ spanChars268 γ`, contradiction.
* `maxRel487_span486` / `maxRel2S487_span486`: the same two bounds with
  `ψ ∉ spanChars486 Γ` and the covering in `spanChars486 Γ` form.
* `exists_maxRel487`: packaged form.  Taking `Γ` from `exists_basis486`,
  enumerating `Γ` as `Finset.univ.image γ` (`exists_univ_image_eq487`,
  via `Fintype.equivFin ↥Γ`), and transporting the `spanChars486`
  covering to `spanChars268 γ`, all of the above bounds hold
  simultaneously for `S` and for `2S`, in both span forms.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub505Basis

namespace Erdos787Analytic.Sub508Maxrel

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The relative coefficient as an average over the subset -/

/-- `relCoeff264 A χ = (A.card)⁻¹ * ∑ x ∈ A, conj (χ x)` for nonempty `A`
(definitionally `fourierCoeff_densityOfSubset_apply`). -/
theorem relCoeff264_apply487 {A : Finset G} (hA : A.Nonempty)
    (χ : AddChar G ℂ) :
    relCoeff264 A χ =
      ((A.card : ℂ))⁻¹ * ∑ x ∈ A, (starRingEnd ℂ) (χ x) :=
  fourierCoeff_densityOfSubset_apply hA χ

/-! ## §2. Odd-`N` recovery: `2ψ ∈ span Γ ⇒ ψ ∈ span Γ` -/

/-- Pointwise recovery: `a * a = 1` and `a^N = 1` with `N` odd give `a = 1`
(`a^N = a^{2k+1} = (a^2)^k * a = a`). -/
theorem eq_one_of_mul_self_eq_one487 {N : ℕ} (hNodd : Odd N) {a : ℂ}
    (h2 : a * a = 1) (hN : a ^ N = 1) : a = 1 := by
  obtain ⟨k, hk⟩ := hNodd
  have hsq : a ^ 2 = 1 := by
    rw [pow_two]
    exact h2
  have hodd : a ^ N = a := by
    have hNexp : a ^ N = a ^ (2 * k + 1) :=
      congrArg (fun m : ℕ => a ^ m) hk
    rw [hNexp, pow_succ, pow_mul, hsq]
    simp
  rw [hodd] at hN
  exact hN

/-- Every character value on `ZMod N` is an `N`-th root of unity:
`(ψ t)^N = ψ (N • t) = ψ 0 = 1`. -/
theorem char_pow_card_eq_one487 {N : ℕ} [NeZero N]
    (ψ : AddChar (ZMod N) ℂ) (t : ZMod N) : (ψ t) ^ N = 1 := by
  have ht : N • t = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h := (AddChar.map_nsmul_eq_pow ψ N t).symm
  rw [ht] at h
  simpa using h

/-- **Odd-`N` span recovery, `268` form**: `ψ + ψ ∈ spanChars268 γ`
implies `ψ ∈ spanChars268 γ`. -/
theorem mem_spanChars268_of_add_self_mem487 {N : ℕ} [NeZero N]
    (hNodd : Odd N) {r : ℕ} {γ : Fin r → AddChar (ZMod N) ℂ}
    {ψ : AddChar (ZMod N) ℂ} (h : ψ + ψ ∈ spanChars268 γ) :
    ψ ∈ spanChars268 γ := by
  rw [mem_spanChars268] at h ⊢
  intro y hy
  have h2 : (ψ + ψ) y = 1 := h y hy
  rw [AddChar.add_apply] at h2
  exact eq_one_of_mul_self_eq_one487 hNodd h2 (char_pow_card_eq_one487 ψ y)

/-- **Odd-`N` span recovery, `486` form**: `ψ + ψ ∈ spanChars486 Γ`
implies `ψ ∈ spanChars486 Γ`. -/
theorem mem_spanChars486_of_add_self_mem487 {N : ℕ} [NeZero N]
    (hNodd : Odd N) {Γ : Finset (AddChar (ZMod N) ℂ)}
    {ψ : AddChar (ZMod N) ℂ} (h : ψ + ψ ∈ spanChars486 Γ) :
    ψ ∈ spanChars486 Γ := by
  rw [mem_spanChars486] at h ⊢
  intro t ht
  have h2 : (ψ + ψ) t = 1 := h t ht
  rw [AddChar.add_apply] at h2
  exact eq_one_of_mul_self_eq_one487 hNodd h2 (char_pow_card_eq_one487 ψ t)

/-! ## §3. Reconciling `spanChars486 Γ` with `spanChars268 γ` -/

/-- The finset annihilator `spanChars486 (univ.image γ)` is the family
annihilator `spanChars268 γ`: both say `ψ` is trivial on
`{t | ∀ i, γ i t = 1}`. -/
theorem spanChars486_image_eq_spanChars268487 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) :
    spanChars486 (Finset.univ.image γ) = spanChars268 γ := by
  ext ψ
  rw [mem_spanChars486, mem_spanChars268]
  constructor
  · intro h y hy
    refine h y ?_
    intro γ' hγ'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγ'
    exact mem_coordKer.mp hy i
  · intro h t ht
    refine h t ?_
    rw [mem_coordKer]
    intro i
    exact ht (γ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

omit [Fintype G] [DecidableEq G] in
/-- Every finset of characters is the image of a finite family
(enumeration via `Fintype.equivFin ↥Γ`). -/
theorem exists_univ_image_eq487 (Γ : Finset (AddChar G ℂ)) :
    ∃ r : ℕ, ∃ γ : Fin r → AddChar G ℂ, Finset.univ.image γ = Γ := by
  refine ⟨Fintype.card ↥Γ,
    fun i => (((Fintype.equivFin ↥Γ).symm i : ↥Γ) : AddChar G ℂ), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin ↥Γ).symm i).2
  · intro hx
    refine ⟨(Fintype.equivFin ↥Γ) ⟨x, hx⟩, ?_⟩
    rw [Equiv.symm_apply_apply]

/-! ## §4. Doubling: `rel_{2S}(ψ) = rel_S(2ψ)` -/

/-- `twoS38 S = S.image (fun z => z + z)` (definitional). -/
theorem twoS38_eq_image487 {N : ℕ} (S : Finset (ZMod N)) :
    Sub38ExtensionEnergy.twoS38 S = S.image (fun z => z + z) :=
  rfl

/-- **Doubling identity**: for odd `N` and nonempty `S ⊆ ZMod N`,
`relCoeff264 (2S) ψ = relCoeff264 S (ψ + ψ)`.  Uses `|2S| = |S|`
(`card_twoS38`) and reindexing along the injective doubling map;
`(ψ + ψ) s = ψ s * ψ s = ψ (s + s)`. -/
theorem relCoeff264_twoS38_eq487 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : S.Nonempty) (ψ : AddChar (ZMod N) ℂ) :
    relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ
      = relCoeff264 S (ψ + ψ) := by
  have hcard : (Sub38ExtensionEnergy.twoS38 S).card = S.card :=
    Erdos787Analytic.Sub56PairEnergyDirect.card_twoS38 hNodd S
  have h2Sne : (Sub38ExtensionEnergy.twoS38 S).Nonempty := by
    rw [twoS38_eq_image487]
    exact hS.image _
  have hinj : Function.Injective (fun z : ZMod N => z + z) :=
    Erdos787Analytic.injective_add_self_of_odd hNodd
  have hsum : (∑ x ∈ Sub38ExtensionEnergy.twoS38 S,
        (starRingEnd ℂ) (ψ x))
      = ∑ s ∈ S, (starRingEnd ℂ) ((ψ + ψ) s) := by
    rw [twoS38_eq_image487,
      Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [AddChar.add_apply, AddChar.map_add_eq_mul]
  rw [relCoeff264_apply487 h2Sne ψ, relCoeff264_apply487 hS (ψ + ψ),
    hcard, hsum]

/-! ## §5. The max bounds (both span forms) -/

/-- **Max bound for `S`, `268` form**: if `Spec_{1/2}(S) ⊆ spanChars268 γ`
then every `ψ ∉ spanChars268 γ` has `‖relCoeff264 S ψ‖ ≤ 1/2`.
(`‖rel_S ψ‖ > 1/2` would put `ψ ∈ spec486 S`.) -/
theorem maxRel487 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {r : ℕ}
    {γ : Fin r → AddChar (ZMod N) ℂ}
    (hcover : ∀ χ ∈ spec486 S, χ ∈ spanChars268 γ) :
    ∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
      ‖relCoeff264 S ψ‖ ≤ 1 / 2 := by
  intro ψ hψ
  by_contra hnot
  have hgt := not_le.mp hnot
  have hspec : ψ ∈ spec486 S := by
    rw [mem_spec486]
    exact hgt.le
  exact hψ (hcover ψ hspec)

/-- **Max bound for `2S`, `268` form (ii')**: if `Spec_{1/2}(S) ⊆
spanChars268 γ`, `N` is odd and `S` is nonempty, then every
`ψ ∉ spanChars268 γ` has `‖relCoeff264 (2S) ψ‖ ≤ 1/2`.  (`> 1/2` gives
`2ψ ∈ spec486 S ⊆ spanChars268 γ` by the doubling identity, hence
`ψ ∈ spanChars268 γ` by odd-`N` recovery.) -/
theorem maxRel2S487 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : S.Nonempty) {r : ℕ}
    {γ : Fin r → AddChar (ZMod N) ℂ}
    (hcover : ∀ χ ∈ spec486 S, χ ∈ spanChars268 γ) :
    ∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2 := by
  intro ψ hψ
  by_contra hnot
  have hgt := not_le.mp hnot
  rw [relCoeff264_twoS38_eq487 hNodd hS ψ] at hgt
  have hspec : ψ + ψ ∈ spec486 S := by
    rw [mem_spec486]
    exact hgt.le
  exact hψ (mem_spanChars268_of_add_self_mem487 hNodd (hcover (ψ + ψ) hspec))

/-- **Max bound for `S`, `486` form**: if `Spec_{1/2}(S) ⊆
spanChars486 Γ` then every `ψ ∉ spanChars486 Γ` has
`‖relCoeff264 S ψ‖ ≤ 1/2`. -/
theorem maxRel487_span486 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hcover : ∀ χ ∈ spec486 S, χ ∈ spanChars486 Γ) :
    ∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars486 Γ →
      ‖relCoeff264 S ψ‖ ≤ 1 / 2 := by
  intro ψ hψ
  by_contra hnot
  have hgt := not_le.mp hnot
  have hspec : ψ ∈ spec486 S := by
    rw [mem_spec486]
    exact hgt.le
  exact hψ (hcover ψ hspec)

/-- **Max bound for `2S`, `486` form (ii')**: if `Spec_{1/2}(S) ⊆
spanChars486 Γ`, `N` is odd and `S` is nonempty, then every
`ψ ∉ spanChars486 Γ` has `‖relCoeff264 (2S) ψ‖ ≤ 1/2`. -/
theorem maxRel2S487_span486 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : S.Nonempty)
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hcover : ∀ χ ∈ spec486 S, χ ∈ spanChars486 Γ) :
    ∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars486 Γ →
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2 := by
  intro ψ hψ
  by_contra hnot
  have hgt := not_le.mp hnot
  rw [relCoeff264_twoS38_eq487 hNodd hS ψ] at hgt
  have hspec : ψ + ψ ∈ spec486 S := by
    rw [mem_spec486]
    exact hgt.le
  exact hψ (mem_spanChars486_of_add_self_mem487 hNodd (hcover (ψ + ψ) hspec))

/-! ## §6. Packaged form from `exists_basis486` -/

/-- **Packaged max bounds at the basis `Γ`**: for nonempty `S ⊆ ZMod N`
with `N` odd, there are a dissociated `Γ ⊆ Spec_{1/2}(S)` signed-spanning
the spectrum and an enumeration `γ` of `Γ` (`univ.image γ = Γ`) such that
the spectrum lies in both span forms, and out-of-span characters satisfy
`‖rel_S ψ‖ ≤ 1/2` and `‖rel_{2S} ψ‖ ≤ 1/2` in both span forms.  The
`spanChars486` covering is the corresponding component of
`exists_basis486` (there proved from `SignedSum Γ χ` via
`mem_spanChars486_of_signedSum486`); the `spanChars268 γ` covering is its
transport along `Γ = univ.image γ`. -/
theorem exists_maxRel487 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty) :
    ∃ Γ : Finset (AddChar (ZMod N) ℂ), ∃ r : ℕ,
      ∃ γ : Fin r → AddChar (ZMod N) ℂ,
        Finset.univ.image γ = Γ ∧
        DissociatedSet Γ ∧
        Γ ⊆ spec486 S ∧
        (∀ χ ∈ spec486 S, SignedSum Γ χ) ∧
        (∀ χ ∈ spec486 S, χ ∈ spanChars486 Γ) ∧
        (∀ χ ∈ spec486 S, χ ∈ spanChars268 γ) ∧
        (∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
          ‖relCoeff264 S ψ‖ ≤ 1 / 2) ∧
        (∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
          ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2) ∧
        (∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars486 Γ →
          ‖relCoeff264 S ψ‖ ≤ 1 / 2) ∧
        (∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars486 Γ →
          ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2) := by
  obtain ⟨Γ, hdis, hsub, _, _, _, hsigned, _, _, hspan486, _, _, _⟩ :=
    exists_basis486 hSne
  obtain ⟨r, γ, hγ⟩ := exists_univ_image_eq487 Γ
  have hcover268 : ∀ χ ∈ spec486 S, χ ∈ spanChars268 γ := by
    intro χ hχ
    have hχ486 := hspan486 χ hχ
    rw [← hγ, spanChars486_image_eq_spanChars268487 γ] at hχ486
    exact hχ486
  refine ⟨Γ, r, γ, hγ, hdis, hsub, hsigned, hspan486, hcover268,
    maxRel487 hcover268, maxRel2S487 hNodd hSne hcover268,
    maxRel487_span486 hspan486, maxRel2S487_span486 hNodd hSne hspan486⟩

end Erdos787Analytic.Sub508Maxrel

#print axioms Erdos787Analytic.Sub508Maxrel.relCoeff264_twoS38_eq487
#print axioms Erdos787Analytic.Sub508Maxrel.mem_spanChars268_of_add_self_mem487
#print axioms Erdos787Analytic.Sub508Maxrel.spanChars486_image_eq_spanChars268487
#print axioms Erdos787Analytic.Sub508Maxrel.maxRel487
#print axioms Erdos787Analytic.Sub508Maxrel.maxRel2S487
#print axioms Erdos787Analytic.Sub508Maxrel.maxRel487_span486
#print axioms Erdos787Analytic.Sub508Maxrel.maxRel2S487_span486
#print axioms Erdos787Analytic.Sub508Maxrel.exists_maxRel487
