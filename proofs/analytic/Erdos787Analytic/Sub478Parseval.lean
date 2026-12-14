import Erdos787Analytic.Sub473Coset

/-!
# Sub476 — quotient Parseval for the centred fibre density

Scratch only: `C:\Temp\opencode\sub476_parseval.lean`.
Namespace `Erdos787Analytic.Sub478Parseval`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub476_parseval.lean`.

## Target audited

`Sub473Coset.ParsevalCentred471` (Sub473Coset.lean:338-346), verbatim:

`Σ_{c∈B}(d_c-γd)² = |B|·γd²·α_B·E`,
`d_c = cosetDens471 γ W c`, `γd = |W|/|B|`, `α_B = |B|/|G|`,
`E = centredEnergy471 γ W B
   = Σ_{χ∈spanChars268 γ∖{0}} ‖relCoeff264 W χ - relCoeff264 B χ‖²`,
`B = bohrSet (Finset.univ.image γ) ρ`.

## Verdict (Python-checked, then proved)

The identity is **true with exactly the stated constants under the
intended hypothesis `W ⊆ B`** (and `0 ≤ ρ`, `W` nonempty), and
**false as an unconditional statement for arbitrary `W`**.
For general `W` the correct identity (`parsevalCentred476_general`)
is

  RHS_claimed = LHS  +  |H| · Σ_{q∈Q∖T} (w_q)²,

where `Q = G ⧸ coordKerSubgroup γ`, `H = coordKer γ`,
`T = B.image (mk')` (the `H`-cosets contained in `B`), and
`w_q` is the density of `W` in the `q`-fibre.  The defect term is
`0` iff every fibre outside `B` is `W`-free, i.e. iff `W ⊆ B`
(`B` is `H`-saturated).

Python check (finite groups `(ZMod 2)²`, `ZMod 4,6,8,12`,
`ZMod 8 × ZMod 2`, `ZMod 4 × ZMod 4`; several `γ`, `ρ ∈ {0,0.5,0.9,1,1.5,2}`,
`W = B`, subsamples, singletons, `W = G`, random `W`; 2496 cases total):
1888 cases with `W ⊆ B`: LHS = RHS in all cases (0 failures,
max abs error `4e-15`); the other 608 cases satisfy
`RHS - LHS = |H|·Σ_{q∉T} w_q²` (max abs error `6e-14`).
Off-`B` counterexample: `G = ZMod 6`, `γ = [χ₁]`, `ρ = 0.9`,
`B = {0}`, `W = {1}`: LHS `= 1`, claimed RHS `= 2`
(`γd = 1`, `α_B = 1/6`, `E = 12`), defect `= 1 = |H|·Σ_out w²`.
Also `ZMod 4`, same data: LHS `1`, RHS `2`.
`(ZMod 2)²`, `γ = [χ_{(1,0)}]` (first coordinate), `ρ = 0.5`,
`W = {(1,0)}`: LHS `0.5`, RHS `1`.
`ZMod 8 × ZMod 2`, `γ = [χ₂]`, `ρ = 1`, `W = {(2,1)}`:
LHS `1/6`, RHS `2/3`.
In every Python case with `W ⊄ B`,
`RHS - LHS = |H|·Σ_{q∉T} w_q² ≥ 0` (verified to `1e-7`).

## Proof (`parsevalCentred476`)

Fourier Parseval on the quotient `Q = G ⧸ H` (`fourier_parseval`,
FiniteFourier) applied to the centred pushforward density
`g(q) = (|G|/|W|)·w_q - (|G|/|B|)·b_q`
(`w_q`, `b_q` = fibre densities of `W`, `B`).  Characters of `Q`
pull back bijectively to `spanChars268 γ` (the Sub314 bijection,
reproved here as `image_pull476`), and
`fourierCoeff_Q g ψ = rel_W(pull ψ) - rel_B(pull ψ)`
(`fourierCentred476`); the `ψ = 0` term vanishes, so the Parseval
sum over `Q̂` is exactly `E`.  On fibres in `T`, `b_q = 1`
(saturation) and `g(q) = (|G|/|W|)(w_q - γd)`; off `T`, `b_q = 0`.
Summation over `c ∈ B` counts each `T`-fibre exactly `|H|` times.
Constants: `|Q|·|H| = |G|` gives
`|B|γd²α_B = |W|²/|G| = |H|·|Q|·(|W|/|G|)²`, matching the claim.

Normalisations: `relCoeff264 A χ = fourierCoeff (densityOfSubset A) χ`
(`densityOfSubset A = |G|/|A|` on `A`), i.e.
`relCoeff264 A χ = |A|⁻¹ Σ_{x∈A} conj (χ x)`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub473Coset

namespace Erdos787Analytic.Sub478Parseval

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Fibre densities on the quotient `Q = G ⧸ coordKerSubgroup γ` -/

/-- Density of a finset `A` in the `coordKerSubgroup γ`-coset `q`. -/
noncomputable def fibreDens476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (A : Finset G) (q : G ⧸ coordKerSubgroup γ) : ℝ :=
  ((A.filter (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q)).card : ℝ) /
    ((coordKer γ).card : ℝ)

omit [DecidableEq G] in
theorem pi_eq_iff476 {r : ℕ} (γ : Fin r → AddChar G ℂ) {x c : G} :
    QuotientAddGroup.mk' (coordKerSubgroup γ) x =
        QuotientAddGroup.mk' (coordKerSubgroup γ) c ↔
      x - c ∈ coordKer γ := by
  rw [QuotientAddGroup.mk'_eq_mk']
  have hmem : ∀ z : G, z ∈ coordKer γ ↔ z ∈ coordKerSubgroup γ :=
    fun z => mem_coordKer.trans mem_coordKerSubgroup.symm
  constructor
  · rintro ⟨z, hz, hxz⟩
    rw [hmem]
    have h1 : x - c = -z := by
      rw [← hxz]; abel
    rw [h1]
    exact (coordKerSubgroup γ).neg_mem hz
  · intro h
    rw [hmem] at h
    refine ⟨c - x, ?_, by abel⟩
    have h2 : c - x = -(x - c) := by abel
    rw [h2]
    exact (coordKerSubgroup γ).neg_mem h

theorem cosetDens_eq_fibreDens476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W : Finset G) (c : G) :
    cosetDens471 γ W c =
      fibreDens476 γ W (QuotientAddGroup.mk' (coordKerSubgroup γ) c) := by
  classical
  unfold cosetDens471 fibreDens476
  congr 1
  congr 1
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hxW, hx⟩
    exact ⟨hxW, (pi_eq_iff476 γ).mpr hx⟩
  · rintro ⟨hxW, hx⟩
    exact ⟨hxW, (pi_eq_iff476 γ).mp hx⟩

/-- `B = Bohr(Γ,ρ)` is saturated by `coordKer γ`-cosets. -/
theorem bohr_mem_of_pi_eq476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {x c : G} (hc : c ∈ bohrSet (Finset.univ.image γ) ρ)
    (h : QuotientAddGroup.mk' (coordKerSubgroup γ) x =
      QuotientAddGroup.mk' (coordKerSubgroup γ) c) :
    x ∈ bohrSet (Finset.univ.image γ) ρ := by
  have hK : x - c ∈ coordKerSubgroup γ :=
    mem_coordKerSubgroup.mpr (mem_coordKer.mp ((pi_eq_iff476 γ).mp h))
  have heq : x = c + (x - c) := by abel
  rw [heq]
  exact (Erdos787Analytic.Sub453Coset.bohrSet_add_mem_iff452 hK).mpr hc

theorem card_fibre476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (q : G ⧸ coordKerSubgroup γ) :
    (Finset.univ.filter
      (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q)).card =
      (coordKer γ).card := by
  classical
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (coordKerSubgroup γ) q
  have hset : Finset.univ.filter
        (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x =
          QuotientAddGroup.mk' (coordKerSubgroup γ) c) =
      Finset.univ.filter (fun x => x - c ∈ coordKer γ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact pi_eq_iff476 γ
  rw [hset]
  exact card_coset_filter471 γ c

theorem card_filter_bohr476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {q : G ⧸ coordKerSubgroup γ}
    (hq : q ∈ (bohrSet (Finset.univ.image γ) ρ).image
      (QuotientAddGroup.mk' (coordKerSubgroup γ))) :
    ((bohrSet (Finset.univ.image γ) ρ).filter
      (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q)).card =
      (coordKer γ).card := by
  classical
  obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hq
  have hset : (bohrSet (Finset.univ.image γ) ρ).filter
        (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x =
          QuotientAddGroup.mk' (coordKerSubgroup γ) c) =
      Finset.univ.filter
        (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x =
          QuotientAddGroup.mk' (coordKerSubgroup γ) c) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨bohr_mem_of_pi_eq476 hcB h, h⟩⟩
  rw [hset]
  exact card_fibre476 γ _

theorem fibreDens_bohr_of_mem476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {q : G ⧸ coordKerSubgroup γ}
    (hq : q ∈ (bohrSet (Finset.univ.image γ) ρ).image
      (QuotientAddGroup.mk' (coordKerSubgroup γ))) :
    fibreDens476 γ (bohrSet (Finset.univ.image γ) ρ) q = 1 := by
  classical
  have hHpos : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_coordKer γ⟩
  unfold fibreDens476
  rw [card_filter_bohr476 hq]
  exact div_self hHpos.ne'

omit [Fintype G] [DecidableEq G] in
theorem fibre_empty_of_notMem476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {A : Finset G}
    {q : G ⧸ coordKerSubgroup γ}
    (hq : q ∉ A.image (QuotientAddGroup.mk' (coordKerSubgroup γ))) :
    A.filter (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q) = ∅ := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hxA, hxq⟩
  exact hq (Finset.mem_image.mpr ⟨x, hxA, hxq⟩)

omit [DecidableEq G] in
theorem fibreDens_eq_zero_of_notMem476 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {A : Finset G} {q : G ⧸ coordKerSubgroup γ}
    (hq : q ∉ A.image (QuotientAddGroup.mk' (coordKerSubgroup γ))) :
    fibreDens476 γ A q = 0 := by
  unfold fibreDens476
  rw [fibre_empty_of_notMem476 hq]
  simp

/-! ## §2. Characters of `Q` are exactly `spanChars268 γ` -/

/-- Pullback of quotient characters along `G →+ G ⧸ coordKerSubgroup γ`. -/
noncomputable def pull476 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    AddChar (G ⧸ coordKerSubgroup γ) ℂ → AddChar G ℂ :=
  fun ψ => ψ.compAddMonoidHom (QuotientAddGroup.mk' (coordKerSubgroup γ))

omit [Fintype G] [DecidableEq G] in
theorem pull476_injective {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    Function.Injective (pull476 γ) := by
  intro ψ1 ψ2 hψ
  ext q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (coordKerSubgroup γ) q
  have h := DFunLike.ext_iff.mp hψ x
  exact h

theorem image_pull476 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    Finset.univ.image (pull476 γ) = spanChars268 γ := by
  classical
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_spanChars268]
  constructor
  · rintro ⟨ψQ, rfl⟩
    intro y hy
    have hyK : y ∈ coordKerSubgroup γ :=
      mem_coordKerSubgroup.mpr (mem_coordKer.mp hy)
    have hπy : QuotientAddGroup.mk' (coordKerSubgroup γ) y = 0 := by
      have heq : QuotientAddGroup.mk' (coordKerSubgroup γ) y =
          QuotientAddGroup.mk' (coordKerSubgroup γ) 0 := by
        rw [QuotientAddGroup.mk'_eq_mk']
        exact ⟨-y, (coordKerSubgroup γ).neg_mem hyK, by abel⟩
      exact heq.trans (map_zero _)
    show ψQ (QuotientAddGroup.mk' (coordKerSubgroup γ) y) = 1
    rw [hπy]
    exact ψQ.map_zero_eq_one
  · intro hψ
    refine ⟨charQuotLift ψ (fun x hxK =>
      hψ x (mem_coordKer.mpr (mem_coordKerSubgroup.mp hxK))), ?_⟩
    ext x
    show charQuotLift ψ (fun x hxK =>
      hψ x (mem_coordKer.mpr (mem_coordKerSubgroup.mp hxK)))
        (QuotientAddGroup.mk' (coordKerSubgroup γ) x) = ψ x
    exact charQuotLift_comp_mk ψ _ x

omit [Fintype G] [DecidableEq G] in
theorem pull476_zero {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    pull476 γ 0 = 0 := by
  ext x
  simp [pull476]

/-- Cardinality: `|Q| · |H| = |G|`. -/
theorem cardQ_mul_cardH476 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ)) *
        ((coordKer γ).card : ℝ) = (Fintype.card G : ℝ) := by
  have h1 := Erdos787Analytic.Sub453Coset.card_trans_mul_card452 γ
  have h2 := Erdos787Analytic.Sub453Coset.trans452_card452 γ
  rw [h2] at h1
  exact_mod_cast h1

/-! ## §3. Fourier coefficients on `Q` versus `relCoeff264` -/

theorem rel_eq_fourier_fibre476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    {A : Finset G} (hA : A.Nonempty) (ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ) :
    relCoeff264 A (pull476 γ ψ) =
      (((Fintype.card G : ℝ) / (A.card : ℝ) : ℝ) : ℂ) *
        fourierCoeff (fun q => ((fibreDens476 γ A q : ℝ) : ℂ)) ψ := by
  classical
  set π : G →+ (G ⧸ coordKerSubgroup γ) :=
    QuotientAddGroup.mk' (coordKerSubgroup γ) with hπdef
  have hHposR : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_coordKer γ⟩
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hQposR : (0 : ℝ) < (Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hGposR : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hQH : (Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ) *
      ((coordKer γ).card : ℝ) = (Fintype.card G : ℝ) :=
    cardQ_mul_cardH476 γ
  -- Fibrewise expansion of the `A`-sum.
  have hsum : (∑ x ∈ A, (starRingEnd ℂ) (ψ (π x))) =
      ∑ q, ((A.filter (fun x => π x = q)).card : ℂ) * (starRingEnd ℂ) (ψ q) := by
    calc (∑ x ∈ A, (starRingEnd ℂ) (ψ (π x)))
        = ∑ q, ∑ _x ∈ A.filter (fun x => π x = q), (starRingEnd ℂ) (ψ q) :=
          (Finset.sum_fiberwise' A π (fun q => (starRingEnd ℂ) (ψ q))).symm
      _ = ∑ q, ((A.filter (fun x => π x = q)).card : ℂ) *
            (starRingEnd ℂ) (ψ q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
  have hfib : ∀ q : G ⧸ coordKerSubgroup γ,
      ((fibreDens476 γ A q : ℝ) : ℂ) =
        ((A.filter (fun x => π x = q)).card : ℂ) /
          ((coordKer γ).card : ℂ) := by
    intro q
    unfold fibreDens476
    push_cast
    rfl
  rw [relCoeff264_apply442 hA]
  have hpull : ∀ x : G, (pull476 γ ψ) x = ψ (π x) := fun x => rfl
  simp_rw [hpull]
  rw [hsum]
  unfold fourierCoeff
  simp_rw [hfib]
  have hQHc : (Fintype.card (G ⧸ coordKerSubgroup γ) : ℂ) *
      ((coordKer γ).card : ℂ) = (Fintype.card G : ℂ) := by
    exact_mod_cast hQH
  have hAc : ((A.card : ℂ)) ≠ 0 := by exact_mod_cast hAposR.ne'
  have hQc : ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℂ)) ≠ 0 := by
    exact_mod_cast hQposR.ne'
  have hHc : (((coordKer γ).card : ℂ)) ≠ 0 := by exact_mod_cast hHposR.ne'
  have hGc : ((Fintype.card G : ℂ)) ≠ 0 := by exact_mod_cast hGposR.ne'
  -- Divide the fibre sum by `|H|`.
  have hfactor : (∑ q, (((A.filter (fun x => π x = q)).card : ℂ) /
        ((coordKer γ).card : ℂ)) * (starRingEnd ℂ) (ψ q)) =
      (((coordKer γ).card : ℂ))⁻¹ *
        ∑ q, ((A.filter (fun x => π x = q)).card : ℂ) *
          (starRingEnd ℂ) (ψ q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hfactor]
  push_cast
  field_simp [hAc, hQc, hHc, hGc]
  rw [← hQHc]
  ring

/-! ## §4. Centred density on `Q` and its Fourier coefficients -/

/-- Centred pushforward density on `Q`:
`g(q) = (|G|/|W|)·w_q - (|G|/|B|)·b_q` as a complex cast of a real. -/
noncomputable def centredFibre476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W B : Finset G) : (G ⧸ coordKerSubgroup γ) → ℂ :=
  fun q => (((Fintype.card G : ℝ) / (W.card : ℝ) * fibreDens476 γ W q -
    (Fintype.card G : ℝ) / (B.card : ℝ) * fibreDens476 γ B q : ℝ) : ℂ)

/-- Real form of the centred density. -/
noncomputable def centredReal476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W B : Finset G) (q : G ⧸ coordKerSubgroup γ) : ℝ :=
  (Fintype.card G : ℝ) / (W.card : ℝ) * fibreDens476 γ W q -
    (Fintype.card G : ℝ) / (B.card : ℝ) * fibreDens476 γ B q

theorem fourier_centred476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    {W B : Finset G} (hW : W.Nonempty) (hB : B.Nonempty)
    (ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ) :
    fourierCoeff (centredFibre476 γ W B) ψ =
      relCoeff264 W (pull476 γ ψ) - relCoeff264 B (pull476 γ ψ) := by
  classical
  have hsumg : (∑ q, centredFibre476 γ W B q * (starRingEnd ℂ) (ψ q)) =
      (((Fintype.card G : ℝ) / (W.card : ℝ) : ℝ) : ℂ) *
          (∑ q, ((fibreDens476 γ W q : ℝ) : ℂ) * (starRingEnd ℂ) (ψ q)) -
        (((Fintype.card G : ℝ) / (B.card : ℝ) : ℝ) : ℂ) *
          (∑ q, ((fibreDens476 γ B q : ℝ) : ℂ) * (starRingEnd ℂ) (ψ q)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [centredFibre476]
    push_cast
    ring
  rw [rel_eq_fourier_fibre476 γ hW ψ, rel_eq_fourier_fibre476 γ hB ψ]
  unfold fourierCoeff
  rw [hsumg]
  ring

/-! ## §5. Centred energy as a sum over characters of `Q` -/

theorem centredEnergy_eq_sum_pull476 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    {W B : Finset G} (hW : W.Nonempty) (hB : B.Nonempty) :
    centredEnergy471 γ W B =
      ∑ ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ,
        ‖relCoeff264 W (pull476 γ ψ) - relCoeff264 B (pull476 γ ψ)‖ ^ 2 := by
  classical
  have h0mem : (0 : AddChar G ℂ) ∈ spanChars268 γ :=
    mem_spanChars268.mpr (fun y _ => by simp)
  have hterm0 : ‖relCoeff264 W (0 : AddChar G ℂ) -
      relCoeff264 B (0 : AddChar G ℂ)‖ ^ 2 = 0 := by
    rw [relCoeff264_zero hW, relCoeff264_zero hB]
    norm_num
  have herase : (∑ χ ∈ (spanChars268 γ).erase 0,
        ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2) =
      ∑ χ ∈ spanChars268 γ, ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2 := by
    have h := Finset.sum_erase_add (spanChars268 γ)
      (fun χ => ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2) h0mem
    rw [hterm0, add_zero] at h
    exact h
  calc centredEnergy471 γ W B
      = ∑ χ ∈ (spanChars268 γ).erase 0,
          ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2 := rfl
    _ = ∑ χ ∈ spanChars268 γ,
          ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2 := herase
    _ = ∑ χ ∈ Finset.univ.image (pull476 γ),
          ‖relCoeff264 W χ - relCoeff264 B χ‖ ^ 2 := by rw [image_pull476 γ]
    _ = ∑ ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ,
          ‖relCoeff264 W (pull476 γ ψ) -
            relCoeff264 B (pull476 γ ψ)‖ ^ 2 :=
        Finset.sum_image (fun a _ b _ hab => pull476_injective γ hab)

/-! ## §6. Parseval sum for `g`, split over fibres in/outside `B` -/

theorem sum_norm_centred476 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W : Finset G} (hW : W.Nonempty) :
    (∑ q, ‖centredFibre476 γ W (bohrSet (Finset.univ.image γ) ρ) q‖ ^ 2) =
      (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
        ((∑ q ∈ (bohrSet (Finset.univ.image γ) ρ).image
            (QuotientAddGroup.mk' (coordKerSubgroup γ)),
          (fibreDens476 γ W q -
            (W.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ^ 2) +
        (∑ q ∈ ((bohrSet (Finset.univ.image γ) ρ).image
            (QuotientAddGroup.mk' (coordKerSubgroup γ)))ᶜ,
          (fibreDens476 γ W q) ^ 2)) := by
  classical
  set B : Finset G := bohrSet (Finset.univ.image γ) ρ with hBdef
  set π : G →+ (G ⧸ coordKerSubgroup γ) :=
    QuotientAddGroup.mk' (coordKerSubgroup γ) with hπdef
  set T : Finset (G ⧸ coordKerSubgroup γ) := B.image π with hTdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hCb : (Fintype.card G : ℝ) / (B.card : ℝ) =
      ((Fintype.card G : ℝ) / (W.card : ℝ)) *
        ((W.card : ℝ) / (B.card : ℝ)) := by
    field_simp [hWpos.ne', hBpos.ne']
  have hterm : ∀ q : G ⧸ coordKerSubgroup γ,
      ‖centredFibre476 γ W B q‖ ^ 2 =
        if q ∈ T then
          (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
            (fibreDens476 γ W q - (W.card : ℝ) / (B.card : ℝ)) ^ 2
        else
          (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
            (fibreDens476 γ W q) ^ 2 := by
    intro q
    have hnorm : ‖centredFibre476 γ W B q‖ ^ 2 =
        (centredReal476 γ W B q) ^ 2 := by
      have heq : centredFibre476 γ W B q =
          ((centredReal476 γ W B q : ℝ) : ℂ) := rfl
      rw [heq]
      simp
    by_cases hq : q ∈ T
    · rw [ite_eq_left hq, hnorm]
      have hb1 : fibreDens476 γ B q = 1 := fibreDens_bohr_of_mem476 hq
      show (centredReal476 γ W B q) ^ 2 = _
      unfold centredReal476
      rw [hb1, hCb]
      ring
    · rw [ite_eq_right hq, hnorm]
      have hb0 : fibreDens476 γ B q = 0 :=
        fibreDens_eq_zero_of_notMem476 hq
      show (centredReal476 γ W B q) ^ 2 = _
      unfold centredReal476
      rw [hb0]
      ring
  calc (∑ q, ‖centredFibre476 γ W B q‖ ^ 2)
      = ∑ q, (if q ∈ T then
          (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
            (fibreDens476 γ W q - (W.card : ℝ) / (B.card : ℝ)) ^ 2
        else
          (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
            (fibreDens476 γ W q) ^ 2) :=
        Finset.sum_congr rfl fun q _ => hterm q
    _ = (∑ q ∈ T, (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
            (fibreDens476 γ W q - (W.card : ℝ) / (B.card : ℝ)) ^ 2) +
        (∑ q ∈ Tᶜ, (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
            (fibreDens476 γ W q) ^ 2) := by
        rw [← Finset.sum_add_sum_compl T]
        congr 1
        · exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left hq]
        · exact Finset.sum_congr rfl fun q hq => by
            rw [ite_eq_right (Finset.mem_compl.mp hq)]
    _ = (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2) *
          ((∑ q ∈ T, (fibreDens476 γ W q -
              (W.card : ℝ) / (B.card : ℝ)) ^ 2) +
           (∑ q ∈ Tᶜ, (fibreDens476 γ W q) ^ 2)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]

theorem sum_bohr_cosetDens476 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (W : Finset G) :
    (∑ c ∈ bohrSet (Finset.univ.image γ) ρ,
        (cosetDens471 γ W c -
          (W.card : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ^ 2) =
      ((coordKer γ).card : ℝ) *
        ∑ q ∈ (bohrSet (Finset.univ.image γ) ρ).image
            (QuotientAddGroup.mk' (coordKerSubgroup γ)),
          (fibreDens476 γ W q -
            (W.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ^ 2 := by
  classical
  set B : Finset G := bohrSet (Finset.univ.image γ) ρ with hBdef
  set π : G →+ (G ⧸ coordKerSubgroup γ) :=
    QuotientAddGroup.mk' (coordKerSubgroup γ) with hπdef
  set T : Finset (G ⧸ coordKerSubgroup γ) := B.image π with hTdef
  calc (∑ c ∈ B, (cosetDens471 γ W c -
          (W.card : ℝ) / (B.card : ℝ)) ^ 2)
      = ∑ c ∈ B, (fibreDens476 γ W (π c) -
          (W.card : ℝ) / (B.card : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun c _ => by rw [cosetDens_eq_fibreDens476 γ W c]
    _ = ∑ q ∈ T, ∑ c ∈ B.filter (fun c => π c = q),
          (fibreDens476 γ W (π c) - (W.card : ℝ) / (B.card : ℝ)) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to
          (fun c hc => Finset.mem_image_of_mem π hc) _).symm
    _ = ∑ q ∈ T, ((coordKer γ).card : ℝ) *
          (fibreDens476 γ W q - (W.card : ℝ) / (B.card : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hinner : (∑ c ∈ B.filter (fun c => π c = q),
              (fibreDens476 γ W (π c) - (W.card : ℝ) / (B.card : ℝ)) ^ 2) =
            ∑ _c ∈ B.filter (fun c => π c = q),
              (fibreDens476 γ W q - (W.card : ℝ) / (B.card : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun c hc => by
            rw [(Finset.mem_filter.mp hc).2]
        rw [hinner, Finset.sum_const, card_filter_bohr476 hq, nsmul_eq_mul]
    _ = ((coordKer γ).card : ℝ) *
          ∑ q ∈ T, (fibreDens476 γ W q -
            (W.card : ℝ) / (B.card : ℝ)) ^ 2 :=
        (Finset.mul_sum ..).symm

/-! ## §7. General identity (with defect) and corrected Parseval -/

/-- **General centred quotient Parseval.**  For `0 ≤ ρ`, `B = Bohr(Γ,ρ)`,
`W` nonempty (no inclusion assumed):
`LHS + |H|·Σ_{q∉T} w_q² = |B|·γd²·α_B·E`, with the *same* constants as
Sub473 `ParsevalCentred471`.  The defect term vanishes iff `W ⊆ B`. -/
theorem parsevalCentred476_general {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W : Finset G} (hW : W.Nonempty) :
    (∑ c ∈ bohrSet (Finset.univ.image γ) ρ,
        (cosetDens471 γ W c -
          (W.card : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ^ 2) +
      ((coordKer γ).card : ℝ) *
        ∑ q ∈ ((bohrSet (Finset.univ.image γ) ρ).image
            (QuotientAddGroup.mk' (coordKerSubgroup γ)))ᶜ,
          (fibreDens476 γ W q) ^ 2 =
    ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) *
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ^ 2 *
        (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (Fintype.card G : ℝ)) *
        centredEnergy471 γ W (bohrSet (Finset.univ.image γ) ρ) := by
  classical
  set B : Finset G := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hQpos : (0 : ℝ) < (Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hHpos : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_coordKer γ⟩
  have hE : centredEnergy471 γ W B =
      ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ))⁻¹ *
        ∑ q, ‖centredFibre476 γ W B q‖ ^ 2 := by
    rw [centredEnergy_eq_sum_pull476 γ hW hBne,
      ← fourier_parseval (centredFibre476 γ W B)]
    exact Finset.sum_congr rfl fun ψ _ => by
      rw [fourier_centred476 γ hW hBne ψ]
  have hsumg := sum_norm_centred476 γ hρ hW
  have hLHS := sum_bohr_cosetDens476 γ (ρ := ρ) W
  have hGsubst : (Fintype.card G : ℝ) =
      (Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ) *
        ((coordKer γ).card : ℝ) :=
    (cardQ_mul_cardH476 γ).symm
  have hcoeff : (B.card : ℝ) *
        ((W.card : ℝ) / (B.card : ℝ)) ^ 2 *
        ((B.card : ℝ) / (Fintype.card G : ℝ)) *
        (((Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ))⁻¹ *
          (((Fintype.card G : ℝ) / (W.card : ℝ)) ^ 2)) =
      ((coordKer γ).card : ℝ) := by
    rw [hGsubst]
    field_simp [hWpos.ne', hBpos.ne', hQpos.ne', hHpos.ne',
      mul_ne_zero hQpos.ne' hHpos.ne']
  rw [hLHS, hE, hsumg, ← hBdef]
  set ST : ℝ := ∑ q ∈ B.image
      (QuotientAddGroup.mk' (coordKerSubgroup γ)),
        (fibreDens476 γ W q - (W.card : ℝ) / (B.card : ℝ)) ^ 2 with hSTdef
  set SO : ℝ := ∑ q ∈ (B.image
      (QuotientAddGroup.mk' (coordKerSubgroup γ)))ᶜ,
        (fibreDens476 γ W q) ^ 2 with hSOdef
  linear_combination -(ST + SO) * hcoeff

/-- **Corrected `ParsevalCentred471` (`parsevalCentred476`).**
With exactly Sub473's constants, under the intended hypotheses
`0 ≤ ρ`, `W` nonempty, `W ⊆ B = Bohr(Γ,ρ)`:
`Σ_{c∈B}(d_c-γd)² = |B|·γd²·α_B·E`.
Without `W ⊆ B` this is false in general (defect term in
`parsevalCentred476_general`; Python: `ZMod 6`, `γ=[χ₁]`, `ρ=0.9`,
`W={1}`, `B={0}` gives LHS `1`, RHS `2`). -/
theorem parsevalCentred476 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) :
    ParsevalCentred471 γ (ρ := ρ) W := by
  classical
  set B : Finset G := bohrSet (Finset.univ.image γ) ρ with hBdef
  set π : G →+ (G ⧸ coordKerSubgroup γ) :=
    QuotientAddGroup.mk' (coordKerSubgroup γ) with hπdef
  have hout : (∑ q ∈ (B.image π)ᶜ, (fibreDens476 γ W q) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqT : q ∉ B.image π := Finset.mem_compl.mp hq
    have hqW : q ∉ W.image π := by
      intro hqWim
      obtain ⟨x, hxW, hxq⟩ := Finset.mem_image.mp hqWim
      exact hqT (Finset.mem_image.mpr ⟨x, hWsub hxW, hxq⟩)
    rw [fibreDens_eq_zero_of_notMem476 hqW]
    norm_num
  have hgen := parsevalCentred476_general γ hρ hW
  rw [hout, mul_zero, add_zero] at hgen
  exact hgen

#print axioms fourier_centred476
#print axioms centredEnergy_eq_sum_pull476
#print axioms sum_norm_centred476
#print axioms sum_bohr_cosetDens476
#print axioms parsevalCentred476_general
#print axioms parsevalCentred476

end Erdos787Analytic.Sub478Parseval
