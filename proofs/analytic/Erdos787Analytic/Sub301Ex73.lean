import Erdos787Analytic.Sub295Km89Avg
import Erdos787Analytic.Sub291Km89Stage
import Erdos787Analytic.BohrRegular

/-!
# Sub265 (KM Prop. 8.9 gaps G1 + Ex. 7.3): repaired `hvmid` and the
# Bohr sandwich for the doubled cube

Scratch only: `C:\Temp\opencode\sub265_ex73.lean` (+ report
`C:\Temp\opencode\sub265_ex73.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.

Two gaps in Sub295Km89Avg (`C:\Temp\opencode\sub264_km89avg.md` G1/E):

* **(A) `hvmid` is false at the paper's literal constants**
  (`vᵢ = ⌊(½+δ/2)Nᵢ⌋`, `mᵢ = ⌊δNᵢ/3⌋`, `M = ∏[Nᵢ/2, Nᵢ/2+δNᵢ]`,
  KM main.tex:2482-2483, 2522, 2532): `vᵢ-2mᵢ ≈ (½-δ/6)Nᵢ < Nᵢ/2`.
  Formalised below as `not_hvmid_paper265` (counterexample whenever
  some `δNᵢ > 12`). Repair: shrink the cube to
  `mᵢ' = ⌊δNᵢ/12⌋₊` everywhere (cube, doubled cube, safety).
  `hvmid_of_bounds265` proves `hvmid` from the explicit real bounds
  `Nᵢ/2 + 2mᵢ ≤ vᵢ` and `vᵢ + 2mᵢ ≤ Nᵢ/2 + δNᵢ`, and
  `hvmid_shrunk265` discharges them for the paper `v` and the shrunk
  `m'` whenever `δNᵢ ≥ 3` (the floor loss `1` in `v` is absorbed by
  `δNᵢ/3`). Sub295's packaged theorem is then re-usable verbatim at
  the shrunk cube (`havg_of_niceness34_shrunk265`): niceness (3) must
  be re-derived at `m'`, but its *form* and the `havg` constants
  `2^{-(d+1)}·(3/4)^k` are unchanged. Shrinking also eases safety
  (`shrunkM_safe_margin265`: `4mᵢ'+1 ≤ δNᵢ`) and injectivity room.
  Restricting good pairs to `v+b-b' ∈ M` instead is NOT a valid
  repair (niceness (3) does not control where `A` concentrates
  outside `M`); see `sub265_ex73.md`.

* **(B) Ex. 7.3 (`bohr_interval`, main.tex:1993-1998; applied
  2543-2551): exact equality `doubledCube263 N m = bohrSet Γ ρ` at
  one `ρ` is false in general** — the coordinate chord slices
  `[2sin(πmᵢ/Nᵢ), 2sin(π(mᵢ+1)/Nᵢ))` need not have a common point
  when the `mᵢ/Nᵢ` are merely *approximately* constant, and with
  the *standard* characters the slice is a full interval, which
  cannot equal the parity-gapped doubled set at all. The paper's
  `γᵢ(x) = e^{2πiαᵢxᵢ/Nᵢ}` (`αᵢ = 2⁻¹ mod Nᵢ`) is essential.
  Repair formalised below: with `Γ` the `α`-coordinate characters
  (`gamma265`, via `AddChar.zmodChar` composed with projection and
  multiplication by `αᵢ = ⌊inv2⌋`), chord estimates in both
  directions (`‖e^{2πib/N}-1‖ ≤ 2π|b|/N` above,
  `4|b|/N ≤ ‖e^{2πib/N}-1‖` below via Jordan
  `Real.mul_abs_le_abs_sin`) give a **sandwich**
  `doubledCube(shrunk m) ⊆ Bohr(Γ,ρ) ⊆ doubledCube(⌈ρN/4⌉)`
  (`doubledCube_subset_bohr265`, `bohr_subset_doubledCube265`),
  and applying the in-tree regular-dilate existence
  (`exists_isRegularBohr_dilate`, BohrRegular.lean:807) at
  `ρhi = πδ/3` yields an explicit regular radius
  `ρ' ∈ [πδ/6, πδ/3]` with the sandwich at the *same* `ρ'`
  (`exists_regular_bohr_sandwich265`), `Γ.card = r`
  (`alphaChar265_injective265`), and upper-cube bound
  `⌈ρ'Nᵢ/4⌉ ≤ πδNᵢ/12 + 1 = O(δNᵢ)`.

Caveat (load-bearing, §B of the report): a sandwich does not by
itself discharge Sub295's `hB_eq` (exact equality), which
`prop89_bohr_of_niceness34_264` rewrites the `B⋆B` weight by, nor
does it transport `knormLoc261` under weight replacement. What is
discharged here is the sandwich + regularity package at one `ρ'`;
integrating it still requires either re-deriving `havg` over
`bohrSet Γ ρ'` pairs or choosing the cube from `ρ'` (per-coordinate
chord slices), see the report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub295Km89Avg

namespace Erdos787Analytic.Sub301Ex73

/-! ## §A. `hvmid` from explicit `m`-bounds, and the shrunk cube -/

/-- Paper centre (KM main.tex:2482): `vᵢ = ⌊(½+δ/2)Nᵢ⌋`. -/
noncomputable def paperV265 {r : ℕ} (δ : ℝ) (N : Fin r → ℕ) : Fin r → ℤ :=
  fun i => ⌊(1 / 2 + δ / 2) * (N i : ℝ)⌋

/-- Paper cube radius (KM main.tex:2483): `mᵢ = ⌊δNᵢ/3⌋₊`. -/
noncomputable def paperM265 {r : ℕ} (δ : ℝ) (N : Fin r → ℕ) : Fin r → ℕ :=
  fun i => ⌊δ * (N i : ℝ) / 3⌋₊

/-- Repaired cube radius: `mᵢ' = ⌊δNᵢ/12⌋₊` (shrunk by factor `4`). -/
noncomputable def shrunkM265 {r : ℕ} (δ : ℝ) (N : Fin r → ℕ) : Fin r → ℕ :=
  fun i => ⌊δ * (N i : ℝ) / 12⌋₊

/-- Middle slice of Prop. 8.9's proof (KM main.tex:2522):
`M = ∏ᵢ[Nᵢ/2, Nᵢ/2+δNᵢ]` intersected with `ℤʳ`. (Def. 8.6's
middle slice has a `+1` shift at the left endpoint; for odd `Nᵢ`
the two agree on integers, and this is the `M` Prop. 8.9 uses.) -/
noncomputable def midBox265 {r : ℕ} (δ : ℝ) (N : Fin r → ℕ) :
    Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i =>
    Finset.Icc ⌈(N i : ℝ) / 2⌉ ⌊(N i : ℝ) / 2 + δ * (N i : ℝ)⌋)

theorem mem_midBox265 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ} {z : Fin r → ℤ} :
    z ∈ midBox265 δ N ↔ ∀ i, (N i : ℝ) / 2 ≤ (z i : ℝ) ∧
      (z i : ℝ) ≤ (N i : ℝ) / 2 + δ * (N i : ℝ) := by
  simp only [midBox265, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le,
    Int.le_floor]

/-- **Generic `hvmid` from `m`-bounds** (Sub295's `hvmid` hypothesis
of `havg_of_niceness34_264`/`prop89_bohr_of_niceness34_264`):
`v ± 2m` inside `M` coordinatewise. The hypotheses are exactly the
two real inequalities `Nᵢ/2 + 2mᵢ ≤ vᵢ ≤ Nᵢ/2 + δNᵢ - 2mᵢ`. -/
theorem hvmid_of_bounds265 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ}
    {v : Fin r → ℤ} {m : Fin r → ℕ}
    (hvlo : ∀ i, (N i : ℝ) / 2 + 2 * (m i : ℝ) ≤ (v i : ℝ))
    (hvhi : ∀ i, (v i : ℝ) + 2 * (m i : ℝ) ≤
      (N i : ℝ) / 2 + δ * (N i : ℝ)) :
    ∀ b ∈ cubeBox263 m, ∀ b' ∈ cubeBox263 m,
      v + b - b' ∈ midBox265 δ N := by
  intro b hb b' hb'
  rw [mem_midBox265]
  intro i
  have hbi := (mem_cubeBox263.mp hb) i
  have hb'i := (mem_cubeBox263.mp hb') i
  have heq : (((v + b - b') i : ℤ) : ℝ) =
      (v i : ℝ) + (b i : ℝ) - (b' i : ℝ) := by
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast
    ring
  rw [heq]
  have hbR1 : -(m i : ℝ) ≤ (b i : ℝ) := by
    have h := hbi.1
    exact_mod_cast h
  have hbR2 : (b i : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hbi.2
  have hb'R1 : -(m i : ℝ) ≤ (b' i : ℝ) := by exact_mod_cast hb'i.1
  have hb'R2 : (b' i : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hb'i.2
  constructor <;> linarith [hvlo i, hvhi i]

/-- Real bounds for the paper centre: `a-1 < ⌊a⌋ ≤ a` at
`a = (½+δ/2)Nᵢ`. -/
theorem paperV265_bounds265 {n : ℕ} {δ : ℝ} :
    (1 / 2 + δ / 2) * (n : ℝ) - 1 < ((⌊(1 / 2 + δ / 2) * (n : ℝ)⌋ : ℤ) : ℝ) ∧
      ((⌊(1 / 2 + δ / 2) * (n : ℝ)⌋ : ℤ) : ℝ) ≤
        (1 / 2 + δ / 2) * (n : ℝ) := by
  have h1 := Int.lt_floor_add_one ((1 / 2 + δ / 2) * (n : ℝ))
  have h2 := Int.floor_le ((1 / 2 + δ / 2) * (n : ℝ))
  constructor
  · linarith [h1]
  · exact_mod_cast h2

/-- **Repaired `hvmid` at the shrunk cube** `mᵢ' = ⌊δNᵢ/12⌋₊`:
`hvlo` uses `2m' ≤ δN/6` against `v > (½+δ/2)N - 1` and needs
`δNᵢ ≥ 3` to absorb the floor loss in `v`; `hvhi` uses
`v ≤ (½+δ/2)N` and `2m' ≤ δN/6 ≤ δN/2`. -/
theorem hvmid_shrunk265 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ}
    (hδ0 : 0 ≤ δ) (hlarge : ∀ i, 3 ≤ δ * (N i : ℝ)) :
    ∀ b ∈ cubeBox263 (shrunkM265 δ N), ∀ b' ∈ cubeBox263 (shrunkM265 δ N),
      paperV265 δ N + b - b' ∈ midBox265 δ N := by
  apply hvmid_of_bounds265
  · intro i
    have hv := paperV265_bounds265 (n := N i) (δ := δ)
    have hmle : ((shrunkM265 δ N i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 := by
      apply Nat.floor_le
      exact div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _)) (by norm_num)
    have hvlo' : (paperV265 δ N i : ℝ) >
        (1 / 2 + δ / 2) * (N i : ℝ) - 1 := hv.1
    simp only [paperV265] at hvlo' ⊢
    linarith [hmle, hlarge i, hvlo']
  · intro i
    have hv := paperV265_bounds265 (n := N i) (δ := δ)
    have hmle : ((shrunkM265 δ N i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 := by
      apply Nat.floor_le
      exact div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _)) (by norm_num)
    have hvhi' : ((paperV265 δ N i : ℤ) : ℝ) ≤
        (1 / 2 + δ / 2) * (N i : ℝ) := hv.2
    simp only [paperV265] at hvhi' ⊢
    have hδN0 : (0 : ℝ) ≤ δ * (N i : ℝ) := le_trans (by norm_num) (hlarge i)
    linarith [hmle, hvhi', hδN0]

/-- **The paper's literal constants do NOT satisfy `hvmid`**:
if some `δNᵢ₀ > 12`, taking `b` supported at `i₀` with value `-mᵢ₀`
and `b'` with `+mᵢ₀` gives
`(v+b-b')ᵢ₀ = vᵢ₀ - 2mᵢ₀ ≤ Nᵢ₀/2 - δNᵢ₀/6 + 2 < Nᵢ₀/2`,
outside `M`. (Floor bounds: `v ≤ (½+δ/2)N`, `m > δN/3 - 1`.) -/
theorem not_hvmid_paper265 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ}
    (hδ0 : 0 ≤ δ) (hex : ∃ i, 12 < δ * (N i : ℝ)) :
    ¬ ∀ b ∈ cubeBox263 (paperM265 δ N), ∀ b' ∈ cubeBox263 (paperM265 δ N),
        paperV265 δ N + b - b' ∈ midBox265 δ N := by
  rintro h
  obtain ⟨i0, hi0⟩ := hex
  set m0 : ℕ := paperM265 δ N i0 with hm0def
  set b : Fin r → ℤ := fun j => if j = i0 then -(m0 : ℤ) else 0 with hbdef
  set b' : Fin r → ℤ := fun j => if j = i0 then (m0 : ℤ) else 0 with hb'def
  have hbmem : b ∈ cubeBox263 (paperM265 δ N) := by
    rw [mem_cubeBox263]
    intro j
    by_cases hj : j = i0
    · subst hj
      simp only [hbdef, if_pos rfl]
      constructor <;> simp [hm0def]
    · simp only [hbdef, if_neg hj]
      simp
  have hb'mem : b' ∈ cubeBox263 (paperM265 δ N) := by
    rw [mem_cubeBox263]
    intro j
    by_cases hj : j = i0
    · subst hj
      simp only [hb'def, if_pos rfl]
      constructor <;> simp [hm0def]
    · simp only [hb'def, if_neg hj]
      simp
  have hmid := h b hbmem b' hb'mem
  rw [mem_midBox265] at hmid
  have hlo := (hmid i0).1
  have heq : (((paperV265 δ N + b - b') i0 : ℤ) : ℝ) =
      ((paperV265 δ N i0 : ℤ) : ℝ) - 2 * (m0 : ℝ) := by
    simp only [Pi.add_apply, Pi.sub_apply, hbdef, hb'def, if_pos rfl]
    push_cast
    ring
  rw [heq] at hlo
  have hv := paperV265_bounds265 (n := N i0) (δ := δ)
  have hmgt : δ * (N i0 : ℝ) / 3 - 1 < (m0 : ℝ) := by
    have h := Nat.lt_floor_add_one (δ * (N i0 : ℝ) / 3)
    simp only [hm0def, paperM265] at h ⊢
    linarith [h]
  have hvle : ((paperV265 δ N i0 : ℤ) : ℝ) ≤
      (1 / 2 + δ / 2) * (N i0 : ℝ) := hv.2
  simp only [paperV265] at hvle hlo
  linarith [hlo, hvle, hmgt, hi0]

/-- Shrinking eases Sub291's safety margin: with
`mᵢ' = ⌊δNᵢ/12⌋₊` and `δNᵢ ≥ 3`, `4mᵢ'+1 ≤ δNᵢ/3 + 1 ≤ δNᵢ`
(the hypothesis `hm` of `doubledCube_isSafe288263` at safety
parameter `δ`). -/
theorem shrunkM_safe_margin265 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ}
    (hδ0 : 0 ≤ δ) (hlarge : ∀ i, 3 ≤ δ * (N i : ℝ)) :
    ∀ i, ((4 * shrunkM265 δ N i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ) := by
  intro i
  have hmle : ((shrunkM265 δ N i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 := by
    apply Nat.floor_le
    exact div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _)) (by norm_num)
  have hcast : ((4 * shrunkM265 δ N i + 1 : ℕ) : ℝ) =
      4 * ((shrunkM265 δ N i : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith [hmle, hlarge i]

/-- Safety of the shrunk doubled cube (Sub291
`doubledCube_isSafe288263` at `m'`, margin above). -/
theorem doubledCube_shrunk_isSafe265 {r : ℕ} {N : Fin r → ℕ}
    (hN : ∀ i, 0 < N i) {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 3 ≤ δ * (N i : ℝ))
    {A : Finset (Fin r → ℤ)} (hA : A ⊆ upperBox262 δ N) :
    IsSafe262 A (modMap262 N) (doubledCube263 N (shrunkM265 δ N)) :=
  doubledCube_isSafe288263 hN hδ0 hδle
    (shrunkM_safe_margin265 hδ0.le hlarge) hA

/-- **Sub295 `havg` at the shrunk cube, with `hvmid` discharged**
by `hvmid_shrunk265`. All other inputs are Sub295's verbatim
(`hinj`, localised `hR`, `hcardIm`, `hcardK`, niceness (4) `h4`,
niceness (3) `h3` now at `shrunkM265 δ N` / `paperV265 δ N`, and
`hμd`). This is the exact propagation of the repair: same
conclusion, same constants `2^{-(d+1)}·(3/4)^k`; only the cube in
`h3`/`hinj`/`doubledCube263` shrinks (and `h3` at the smaller cube
is a statement about the configuration in Prop. 8.10's proof that
must be re-established there — smoothing at radius `δN/12` instead
of `δN/3` changes only absolute constants). -/
theorem havg_of_niceness34_shrunk265 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    [∀ i, NeZero (N i)]
    {A₀ : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hinj : Set.InjOn (doubledPt264 N) ↑(cubeBox263 (shrunkM265 δ N)))
    (hR : ∀ z ∈ A₀, z ∈ midBox265 δ N →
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
      ≤ (∑ b ∈ cubeBox263 (shrunkM265 δ N),
          ∑ b' ∈ cubeBox263 (shrunkM265 δ N),
          if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 (shrunkM265 δ N)).card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d)⁻¹ ≤ density261 A₀ (box261 N))
    (hδ0 : 0 ≤ δ) (hlarge : ∀ i, 3 ≤ δ * (N i : ℝ)) :
    ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261
          (translate261 (starDens259 (doubledCube263 N (shrunkM265 δ N)))
            (modMap262 N (paperV265 δ N) + modMap262 N (paperV265 δ N)))
          (fun x => convR260 (densR259 (A₀.image (modMap262 N)))
            (densR259 (A₀.image (modMap262 N))) x - 1) k :=
  havg_of_niceness34_264 (m := shrunkM265 δ N) (v := paperV265 δ N)
    (M := midBox265 δ N) hA₀ hBoxpos hinj (hvmid_shrunk265 hδ0 hlarge)
    hR hcardIm hcardK h4 h3 hμd

/-! ## §B. Ex. 7.3: `α`-characters, chord sandwich, regular dilate -/

/-- Existence of a natural inverse of `2` modulo odd `n > 1`:
`Nat.exists_mul_mod_eq_one_of_coprime` at `(2, n)`. -/
theorem exists_two_mul_mod_eq_one265 {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    ∃ a : ℕ, a < n ∧ (2 * a) % n = 1 := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  obtain ⟨a, ha, hmod⟩ :=
    Nat.exists_mul_mod_eq_one_of_coprime (k := n) (n := 2) hcop hn1
  exact ⟨a, ha, hmod⟩

/-- A chosen natural representative of `2⁻¹ mod n`
(`0` for even `n`, where it is unused). -/
noncomputable def invTwoNat265 (n : ℕ) : ℕ :=
  if h : 1 < n ∧ Odd n then
    Classical.choose (exists_two_mul_mod_eq_one265 h.1 h.2)
  else 0

theorem invTwoNat_spec265 {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    invTwoNat265 n < n ∧ (2 * invTwoNat265 n) % n = 1 := by
  unfold invTwoNat265
  rw [dif_pos ⟨hn1, hodd⟩]
  exact Classical.choose_spec (exists_two_mul_mod_eq_one265 hn1 hodd)

theorem two_mul_invTwoNat_cast265 {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    (2 : ZMod n) * ((invTwoNat265 n : ℕ) : ZMod n) = 1 := by
  have hm := (invTwoNat_spec265 hn1 hodd).2
  have hmod : 2 * invTwoNat265 n ≡ 1 [MOD n] := by
    show (2 * invTwoNat265 n) % n = 1 % n
    rw [hm, Nat.mod_eq_of_lt hn1]
  have hcast : ((2 * invTwoNat265 n : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hcast ⊢
  exact hcast

/-- Prime `≠ 2` gives `1 < n` and odd (niceness (1)). -/
theorem prime_one_lt_and_odd265 {n : ℕ} (hp : Nat.Prime n) (hn2 : n ≠ 2) :
    1 < n ∧ Odd n :=
  ⟨lt_of_lt_of_le (by norm_num) hp.two_le, hp.odd_of_ne_two hn2⟩

/-- The standard character of `ZMod n`:
`x ↦ e^{2πix/n}` via `AddChar.zmodChar` at the primitive root
`Complex.isPrimitiveRoot_exp`. -/
noncomputable def stdChar265 {n : ℕ} [NeZero n] : AddChar (ZMod n) ℂ :=
  AddChar.zmodChar n
    (ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)))
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one

theorem stdChar265_apply {n : ℕ} [NeZero n] (a : ZMod n) :
    stdChar265 (n := n) a =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) ^ a.val := rfl

theorem stdChar265_one {n : ℕ} [NeZero n] (hn1 : 1 < n) :
    stdChar265 (n := n) 1 =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) := by
  haveI : Fact (1 < n) := ⟨hn1⟩
  rw [stdChar265_apply, ZMod.val_one, pow_one]

/-- Exponential form: `stdChar` at an integer cast is
`e^{2πib/n}` (via `AddChar.map_zsmul_eq_zpow` and
`Complex.exp_int_mul`). -/
theorem stdChar265_intCast_exp265 {n : ℕ} [NeZero n] (hn1 : 1 < n) (b : ℤ) :
    stdChar265 (n := n) ((b : ZMod n)) =
      Complex.exp (((2 * Real.pi * (b : ℝ) / (n : ℝ) : ℝ) : ℂ) *
        Complex.I) := by
  have hb : ((b : ZMod n)) = b • (1 : ZMod n) := by simp
  rw [hb, AddChar.map_zsmul_eq_zpow, stdChar265_one hn1,
    ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Chord length: `‖e^{it}-1‖ = 2|sin(t/2)|`. -/
theorem norm_exp_sub_one_eq265 (t : ℝ) :
    ‖Complex.exp (((t : ℂ)) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 =
      2 - 2 * Real.cos t := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.cos_sq_add_sin_sq t
  have hsin : (2 * |Real.sin (t / 2)|) ^ 2 = 2 - 2 * Real.cos t := by
    have h := Real.sin_sq_eq_half_sub (t / 2)
    have hcos : Real.cos (2 * (t / 2)) = Real.cos t := by ring_nf
    rw [hcos] at h
    have habs : |Real.sin (t / 2)| ^ 2 = Real.sin (t / 2) ^ 2 := sq_abs _
    calc (2 * |Real.sin (t / 2)|) ^ 2 = 4 * |Real.sin (t / 2)| ^ 2 := by ring
      _ = 4 * Real.sin (t / 2) ^ 2 := by rw [habs]
      _ = 2 - 2 * Real.cos t := by rw [h]; ring
  calc ‖Complex.exp (((t : ℂ)) * Complex.I) - 1‖
      = Real.sqrt (‖Complex.exp (((t : ℂ)) * Complex.I) - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((2 * |Real.sin (t / 2)|) ^ 2) := by rw [hsq, hsin]
    _ = 2 * |Real.sin (t / 2)| := Real.sqrt_sq (by positivity)

/-- Upper chord bound: `‖stdChar(b)-1‖ ≤ |2πb/n|`
(in-tree `norm_exp_mul_I_sub_one_le`, BohrSets). -/
theorem norm_stdChar_intCast_le265 {n : ℕ} [NeZero n] (hn1 : 1 < n) (b : ℤ) :
    ‖stdChar265 (n := n) ((b : ZMod n)) - 1‖ ≤
      |2 * Real.pi * (b : ℝ) / (n : ℝ)| := by
  rw [stdChar265_intCast_exp265 hn1]
  exact norm_exp_mul_I_sub_one_le _

/-- Lower chord bound (Jordan): for `|b| ≤ n/2`,
`4|b|/n ≤ ‖stdChar(b)-1‖`. This is KM Ex. `bohr_interval`'s
`m/N ≤ ρ/4` direction (`ρ/(2π) ≤ m/N ≤ ρ/4`, main.tex:1997). -/
theorem four_mul_abs_div_le_norm_stdChar265 {n : ℕ} [NeZero n] (hn1 : 1 < n)
    {b : ℤ} (hb : |(b : ℝ)| ≤ (n : ℝ) / 2) :
    4 * |(b : ℝ)| / (n : ℝ) ≤ ‖stdChar265 (n := n) ((b : ZMod n)) - 1‖ := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans (by norm_num) hn1)
  have hhalf : |Real.pi * ((b : ℝ) / (n : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hnR]
    have h1 : |(b : ℝ)| / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
      calc |(b : ℝ)| * 2 ≤ ((n : ℝ) / 2) * 2 :=
            mul_le_mul_of_nonneg_right hb (by norm_num)
        _ = 1 * (n : ℝ) := by ring
    calc Real.pi * (|(b : ℝ)| / (n : ℝ)) ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hj := Real.mul_abs_le_abs_sin (x := Real.pi * ((b : ℝ) / (n : ℝ))) hhalf
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hnR] at hj
  have hfactor : (2 : ℝ) / Real.pi * (Real.pi * (|(b : ℝ)| / (n : ℝ))) =
      2 * (|(b : ℝ)| / (n : ℝ)) := by
    have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    calc (2 : ℝ) / Real.pi * (Real.pi * (|(b : ℝ)| / (n : ℝ)))
        = ((2 : ℝ) / Real.pi * Real.pi) * (|(b : ℝ)| / (n : ℝ)) := by ring
      _ = 2 * (|(b : ℝ)| / (n : ℝ)) := by
          rw [div_mul_cancel₀ (2 : ℝ) hπ]
  rw [hfactor] at hj
  rw [stdChar265_intCast_exp265 hn1, norm_exp_sub_one_eq265]
  have heq2 : (2 * Real.pi * (b : ℝ) / (n : ℝ)) / 2 =
      Real.pi * ((b : ℝ) / (n : ℝ)) := by ring
  rw [heq2]
  have hgoal_eq : 4 * |(b : ℝ)| / (n : ℝ) =
      2 * (2 * (|(b : ℝ)| / (n : ℝ))) := by ring
  rw [hgoal_eq]
  exact mul_le_mul_of_nonneg_left hj (by norm_num)

/-- Every residue mod odd `n` has a representative with
`2|b| ≤ n` (used for the Jordan range `|πb/n| ≤ π/2`). -/
theorem exists_intCast_rep265 {n : ℕ} (hn1 : 1 < n) (hodd : Odd n)
    (z : ZMod n) :
    ∃ b : ℤ, ((b : ZMod n)) = z ∧ 2 * |b| ≤ (n : ℤ) := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨t, ht⟩ := hodd
  have hval : z.val < n := ZMod.val_lt z
  by_cases hk : z.val ≤ t
  · refine ⟨(z.val : ℤ), ?_, ?_⟩
    · push_cast
      exact ZMod.natCast_zmod_val z
    · rw [abs_of_nonneg (by positivity)]
      have hle : 2 * z.val ≤ n := by omega
      exact_mod_cast hle
  · refine ⟨(z.val : ℤ) - (n : ℤ), ?_, ?_⟩
    · push_cast
      rw [ZMod.natCast_zmod_val]
      simp
    · have hb1 : (z.val : ℤ) - (n : ℤ) ≤ 0 := by
        have hle : z.val ≤ n := hval.le
        exact_mod_cast (by omega : (z.val : ℤ) - (n : ℤ) ≤ 0)
      rw [abs_of_nonpos hb1]
      omega

/-- From `‖stdChar(z)-1‖ ≤ ρ` to a small representative:
`|b| ≤ ρn/4` for `z = b mod n` (Jordan direction). -/
theorem exists_int_of_norm_stdChar_le265 {n : ℕ} [NeZero n] (hn1 : 1 < n)
    (hodd : Odd n) {ρ : ℝ} {z : ZMod n}
    (hz : ‖stdChar265 (n := n) z - 1‖ ≤ ρ) :
    ∃ b : ℤ, ((b : ZMod n)) = z ∧ |(b : ℝ)| ≤ ρ * (n : ℝ) / 4 := by
  obtain ⟨b, hbz, hb2⟩ := exists_intCast_rep265 hn1 hodd z
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans (by norm_num) hn1)
  have hbhalfR : |(b : ℝ)| ≤ (n : ℝ) / 2 := by
    have h2r : (2 : ℝ) * |(b : ℝ)| ≤ (n : ℝ) := by
      have h := hb2
      have hcast : ((2 * |b| : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at hcast
      exact hcast
    linarith
  have h4 := four_mul_abs_div_le_norm_stdChar265 hn1 hbhalfR
  rw [hbz] at h4
  have hle : 4 * |(b : ℝ)| / (n : ℝ) ≤ ρ := le_trans h4 hz
  refine ⟨b, hbz, ?_⟩
  rw [div_le_iff₀ hnR] at hle
  linarith

/-- The paper's coordinate character at `i` (main.tex:2543-2546):
`γᵢ(x) = e^{2πiαᵢxᵢ/Nᵢ}`, `αᵢ` = (chosen representative of)
`2⁻¹ mod Nᵢ`, i.e. `stdChar` mul-shifted by `αᵢ` and composed
with the `i`-th projection. -/
noncomputable def alphaChar265 {r : ℕ} (N : Fin r → ℕ) [∀ i, NeZero (N i)]
    (i : Fin r) : AddChar (∀ j, ZMod (N j)) ℂ :=
  ((stdChar265 (n := N i)).mulShift
    (((invTwoNat265 (N i) : ℕ) : ZMod (N i)))).compAddMonoidHom
    (Pi.evalAddMonoidHom (fun j => ZMod (N j)) i)

theorem alphaChar265_apply {r : ℕ} (N : Fin r → ℕ) [∀ i, NeZero (N i)]
    (i : Fin r) (x : ∀ j, ZMod (N j)) :
    alphaChar265 N i x =
      stdChar265 (n := N i)
        (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) * x i) := by
  simp [alphaChar265, Pi.evalAddMonoidHom_apply]

/-- `αᵢ·(2b) = b` in `ZMod n`, and the resulting upper chord bound
for the `α`-character at a doubled point. -/
theorem alphaChar_coord_doubled_norm_le265 {n : ℕ} [NeZero n] (hn1 : 1 < n)
    (hodd : Odd n) (b : ℤ) :
    ‖stdChar265 (n := n)
        (((invTwoNat265 n : ℕ) : ZMod n) * ((2 * b : ℤ) : ZMod n)) - 1‖ ≤
      |2 * Real.pi * (b : ℝ) / (n : ℝ)| := by
  have h2a := two_mul_invTwoNat_cast265 hn1 hodd
  have hcast : ((invTwoNat265 n : ℕ) : ZMod n) * ((2 * b : ℤ) : ZMod n) =
      ((b : ℤ) : ZMod n) := by
    calc ((invTwoNat265 n : ℕ) : ZMod n) * ((2 * b : ℤ) : ZMod n)
        = ((2 : ZMod n) * ((invTwoNat265 n : ℕ) : ZMod n)) *
          ((b : ℤ) : ZMod n) := by push_cast; ring
      _ = ((b : ℤ) : ZMod n) := by rw [h2a, one_mul]
  rw [hcast]
  exact norm_stdChar_intCast_le265 hn1 b

/-- The frequency set `Γ = {γᵢ}` of Ex. 7.3 / Prop. 8.9. -/
noncomputable def gamma265 {r : ℕ} (N : Fin r → ℕ) [∀ i, NeZero (N i)] :
    Finset (AddChar (∀ i, ZMod (N i)) ℂ) :=
  Finset.univ.image (alphaChar265 N)

theorem mem_gamma265 {r : ℕ} {N : Fin r → ℕ} [∀ i, NeZero (N i)]
    {γ : AddChar (∀ i, ZMod (N i)) ℂ} :
    γ ∈ gamma265 N ↔ ∃ i, alphaChar265 N i = γ := by
  simp [gamma265]

theorem alphaChar265_mem_gamma265 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)] (i : Fin r) :
    alphaChar265 N i ∈ gamma265 N :=
  mem_gamma265.mpr ⟨i, rfl⟩

/-- The `γᵢ` are distinct (rank `#Γ = r`, E4): evaluate at the
basis vector `Pi.single i 1`; there `γⱼ = 1` for `j ≠ i` while
`γᵢ = ζᵢ^{αᵢ} ≠ 1` since `0 < αᵢ < Nᵢ` and `ζᵢ` is primitive. -/
theorem alphaChar265_injective265 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2) :
    Function.Injective (alphaChar265 N) := by
  intro i j hij
  by_contra hne
  have hpi := hprime i
  obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 hpi.1 hpi.2
  have hspeci := invTwoNat_spec265 hn1 hodd
  have hpos : 0 < invTwoNat265 (N i) := by
    by_contra hc
    push_neg at hc
    have h0 : invTwoNat265 (N i) = 0 := by omega
    rw [h0] at hspeci
    simp at hspeci
  have hne1 : alphaChar265 N i (Pi.single i (1 : ZMod (N i))) ≠ 1 := by
    rw [alphaChar265_apply]
    simp only [Pi.single_eq_same, mul_one]
    rw [stdChar265_apply, ZMod.val_natCast_of_lt hspeci.1]
    intro hζ
    have hdvd := ((Complex.isPrimitiveRoot_exp (N i)
      (NeZero.ne (N i))).pow_eq_one_iff_dvd _).mp hζ
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have heq1 : alphaChar265 N j (Pi.single i (1 : ZMod (N i))) = 1 := by
    rw [alphaChar265_apply, Pi.single_eq_of_ne (Ne.symm hne)]
    simp
  have hcon := congrArg
    (fun ψ : AddChar (∀ k, ZMod (N k)) ℂ => ψ (Pi.single i (1 : ZMod (N i))))
    hij
  rw [heq1] at hcon
  exact hne1 hcon

theorem gamma265_card265 {r : ℕ} {N : Fin r → ℕ} [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2) :
    (gamma265 N).card = r := by
  rw [gamma265, Finset.card_image_of_injective _ (alphaChar265_injective265 hprime),
    Finset.card_univ, Fintype.card_fin]

/-- Lower sandwich inclusion: if `ρ` dominates every coordinate
chord `2πmᵢ/Nᵢ`, the doubled cube lies in `Bohr(Γ,ρ)`. -/
theorem doubledCube_subset_bohr265 {r : ℕ} {N m : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2) {ρ : ℝ}
    (hcoord : ∀ i, 2 * Real.pi * (m i : ℝ) / (N i : ℝ) ≤ ρ) :
    doubledCube263 N m ⊆ bohrSet (gamma265 N) ρ := by
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_bohrSet]
  intro γ hγ
  obtain ⟨i, rfl⟩ := mem_gamma265.mp hγ
  rw [alphaChar265_apply]
  obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
  have hbi := (mem_cubeBox263.mp hb) i
  have hnormle : ‖stdChar265 (n := N i)
        (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) *
          (modMap262 N (fun j => 2 * b j)) i) - 1‖ ≤
      |2 * Real.pi * (b i : ℝ) / (N i : ℝ)| := by
    simp only [modMap262]
    exact alphaChar_coord_doubled_norm_le265 hn1 hodd (b i)
  refine le_trans hnormle ?_
  have hnR : (0 : ℝ) < (N i : ℝ) := by
    exact_mod_cast (hprime i).1.pos
  have hbabs : |(b i : ℝ)| ≤ (m i : ℝ) := by
    rw [abs_le]
    constructor
    · have h := hbi.1
      have hcast : (-(m i : ℤ) : ℝ) ≤ (b i : ℝ) := by exact_mod_cast h
      push_cast at hcast
      linarith
    · exact_mod_cast hbi.2
  have heqabs : |2 * Real.pi * (b i : ℝ) / (N i : ℝ)| =
      2 * Real.pi * |(b i : ℝ)| / (N i : ℝ) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos hnR]
  rw [heqabs]
  have hnum : 2 * Real.pi * |(b i : ℝ)| ≤ 2 * Real.pi * (m i : ℝ) :=
    mul_le_mul_of_nonneg_left hbabs
      (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hdiv := mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hnR.le)
  refine le_trans ?_ (hcoord i)
  simpa [div_eq_mul_inv, mul_assoc] using hdiv

/-- Upper cube radius from `ρ`: `⌈ρNᵢ/4⌉₊` (Jordan constant `4`). -/
noncomputable def bohrUpperM265 {r : ℕ} (ρ : ℝ) (N : Fin r → ℕ) : Fin r → ℕ :=
  fun i => ⌈ρ * (N i : ℝ) / 4⌉₊

/-- Upper sandwich inclusion: `Bohr(Γ,ρ)` lies in the doubled
cube of radius `⌈ρNᵢ/4⌉₊`. Coordinatewise: `‖γᵢ(y)-1‖ ≤ ρ`
gives, for `z = αᵢyᵢ`, a representative `b` with `|b| ≤ ρNᵢ/4`
(Jordan), and `yᵢ = 2b` since `2αᵢ = 1`. -/
theorem bohr_subset_doubledCube265 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2) {ρ : ℝ} :
    bohrSet (gamma265 N) ρ ⊆ doubledCube263 N (bohrUpperM265 ρ N) := by
  intro y hy
  have hcoord : ∀ i, ∃ b : ℤ,
      ((b : ZMod (N i))) =
        (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) * y i) ∧
      |(b : ℝ)| ≤ ρ * (N i : ℝ) / 4 := by
    intro i
    obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
    have hnorm := mem_bohrSet.mp hy (alphaChar265 N i)
      (alphaChar265_mem_gamma265 i)
    rw [alphaChar265_apply] at hnorm
    exact exists_int_of_norm_stdChar_le265 hn1 hodd hnorm
  choose b hbz hbabs using hcoord
  have hbmem : b ∈ cubeBox263 (bohrUpperM265 ρ N) := by
    rw [mem_cubeBox263]
    intro i
    have hleR : |(b i : ℝ)| ≤ ((bohrUpperM265 ρ N i : ℕ) : ℝ) :=
      le_trans (hbabs i) (Nat.le_ceil _)
    have hleZ : |b i| ≤ ((bohrUpperM265 ρ N i : ℕ) : ℤ) := by
      have hcast : ((|b i| : ℤ) : ℝ) ≤
          (((bohrUpperM265 ρ N i : ℕ) : ℤ) : ℝ) := by
        push_cast
        exact hleR
      exact_mod_cast hcast
    exact abs_le.mp hleZ
  refine Finset.mem_image.mpr ⟨b, hbmem, ?_⟩
  funext i
  obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
  have h2a := two_mul_invTwoNat_cast265 hn1 hodd
  show (modMap262 N (fun j => 2 * b j)) i = y i
  simp only [modMap262]
  calc (((2 * b i : ℤ) : ZMod (N i)))
      = (2 : ZMod (N i)) * ((b i : ZMod (N i))) := by push_cast; ring
    _ = (2 : ZMod (N i)) *
        ((((invTwoNat265 (N i) : ℕ) : ZMod (N i)) * y i)) := by
        rw [hbz i]
    _ = ((2 : ZMod (N i)) *
        (((invTwoNat265 (N i) : ℕ) : ZMod (N i)))) * y i := by ring
    _ = y i := by rw [h2a, one_mul]

/-- **Regular sandwich at one radius** (the repaired Ex. 7.3
package): for the shrunk cube `mᵢ' = ⌊δNᵢ/12⌋₊` and `δ ≤ 1/2`,
some `ρ' ∈ [πδ/6, πδ/3]` has `IsRegularBohr Γ ρ'` (in-tree `100r`
form, for `Γ = gamma265 N` of card `r`), and
`doubledCube(shrunk m) ⊆ Bohr(Γ,ρ') ⊆ doubledCube(⌈ρ'N/4⌉)`
with `⌈ρ'Nᵢ/4⌉ ≤ πδNᵢ/12 + 1`. Lower inclusion:
`2πmᵢ'/Nᵢ ≤ πδ/6 ≤ ρ'`; regularity: in-tree dilate existence at
`ρhi = πδ/3 ≤ 2`. -/
theorem exists_regular_bohr_sandwich265 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) :
    ∃ ρ' : ℝ, Real.pi * δ / 6 ≤ ρ' ∧ ρ' ≤ Real.pi * δ / 3 ∧
      IsRegularBohr (gamma265 N) ρ' ∧
      doubledCube263 N (shrunkM265 δ N) ⊆ bohrSet (gamma265 N) ρ' ∧
      bohrSet (gamma265 N) ρ' ⊆
        doubledCube263 N (bohrUpperM265 ρ' N) ∧
      (∀ i, ((bohrUpperM265 ρ' N i : ℕ) : ℝ) ≤
        Real.pi * δ * (N i : ℝ) / 12 + 1) ∧
      (gamma265 N).card = r := by
  set ρhi : ℝ := Real.pi * δ / 3 with hρhidef
  have hρhi_pos : 0 < ρhi := by
    rw [hρhidef]
    positivity
  have hρhi_le2 : ρhi ≤ 2 := by
    have hpiδ : Real.pi * δ ≤ Real.pi * (1 / 2) :=
      mul_le_mul_of_nonneg_left hδle Real.pi_pos.le
    have hπ4 : Real.pi < 4 := Real.pi_lt_four
    rw [hρhidef]
    linarith [hpiδ, hπ4, Real.pi_pos]
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg⟩ :=
    exists_isRegularBohr_dilate (Γ := gamma265 N) (ρ := ρhi)
      hρhi_pos hρhi_le2
  have hρ'ge : Real.pi * δ / 6 ≤ ρ' := by
    have heq : ρhi / 2 = Real.pi * δ / 6 := by rw [hρhidef]; ring
    linarith [hρ'lo, heq]
  have hρ'le : ρ' ≤ Real.pi * δ / 3 := by
    rw [← hρhidef]
    exact hρ'hi
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'ge
  have hcoord : ∀ i, 2 * Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) /
      (N i : ℝ) ≤ ρ' := by
    intro i
    have hnR : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast (hprime i).1.pos
    have hmle : ((shrunkM265 δ N i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 := by
      apply Nat.floor_le
      exact div_nonneg (mul_nonneg hδ0.le (Nat.cast_nonneg _)) (by norm_num)
    refine le_trans ?_ hρ'ge
    rw [div_le_iff₀ hnR]
    have hmul : 2 * Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) ≤
        2 * Real.pi * (δ * (N i : ℝ) / 12) :=
      mul_le_mul_of_nonneg_left hmle (by positivity)
    have heq : 2 * Real.pi * (δ * (N i : ℝ) / 12) =
        Real.pi * δ / 6 * (N i : ℝ) := by ring
    linarith [hmul, heq]
  refine ⟨ρ', hρ'ge, hρ'le, hreg,
    doubledCube_subset_bohr265 hprime hcoord,
    bohr_subset_doubledCube265 hprime, ?_, gamma265_card265 hprime⟩
  intro i
  have hnRnn : (0 : ℝ) ≤ (N i : ℝ) / 4 := by positivity
  have hmul : ρ' * ((N i : ℝ) / 4) ≤ (Real.pi * δ / 3) * ((N i : ℝ) / 4) :=
    mul_le_mul_of_nonneg_right hρ'le hnRnn
  have heq1 : ρ' * (N i : ℝ) / 4 = ρ' * ((N i : ℝ) / 4) := by ring
  have heq2 : (Real.pi * δ / 3) * ((N i : ℝ) / 4) =
      Real.pi * δ * (N i : ℝ) / 12 := by ring
  have hceil : ((bohrUpperM265 ρ' N i : ℕ) : ℝ) <
      ρ' * (N i : ℝ) / 4 + 1 := by
    apply Nat.ceil_lt_add_one
    positivity
  simp only [bohrUpperM265] at hceil ⊢
  linarith [hceil.le, hmul, heq1, heq2]

end Erdos787Analytic.Sub301Ex73

#print axioms Erdos787Analytic.Sub301Ex73.hvmid_shrunk265
#print axioms Erdos787Analytic.Sub301Ex73.not_hvmid_paper265
#print axioms Erdos787Analytic.Sub301Ex73.havg_of_niceness34_shrunk265
#print axioms Erdos787Analytic.Sub301Ex73.exists_regular_bohr_sandwich265
#print axioms Erdos787Analytic.Sub301Ex73.gamma265_card265
