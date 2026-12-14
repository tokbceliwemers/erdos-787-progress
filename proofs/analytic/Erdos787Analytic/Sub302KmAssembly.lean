import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub281Km6
import Erdos787Analytic.Sub288Km8
import Erdos787Analytic.Sub291Km89Stage
import Erdos787Analytic.Sub294Km810
import Erdos787Analytic.Sub295Km89Avg
import Erdos787Analytic.Sub296SandersRel
import Erdos787Analytic.Sub297OneStep
import Erdos787Analytic.Sub298CrootSisask

/-!
# Sub265: assembly of KMInput230 from the five remaining named inputs

Scratch only: `C:\Temp\opencode\sub265_kmassembly.lean`
(+ report `C:\Temp\opencode\sub265_kmassembly.md`). No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`.
No `sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub265_kmassembly.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Verbatim target (`Sub230KMHp1.KMInput230`, Sub230KMHp1.lean:85-89)

```
def KMInput230 (C230 : ℝ) : Prop :=
  ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
    (T.card : ℝ) ^ 2
      * Real.exp (-(C230 * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
    ≤ midRepInt T
```

**Warning (proved below, `not_kmInput230265`):** as literally stated this
is false for every `C`: at `M = 1`, `T = {0,1}` the log is `log 1 = 0`, the
left side is `4`, and `midRepInt {0,1} = 2`. The form actually used in
Sub230's application (representatives of `S ⊆ ZMod N`, so `|T| ≤ N = M`)
and the form proved here is the restriction `KMInput230le265` below
(`T.card ≤ M`, equivalently `log (2M/|T|) ≥ log 2`). The full literal form
is recovered in `kmInput230_full_of_inputs265` modulo the (unsatisfiable)
edge hypothesis for `T.card > M`.

## Assembly chain

`[0,M]` density `2^{-d0}` --(B2 Prop. 8.10)--> one §6 step (many
3-progs, or nice/direct increment; nice branch: `havg_of_niceness34_264`
(Sub295) + `prop89_transport262` (Sub288, inside Sub295's Bohr
corollary) + Lem. 8.4 via Sub291 `stage1_and_stage2_of_isRegular263` +
Sub288 `lemma84_of_inputs262` (the Sub294/Sub291 wrappers
`nice_then_increment810`/`prop89_then_lemma84_of_stage12_263` carry an
explicit `[Fintype H]`, unavailable at `H = ℤ^{r'}`; reproved inline in
`step265`) modulo stage 3 from `Ss51Output264` (Sub298
`exists_km85_of_ss51_output264`, conclusion fed through bridge B3) +
`SuccMinData264` (Sub297 `prop77_of_succMin264`, likewise through B3);
unified factor `1+2^{-10}` by Sub294 `factor_unified810`)
--(dependent-choice chain + Sub294 `exists_terminal810` at
`γ = 1/1024`, `c = 8`)--> terminal many-progressions bound
`r_n^{-Cprog r_n} μ_n |A_n|²` (spread case by the step contrapositive)
--(size/rank/step accounting, `loss_bound265` + `final_arith265`)-->
`|T|² exp(-(Cexpl265 · (log (2M/|T|))¹²)) ≤ midRepInt T` with
`Cexpl265 = C0total265 · 531441 / (log 2)¹¹` (the `4096·C₀·(ln 2)⁻¹¹`
shape: `531441 = 3¹²` from `d0+2 ≤ 3·log(2M/|T|)/log 2`, one factor
`log 2` from `2^{-x} = exp(-x log 2)`).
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

namespace Erdos787Analytic.Sub302KmAssembly

/-! ## §0. The corrected target and the falsity of the literal form -/

/-- **Corrected KM input**: `KMInput230` restricted to `T.card ≤ M`
(the range where `log (2M/|T|) ≥ log 2`; this holds for the
representative sets in Sub230's application, whose card is `≤ N = M`). -/
def KMInput230le265 (C : ℝ) : Prop :=
  ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
    T.card ≤ M →
    (T.card : ℝ) ^ 2
      * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
    ≤ midRepInt T

/-- `KMInput230 C` implies the corrected form (restriction). -/
theorem KMInput230le265_of_KMInput230 {C : ℝ} (h : KMInput230 C) :
    KMInput230le265 C :=
  fun M T hsub hpos _ => h M T hsub hpos

/-- **The literal `KMInput230 C` is false for every `C`**: at `M = 1`,
`T = {0,1} ⊆ [0,1]`, `log (2M/|T|) = log 1 = 0`, so the left side is
`|T|² = 4` for every `C`, while `midRepInt {0,1} = 2` (only the diagonal
triples `(0,0,0)`, `(1,1,1)` satisfy `a+b = 2z`). -/
theorem not_kmInput230265 (C : ℝ) : ¬ KMInput230 C := by
  intro hKM
  have hsub : ({0, 1} : Finset ℤ) ⊆ Finset.Icc (0 : ℤ) (1 : ℤ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  have hcard : ({0, 1} : Finset ℤ).card = 2 := by norm_num
  have h := hKM 1 {0, 1} hsub (by simp [hcard])
  have hmid : midRepInt ({0, 1} : Finset ℤ) = 2 := by
    have hcard2 : ((({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)
        ×ˢ ({0, 1} : Finset ℤ)).filter
        (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card = 2 := by decide
    unfold midRepInt
    rw [hcard2]
    norm_num
  rw [hcard, hmid] at h
  have hlog : Real.log (2 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 0 := by norm_num
  rw [hlog] at h
  norm_num at h

/-! ## §1. The hypothesis record

Five named inputs (N1--N5 in the report):
* N1 `hSuccMin` — `Nonempty (SuccMinData264 Γ.card Γ)` (Sub297 gap:
  Minkowski successive minima; primitivity normalisation as in
  Sub297OneStep.lean:105-113). Discharger: successor-minima subagent.
* N2 `hB1ss51` — the `Ss51Output264` ∀-params form of Sub298
  (Schoen--Sisask Thm 5.1 at tree normalization), with density-exponent
  bound `Dexp ≤ Css·(Dpar+2)^6`, fed by `hRel` (bridge B1).
  Discharger: Schoen--Sisask sampler subagent modulo Sub296.
* N3 `hRel` — `∃ c₀ c₁ > 0, RelTransfer264 c₀ c₁` (Sub296 §G target:
  Bohr-relative Sanders transfer). Discharger: Sanders-relative subagent.
* N4 `hEx73` — Ex. 7.3 sandwich in the exact form consumed by Sub295
  (`doubledCube263 Ns' m = bohrSet Γ ρ`, regularity at the same `ρ`,
  `Γ.card ≤ r'`). Discharger: Example 7.3 identification subagent.
* N5 `hRepair` — the `hvmid`-repair package of Sub295's gaps
  (`hinj`, `hvmid`, `hR`, `hcardIm`, `hm`, repaired `h3`): with the paper
  constants `mᵢ = ⌊δNᵢ/3⌋₊` the assertion `v+b-b' ∈ M` is false
  (Sub295Km89Avg.lean:391-395), so the repair repackages niceness at
  repaired `(v, m, M, δ')`. Discharger: Prop. 8.10 proof subagent
  (prime subcube `pᵢ ∈ [δNᵢ/2, δNᵢ]`, Markov pruning) + Sub288
  `modEq_add_eq_of_mid262` for `hR`.

Bridges (B1--B4 in the report):
* B1 `hB1ss51` (above; its discharger consumes N3).
* B2 `hProp810` — KM Prop. 8.10 as `Prop810Outcome810` (Sub294 §3 def)
  at `ε = 1/512` with record constants `Cprog`, `Csize`.
  Discharger: Prop. 8.10 subagent (Sub294 §3 gaps G1: prime choice,
  subcube restriction via Sub281 `exists_localDensity_ge261`, smoothing).
* B3 `hB3stage3` — stage-3 assembly of Lem. 8.4: from the
  `exists_km85_of_ss51_output264` (Sub298) ∀-output, the
  `prop77_of_succMin264` (Sub297) ∀-output, the Ss51 ∀-input and
  `RelTransfer264`, produce `Stage3Input810` (Sub294 §5 verbatim) with
  explicit rank/size bounds. This is where the ambient mismatch
  `ZMod (∏Nᵢ)` (Prop. 7.7, cyclic) vs `∏ ZMod Nᵢ` (stage 3, CRT for
  distinct primes), the `Stage3AssemblyGap810` doubling/averaging
  (Sub294 §6, gaps G3a--G3d), and the D263 budget (Sub292 `km_budget263`
  + Sub298 `D263_le_ds_form264`) are discharged. The rank bound
  `rbound ≤ Γ.card + K63·(d0+2)^8` uses `hK63ge` (`K63 ≥ 512·Css+16`)
  to absorb `4·D263` with `D263 ≤ 2·Css·(Dpar+2)^6 + 4 log 2`.
* B4 `hNextPack` — packaging of the Lem. 8.4 nice-branch output as the
  next `ℤ^R`-box configuration (Ex. 7.12 labelling homomorphism +
  safety pullback; Sub294 §4 gap). Gives density equality, card
  equality and midpoint-count monotonicity.
-/
structure KmInputs265 (K63 : ℕ) (Cprog Csize C10 Cd2 Cr Css : ℝ) where
  hCprog : 0 ≤ Cprog
  hCsize : 0 ≤ Csize
  hC10 : 0 ≤ C10
  hCd2 : 0 ≤ Cd2
  hCr : 0 ≤ Cr
  hCss : 0 ≤ Css
  hK63ge : 512 * Css + 16 ≤ (K63 : ℝ)
  /-- N3: Bohr-relative Sanders transfer (Sub296 `RelTransfer264`),
  existential over the absolute constants `c₀, c₁ > 0`. -/
  hRel : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ RelTransfer264 (G := G) c₀ c₁
  /-- N1: successive-minima data exists (Sub297 `SuccMinData264`),
  for every nonempty frequency set `Γ` with a primitive character
  (`addOrderOf γ = N` for some `γ ∈ Γ`; the primitivity normalisation
  of Sub297OneStep.lean:107-112, without which `hprod` is false). -/
  hSuccMin : ∀ {N : ℕ} [NeZero N] {Γ : Finset (AddChar (ZMod N) ℂ)},
    Γ.Nonempty → (∃ γ ∈ Γ, addOrderOf γ = N) →
    Nonempty (SuccMinData264 Γ.card Γ)
  /-- B1/N2: `Ss51Output264` (Sub298CrootSisask.lean:278-287) in
  ∀-params form, with density-exponent bound, from `RelTransfer264`.
  Parameter side conditions are those making the Schoen--Sisask
  density `exp(-O(ε⁻²k²·log(2/η)·log(2K)))` (Sub292 `km_budget263`
  hypotheses) at most `Css·(Dpar+2)^6`: `k ≤ Dpar+2`,
  `ε ≥ 1/(Dpar+2)`, doubling `K ≤ 2^Dpar`, `η ≥ 2^{-Dpar}`. -/
  hB1ss51 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (hRelG : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ RelTransfer264 (G := G) c₀ c₁)
      {Γ₀ : Finset (AddChar G ℂ)} {ρ0 : ℝ} {A M L : Finset G} {k : ℕ}
      {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ₀ ρ0 → 0 < (Γ₀.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A) (M := M) (L := L) k ε Dexp
  /-- B2: KM Prop. 8.10 (`obtaining-nice-config`) at `ε = 1/512`, as
  Sub294's `Prop810Outcome810` (Sub294Km810.lean:294-307): either many
  3-progressions with constant `Cprog`, or a Freiman-2 relabelling with
  size retention constant `Csize` and a nice (Def. 8.8, `IsNice810`)
  or directly incremented image. -/
  hProp810 : ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      1 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) Cprog Csize
  /-- N4: Ex. 7.3 sandwich, exact form consumed by Sub295
  (`havg` needs `hB_eq`, stage 1 needs `hreg` at the same `ρ`):
  the doubled cube is a regular Bohr set of rank `≤ r'`. -/
  hEx73 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)] {m : Fin r' → ℕ},
      (∀ i, 0 < Ns' i) →
      ∃ (Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ : ℝ),
        doubledCube263 Ns' m = bohrSet Γ ρ ∧ IsRegularBohr Γ ρ ∧
        1 ≤ Γ.card ∧ (Γ.card : ℝ) ≤ (r' : ℝ) ∧ 0 < ρ ∧ ρ ≤ 1
  /-- N5: `hvmid`-repair package (Sub295Km89Avg.lean §5 gaps):
  from a nice configuration (Def. 8.8 with paper constants) produce
  repaired `(v, m, M, δ')` satisfying exactly the hypotheses of
  `havg_of_niceness34_264`/`prop89_bohr_of_niceness34_264` that are
  not in-tree: cube injectivity `hinj`, middle-slice containment
  `hvmid`, localised representation preservation `hR`, image card
  `hcardIm`, safety size `hm` with `A₀ ⊆ upperBox262 δ'`, modMap
  injectivity on `A₀`, and the repaired averaging bound `h3`. -/
  hRepair : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} {A₀ : Finset (Fin r' → ℤ)}
      {δ : ℝ}, IsNice810 δ Ns' A₀ →
      ∃ (v : Fin r' → ℤ) (m : Fin r' → ℕ) (M : Finset (Fin r' → ℤ))
        (δ' : ℝ),
        0 < δ' ∧ δ' ≤ 1 / 2 ∧
        (∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ' * (Ns' i : ℝ)) ∧
        A₀ ⊆ upperBox262 δ' Ns' ∧
        Set.InjOn (doubledPt264 Ns') ↑(cubeBox263 m) ∧
        Set.InjOn (modMap262 Ns') ↑A₀ ∧
        (∀ b ∈ cubeBox263 m, ∀ b' ∈ cubeBox263 m, v + b - b' ∈ M) ∧
        (∀ z ∈ A₀, z ∈ M →
          rPlus262 (A₀.image (modMap262 Ns'))
              (modMap262 Ns' z + modMap262 Ns' z)
            = rPlus262 A₀ (z + z)) ∧
        (A₀.image (modMap262 Ns')).card = A₀.card ∧
        density261 A₀ (box261 Ns') / 2
          ≤ (∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
              if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
            / ((cubeBox263 m).card : ℝ) ^ 2
  /-- B3: stage-3 assembly of Lem. 8.4. From the Sub298 ∀-output
  (`h85`: conclusion of `exists_km85_of_ss51_output264` verbatim),
  the Sub297 ∀-output (`h77`: conclusion of
  `prop77_of_succMin264` verbatim), Ss51 ∀ (`hSS51`, = B1 at this `G`)
  and `RelTransfer264` (`hRelG`), produce `Stage3Input810`
  (Sub294Km810.lean:395-405 verbatim) with rank bound
  `Γ.card + K63·(d0+2)^8` and size bound with the three-term
  Lemma 6.6 loss `C10·(d0+2)^10 + Cd2·(d0+2)^2·(r'+1) +
  Cr·(r'+1)·log₂(r'+1)` (Sub294 `size_bound_paper810` shape). -/
  hB3stage3 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {k' : ℕ} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      1 ≤ k' →
      (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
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
            2 * Real.log 2 ≤ D263)) →
      (∀ {Nmon : ℕ} [NeZero Nmon]
        {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
        Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
        0 ≤ ρ0 → ρ0 ≤ 1 →
        ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
          (L : Fin R → ℕ),
          P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
          P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
          (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) ≤ (P.card : ℝ)) →
      (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
        (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
        (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
        ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
          Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
            k ε Dexp) →
      (∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
        RelTransfer264 (G := ∀ i, ZMod (Ns' i)) c₀ c₁) →
      ∃ rbound sbound : ℝ,
        Stage3Input810 A2 (bohrSet Γ ρ) k' (1 / 4) rbound sbound ∧
        rbound ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ sbound
  /-- B4: packaging of the Lem. 8.4 nice-branch output as the next
  `ℤ^R`-box configuration (Ex. 7.12 labelling + safety pullback;
  Sub294Km810.lean:58-69 gap). The next config has density
  `|A2∩P|/|P|`, the same card, and midpoint count `≤` that of the
  current config `A`. -/
  hNextPack : ∀ {r r' : ℕ} {Ns : Fin r → ℕ} {Ns' : Fin r' → ℕ}
      {A A' : Finset (Fin r → ℤ)} {φ810 : (Fin r → ℤ) → (Fin r' → ℤ)}
      {P A2 : Finset (∀ i, ZMod (Ns' i))} {R : ℕ},
      A2 = ((A'.image φ810).image (modMap262 Ns')) →
      IsProperProg262 P R →
      Freiman2HomG262 ((A'.image φ810).filter
        (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns') →
      Freiman2Hom261 A' φ810 →
      Set.InjOn (modMap262 Ns') ↑(A'.image φ810) →
      ∃ (Nsnext : Fin R → ℕ) (Anext : Finset (Fin R → ℤ)),
        Anext ⊆ box261 Nsnext ∧
        (Anext.card : ℝ) / ((box261 Nsnext).card : ℝ)
          = ((A2 ∩ P).card : ℝ) / (P.card : ℝ) ∧
        ((midCount261 Anext : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
        (Anext.card : ℝ) = ((A2 ∩ P).card : ℝ)

/-! ## §2. Explicit constants assembled from the record -/

/-- Step-count constant at `γ = 1/1024`: `n ≤ Cstep265 · D` from
`n·log(1+γ) ≤ D·log 2` (Sub294 `exists_terminal810`). -/
noncomputable def Cstep265 : ℝ := Real.log 2 / Real.log (1 + 1 / 1024)

theorem Cstep265_pos : 0 < Cstep265 :=
  div_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
    (Real.log_pos (by norm_num : (1 : ℝ) < 1 + 1 / 1024))

theorem Cstep265_nonneg : 0 ≤ Cstep265 := Cstep265_pos.le

/-- Per-step `log₂`-size loss coefficient: `loss265 h d0 r ≤
Closs265 h · (d0+2)^11` whenever `r ≤ Rbound265 h (d0+2)`
(`loss_bound265`). -/
noncomputable def Closs265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) : ℝ :=
  Csize * (1 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)
    + C10 + Cd2 * (2 + Cstep265 * (K63 : ℝ))
    + Cr * (2 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) + 1

/-- Terminal rank bound: `r_n ≤ (1 + Cstep265·K63)·D^9` for
`D = d0+2` (`r_0 = 1`, `n ≤ Cstep265·D`, rank step `K63·D^8`). -/
noncomputable def Rbound265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (D : ℝ) : ℝ :=
  (1 + Cstep265 * (K63 : ℝ)) * D ^ 9

/-- Total exponent coefficient in `2^{-(C0total265·D^12)}`:
terminal many-progressions loss + density term `D` + twice the
total size loss `2·n·Closs·D^11`. -/
noncomputable def C0total265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) : ℝ :=
  Cprog * (1 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)
    + 1 + 2 * Cstep265 * Closs265 h

/-- **The assembled KM constant**:
`Cexpl265 h = C0total265 h · 3^12 / (log 2)^11`
(`531441 = 3^12`; the `4096·C₀·(ln 2)⁻¹¹` shape of the task, with
`4096 = 2^12` replaced by the cruder `3^12` from
`d0+2 ≤ 3·log(2M/|T|)/log 2`). -/
noncomputable def Cexpl265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) : ℝ :=
  C0total265 h * 531441 / (Real.log 2) ^ 11

theorem logb2_one_add_nonneg265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    0 ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ))
      ∧ 0 ≤ Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) := by
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  constructor
  · exact Real.logb_nonneg (by norm_num) (by linarith)
  · exact Real.logb_nonneg (by norm_num) (by linarith)

theorem Closs265_nonneg {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    0 ≤ Closs265 h := by
  obtain ⟨hlog1, hlog2⟩ := logb2_one_add_nonneg265 h
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have h9 : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have t1 : (0 : ℝ) ≤ Csize * (1 + Cstep265 * (K63 : ℝ)) *
      (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
    apply mul_nonneg _ (add_nonneg hlog1 h9)
    exact mul_nonneg h.hCsize (by linarith)
  have t3 : (0 : ℝ) ≤ Cd2 * (2 + Cstep265 * (K63 : ℝ)) :=
    mul_nonneg h.hCd2 (by linarith)
  have t4 : (0 : ℝ) ≤ Cr * (2 + Cstep265 * (K63 : ℝ)) *
      (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
    apply mul_nonneg _ (add_nonneg hlog2 h9)
    exact mul_nonneg h.hCr (by linarith)
  unfold Closs265
  linarith [t1, t3, t4, h.hC10]

theorem C0total265_ge_one {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    1 ≤ C0total265 h := by
  obtain ⟨hlog1, -⟩ := logb2_one_add_nonneg265 h
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have h9 : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have t1 : (0 : ℝ) ≤ Cprog * (1 + Cstep265 * (K63 : ℝ)) *
      (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
    apply mul_nonneg _ (add_nonneg hlog1 h9)
    exact mul_nonneg h.hCprog (by linarith)
  have t3 : (0 : ℝ) ≤ 2 * Cstep265 * Closs265 h :=
    mul_nonneg (mul_nonneg (by norm_num) Cstep265_nonneg)
      (Closs265_nonneg h)
  unfold C0total265
  linarith [t1, t3]

theorem Cexpl265_pos {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    0 < Cexpl265 h := by
  have hC0 : (0 : ℝ) < C0total265 h :=
    lt_of_lt_of_le (by norm_num) (C0total265_ge_one h)
  unfold Cexpl265
  exact div_pos (mul_pos hC0 (by norm_num))
    (pow_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) 11)

/-- Per-step `log₂`-size loss (Lemma 6.6 three-term form, Sub294
`size_bound_paper810`): `Csize·r·log₂r` (Prop. 8.10 retention) +
`C10·(d0+2)^10 + Cd2·(d0+2)^2·(r+1) + Cr·(r+1)·log₂(r+1)`
(stage-3 `sbound`, B3) + `1` (slack). -/
noncomputable def loss265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (r : ℕ) : ℝ :=
  Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
    + (C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r : ℝ) + 1)
      + Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) + 1

/-! ## §3. Elementary real lemmas (`logb`, `rpow`) -/

/-- `log₂ (2^{-L}) = -L`. -/
theorem logb2_rpow_neg265 (L : ℝ) :
    Real.logb 2 ((2 : ℝ) ^ (-L)) = -L := by
  unfold Real.logb
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  field_simp

/-- Base conversion: `x^{-a} = 2^{-(a·log₂x)}` for `x > 0`. -/
theorem rpow_eq265 {x a : ℝ} (hx : 0 < x) :
    x ^ (-a) = (2 : ℝ) ^ (-(a * Real.logb 2 x)) := by
  rw [Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  unfold Real.logb
  have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  field_simp

/-- Crude `log₂` bound: `log₂ x ≤ x / log 2` for `x ≥ 1`
(since `log x ≤ x - 1`). -/
theorem logb2_le265 {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ x / Real.log 2 := by
  unfold Real.logb
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≤ x := by
    have h1 := Real.log_le_sub_one_of_pos hxpos
    linarith
  exact div_le_div_of_nonneg_right hlogx (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le

/-- Monotonicity of `log₂` (via `Real.log_le_log`). -/
theorem logb2_mono265 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := by
  unfold Real.logb
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le

/-- `(2)^{-(d0+1)} = (2^{-d0}) / 2`. -/
theorem rpow_neg_add_one265 (d0 : ℝ) :
    (2 : ℝ) ^ (-(d0 + 1)) = (2 : ℝ) ^ (-d0) / 2 := by
  rw [show -(d0 + 1) = -d0 + (-1) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
  ring

/-! ## §4. Per-step loss bound (`loss_bound265`)

With `D = d0+2 ≥ 2` and `r ≤ Rbound265 h D = (1+Cstep·K63)·D^9`:
each of the four loss components is `≤ coeff · D^11` (`D^9 ≤ D^10 ≤
D^11`, `log₂ r ≤ (log₂(1+Cstep·K63) + 9/log 2)·D`, etc.). -/

theorem loss_bound265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {r : ℕ}
    (hr : (r : ℝ) ≤ Rbound265 h (d0 + 2)) :
    loss265 h d0 r ≤ Closs265 h * (d0 + 2) ^ 11 := by
  obtain ⟨hlog1, hlog2⟩ := logb2_one_add_nonneg265 h
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hLc : (0 : ℝ) ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) := hlog1
  have hLc2 : (0 : ℝ) ≤ Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) := hlog2
  have h9log : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hRbnn : (0 : ℝ) ≤ Rbound265 h D := by
    unfold Rbound265
    positivity
  have hlogD : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogD (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hRb : Rbound265 h D = (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 := rfl
  have hr1_le : (r : ℝ) + 1 ≤ (2 + Cstep265 * (K63 : ℝ)) * D ^ 9 := by
    have hD9ge1 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    have hr' : (r : ℝ) ≤ Rbound265 h D := hr
    rw [hRb] at hr'
    have hstep : (r : ℝ) + 1 ≤ (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 + D ^ 9 := by
      linarith [hr', hD9ge1]
    have heq : (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 + D ^ 9
        = (2 + Cstep265 * (K63 : ℝ)) * D ^ 9 := by ring
    rwa [heq] at hstep
  have hR2pos : (0 : ℝ) < (2 + Cstep265 * (K63 : ℝ)) * D ^ 9 :=
    mul_pos (by linarith) (pow_pos hDpos 9)
  have hlogRb : Real.logb 2 (Rbound265 h D)
      ≤ (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D := by
    rw [hRb, Real.logb_mul (by linarith : (1 + Cstep265 * (K63 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLcD : Real.logb 2 (1 + Cstep265 * (K63 : ℝ))
        ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hLc
      simpa using h1
    push_cast
    linarith [hLcD, h9D]
  have hlogR2 : Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)
      ≤ (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D := by
    rw [Real.logb_mul (by linarith : (2 + Cstep265 * (K63 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLc2D : Real.logb 2 (2 + Cstep265 * (K63 : ℝ))
        ≤ Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hLc2
      simpa using h1
    push_cast
    linarith [hLc2D, h9D]
  have hcomp1 : Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
      ≤ (Csize * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 11 := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.cast_zero, mul_zero, Real.logb_zero, zero_mul]
      have hnn : (0 : ℝ) ≤ Csize * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
        apply mul_nonneg _ (add_nonneg hLc h9log)
        exact mul_nonneg h.hCsize (by linarith)
      exact mul_nonneg hnn (pow_nonneg hDpos.le 11)
    · have hrpos : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hr0
      have hr1 : (1 : ℝ) ≤ (r : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
      have hr' : (r : ℝ) ≤ Rbound265 h D := hr
      have hlogr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 (Rbound265 h D) :=
        logb2_mono265 hrpos hr'
      have hlogrnn : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
        Real.logb_nonneg (by norm_num) hr1
      have hstep1 : Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
          ≤ Csize * (Rbound265 h D) * Real.logb 2 (Rbound265 h D) := by
        have h1 : (r : ℝ) * Real.logb 2 (r : ℝ)
            ≤ (Rbound265 h D) * Real.logb 2 (Rbound265 h D) :=
          mul_le_mul hr' hlogr hlogrnn hRbnn
        have h2 := mul_le_mul_of_nonneg_left h1 h.hCsize
        calc Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
            = Csize * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
          _ ≤ Csize * ((Rbound265 h D) * Real.logb 2 (Rbound265 h D)) := h2
          _ = Csize * (Rbound265 h D) * Real.logb 2 (Rbound265 h D) := by ring
      have hstep2 : Csize * (Rbound265 h D) * Real.logb 2 (Rbound265 h D)
          ≤ Csize * (Rbound265 h D) *
              ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D) :=
        mul_le_mul_of_nonneg_left hlogRb (mul_nonneg h.hCsize hRbnn)
      have hstep3 : Csize * (Rbound265 h D) *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)
          = (Csize * (1 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 10 := by
        rw [hRb]; ring
      have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
      refine le_trans hstep1 (le_trans hstep2 (le_trans (le_of_eq hstep3) ?_))
      have hnn : (0 : ℝ) ≤ Csize * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
        apply mul_nonneg _ (add_nonneg hLc h9log)
        exact mul_nonneg h.hCsize (by linarith)
      exact mul_le_mul_of_nonneg_left hD10le11 hnn
  have hcomp2 : C10 * D ^ 10 ≤ C10 * D ^ 11 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num)) h.hC10
  have hcomp3 : Cd2 * D ^ 2 * ((r : ℝ) + 1)
      ≤ (Cd2 * (2 + Cstep265 * (K63 : ℝ))) * D ^ 11 := by
    have h1 : Cd2 * D ^ 2 * ((r : ℝ) + 1)
        ≤ Cd2 * D ^ 2 * ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) :=
      mul_le_mul_of_nonneg_left hr1_le (mul_nonneg h.hCd2 (pow_nonneg hDpos.le 2))
    refine le_trans h1 (le_of_eq ?_)
    have hpow : D ^ 2 * D ^ 9 = D ^ 11 := by rw [← pow_add]
    calc Cd2 * D ^ 2 * ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)
        = (Cd2 * (2 + Cstep265 * (K63 : ℝ))) * (D ^ 2 * D ^ 9) := by ring
      _ = (Cd2 * (2 + Cstep265 * (K63 : ℝ))) * D ^ 11 := by rw [hpow]
  have hcomp4 : Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
      ≤ (Cr * (2 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 11 := by
    have hlogr1 : Real.logb 2 ((r : ℝ) + 1)
        ≤ Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) :=
      logb2_mono265 (by positivity) hr1_le
    have hlogr1nn : (0 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by
        have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        linarith)
    have hstep1 : ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
        ≤ ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) :=
      mul_le_mul hr1_le hlogr1 hlogr1nn hR2pos.le
    have hstep2 : Cr * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1))
        ≤ Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)) :=
      mul_le_mul_of_nonneg_left hstep1 h.hCr
    have hstep3 : Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
          Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9))
        ≤ Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlogR2 hR2pos.le) h.hCr
    refine le_trans (by
      calc Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
          = Cr * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) := by ring
        _ ≤ Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
              Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)) := hstep2) ?_
    have heq4 : Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D))
        = (Cr * (2 + Cstep265 * (K63 : ℝ)) *
            (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 10 := by
      have hpow : D ^ 9 * D = D ^ 10 := by rw [← pow_succ]
      calc Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D))
          = (Cr * (2 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2))
              * (D ^ 9 * D) := by ring
        _ = (Cr * (2 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2))
              * D ^ 10 := by rw [hpow]
    have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
    have hnn4 : (0 : ℝ) ≤ Cr * (2 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
      apply mul_nonneg _ (add_nonneg hLc2 h9log)
      exact mul_nonneg h.hCr (by linarith)
    refine le_trans hstep3 (le_trans heq4.le ?_)
    exact mul_le_mul_of_nonneg_left hD10le11 hnn4
  have hcomp5 : (1 : ℝ) ≤ D ^ 11 := one_le_pow₀ hD1
  unfold loss265 Closs265
  rw [← hDdef]
  linarith [hcomp1, hcomp2, hcomp3, hcomp4, hcomp5]

/-! ## §5. Configurations and the one-step lemma (Lemma 6.6 step)

A configuration is `Cfg265 := Σ r, (Fin r → ℕ) × Finset (Fin r → ℤ)`
(box sides and subset). `ManyProps265` is the terminal
many-progressions bound (Prop. 8.10 first disjunct /
`TerminalCfg810` second disjunct form). `StepProps265` packages one
Lemma 6.6 step: density increment `(1+2^{-10})`, rank step
`≤ K63·(d0+2)^8`, multiplicative size loss `2^{-loss265}`, and
midpoint-count monotonicity. -/

def Cfg265 : Type :=
  Σ r : ℕ, (Fin r → ℕ) × Finset (Fin r → ℤ)

noncomputable def density265 (c : Cfg265) : ℝ :=
  density261 c.2.2 (box261 c.2.1)

def ManyProps265 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

noncomputable def StepProps265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ)
    (c c' : Cfg265) : Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(loss265 h d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

/-- `|∏ ZMod (Ns' i)| = |box261 Ns'| = ∏ Ns' i` (Sub295's `hcardK`,
proved here from `Fintype.card_pi`, `ZMod.card`, Sub281 `card_box261`). -/
theorem cardK265 {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)] :
    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) = ((box261 Ns').card : ℝ) := by
  rw [card_box261, Fintype.card_pi]
  exact_mod_cast Finset.prod_congr rfl
    (fun i _ => ZMod.card (Ns' i))

/-- The `Csize` component of `loss265` is dominated by the full loss. -/
theorem csizeterm_le_loss265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) {d0 : ℝ} (hd0 : 0 ≤ d0)
    (r : ℕ) :
    Csize * (r : ℝ) * Real.logb 2 (r : ℝ) ≤ loss265 h d0 r := by
  unfold loss265
  have hC10nn : (0 : ℝ) ≤ C10 * (d0 + 2) ^ 10 :=
    mul_nonneg h.hC10 (pow_nonneg (by linarith) 10)
  have hCd2nn : (0 : ℝ) ≤ Cd2 * (d0 + 2) ^ 2 * ((r : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg h.hCd2 (pow_nonneg (by linarith) 2))
    positivity
  have hCrnn : (0 : ℝ) ≤ Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg h.hCr (by positivity))
    apply Real.logb_nonneg (by norm_num)
    have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    linarith
  linarith [hC10nn, hCd2nn, hCrnn]

/-! ### The one-step lemma

Proof: rank-0 case by hand; otherwise B2 (`hProp810`): many case
verbatim; direct branch by `midCount_image_le261` (Sub281); nice
branch by Sub295 `prop89_bohr_of_niceness34_264` (havg from niceness
(3)+(4) modulo N5 repair + N4 Ex. 7.3), then Lem. 8.4 reproved inline
from Sub291 `stage1_and_stage2_of_isRegular263` + Sub288
`lemma84_of_inputs262` (stage 3 = B3 from Ss51/Sub298 + SuccMin/Sub297,
with the two ∀-outputs derived here by applying those theorems; the
Sub294/Sub291 wrappers are unusable at `H = ℤ^{r'}` since they carry
`[Fintype H]`), then B4 packaging; density factor
`(1+1/32)(1-5ε) ≥ 1+1/1024` by Sub294 `factor_unified810`. -/

theorem step265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) (c : Cfg265)
    (hsub : c.2.2 ⊆ box261 c.2.1)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density265 c) :
    ManyProps265 (Cprog := Cprog) c ∨
      ∃ c' : Cfg265, StepProps265 h d0 c c' := by
  classical
  obtain ⟨r, Ns, A⟩ := c
  have hμd0 : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) := hdens
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg A _
  have hAne : A.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hμ0 : density261 A (box261 Ns) = 0 := by
      unfold density261
      rw [hcon]
      simp
    linarith [hμpos, hμ0.le]
  by_cases hr0 : r = 0
  · -- Rank 0: `A` is a singleton in the one-point space.
    subst hr0
    left
    have hboxcard : (box261 Ns).card = 1 := by
      rw [card_box261]
      simp
    have hAcard : A.card = 1 := by
      have hle : A.card ≤ 1 := by
        have h1 := Finset.card_le_card hsub
        rw [hboxcard] at h1
        exact h1
      have hge : 1 ≤ A.card := Finset.card_pos.mpr hAne
      omega
    obtain ⟨a, haA⟩ := Finset.card_eq_one.mp hAcard
    have hmid : midCount261 A = 1 := by
      rw [haA]
      unfold midCount261 midTripleSet261
      rw [Finset.filter_true_of_mem]
      · simp
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_singleton] at hx
        obtain ⟨h1, h2, h3⟩ := hx
        rw [h1, h2, h3]
    have hμeq : density261 A (box261 Ns) = 1 := by
      unfold density261
      rw [hAcard, hboxcard]
      norm_num
    show (((0 : ℕ) : ℝ)) ^ (-(Cprog * ((0 : ℕ) : ℝ)))
      * density261 A (box261 Ns)
      * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
    rw [hmid, hμeq]
    simp [hAcard]
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have h810 := h.hProp810 (Ns := Ns) (A := A) hr1 hsub
    unfold Prop810Outcome810 at h810
    rcases h810 with h810 | h810
    · left
      show ((r : ℝ)) ^ (-(Cprog * (r : ℝ))) * density261 A (box261 Ns)
        * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
      exact h810
    · obtain ⟨r', Ns', A', φ810, hA'sub, hφbox, hφfree, hr'le, hsize310,
        hbranch⟩ := h810
      have hinj810 : Set.InjOn φ810 ↑A' :=
        fun x hx y hy hxy => hφfree.injOn261 x hx y hy hxy
      have hcardIm810 : (A'.image φ810).card = A'.card :=
        Finset.card_image_of_injOn hinj810
      have hsize2 : (r : ℝ) ^ (-(Csize * (r : ℝ))) * (A.card : ℝ)
          ≤ ((A'.image φ810).card : ℝ) := by
        rw [hcardIm810]
        exact hsize310
      have hrposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hsize2pow : (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
            * (A.card : ℝ)
          ≤ ((A'.image φ810).card : ℝ) := by
        have heq : (r : ℝ) ^ (-(Csize * (r : ℝ)))
            = (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ))) :=
          rpow_eq265 hrposR
        rw [heq] at hsize2
        exact hsize2
      rcases hbranch with ⟨hdensret, hNice⟩ | hdensinc
      · -- Nice branch: Prop. 8.9 (Sub295) + Lem. 8.4 (Sub294) + B4.
        right
        unfold IsNice810 at hNice
        obtain ⟨hprime, hinjNs, hA0subbox, hupper, h3nice, h4nice⟩ := hNice
        set A₀ : Finset (Fin r' → ℤ) := A'.image φ810 with hA₀def
        have hNice' : IsNice810 ((1 / 512) / (2 * (r : ℝ))) Ns' A₀ := by
          refine ⟨hprime, hinjNs, hA0subbox, hupper, h3nice, h4nice⟩
        obtain ⟨v, m, Mmid, δ', hδ'pos, hδ'le, hmrep, hA₀U, hinjCube,
          hinjMod, hvmid, hR, hcardIm, h3rep⟩ := h.hRepair hNice'
        have hNpos : ∀ i, 0 < Ns' i := fun i => (hprime i).1.pos
        haveI : ∀ i, NeZero (Ns' i) := fun i => ⟨(hNpos i).ne'⟩
        obtain ⟨Γ, ρ, hB_eq, hreg, hΓ1, hΓle, hρpos, hρle1⟩ :=
          h.hEx73 (Ns' := Ns') (m := m) hNpos
        have hdensA₀ : density261 A₀ (box261 Ns')
            = (A'.card : ℝ) / ((box261 Ns').card : ℝ) := by
          unfold density261
          rw [hcardIm810]
        have hdensA₀ge : (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
            ≤ density261 A₀ (box261 Ns') := by
          rw [hdensA₀]
          exact hdensret
        have hdensA₀half : (2 : ℝ) ^ (-(d0 + 1))
            ≤ density261 A₀ (box261 Ns') := by
          have hstep : (2 : ℝ) ^ (-d0) / 2 ≤ density261 A₀ (box261 Ns') := by
            have hf : (1 : ℝ) / 2 ≤ 1 - 5 * (1 / 512) := by norm_num
            have hmul := mul_le_mul_of_nonneg_right hf hμnn
            have hmul2 : (2 : ℝ) ^ (-d0) / 2 ≤ density261 A (box261 Ns) / 2 :=
              div_le_div_of_nonneg_right hμd0 (by norm_num)
            have h1 : (2 : ℝ) ^ (-d0) / 2
                ≤ (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns) := by
              linarith [hmul, hmul2]
            exact le_trans h1 hdensA₀ge
          rw [rpow_neg_add_one265]
          exact hstep
        have h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
            ≤ ((A₀.card : ℝ) / ((box261 Ns').card : ℝ)) / 4 * (A₀.card : ℝ) := by
          intro z hz
          have h4z := h4nice z hz
          unfold density261 at h4z
          exact h4z
        have hBoxpos : (0 : ℝ) < ((box261 Ns').card : ℝ) := by
          have hpos : 0 < (box261 Ns').card := by
            rw [card_box261]
            exact Finset.prod_pos (fun i _ => hNpos i)
          exact_mod_cast hpos
        have hA'ne : A'.Nonempty := by
          by_contra hcon
          rw [Finset.not_nonempty_iff_eq_empty] at hcon
          have h0 : (A'.card : ℝ) = 0 := by rw [hcon]; simp
          have hpos : (0 : ℝ) < (1 - 5 * (1 / 512 : ℝ))
              * density261 A (box261 Ns) :=
            mul_pos (by norm_num)
              (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0)
          rw [h0, zero_div] at hdensret
          linarith [hpos, hdensret]
        have hA₀ne : A₀.Nonempty := hA'ne.image _
        set dℕ : ℕ := ⌈d0 + 1⌉₊ with hdℕdef
        have hμd : ((2 : ℝ) ^ dℕ)⁻¹ ≤ density261 A₀ (box261 Ns') := by
          have h1 : ((2 : ℝ) ^ dℕ)⁻¹ = (2 : ℝ) ^ (-(dℕ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          rw [h1]
          refine le_trans ?_ hdensA₀half
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          have hceil : d0 + 1 ≤ (dℕ : ℝ) := Nat.le_ceil _
          linarith
        have hkchoice : (2 : ℝ) ^ (dℕ + 1) ≤ (3 / 2) ^ (4 * (dℕ + 1)) := by
          calc (2 : ℝ) ^ (dℕ + 1) ≤ ((3 / 2) ^ 4) ^ (dℕ + 1) :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ = (3 / 2) ^ (4 * (dℕ + 1)) := by rw [← pow_mul]
        have hkE : Even (4 * (dℕ + 1)) := ⟨2 * (dℕ + 1), by ring⟩
        have hk2 : 2 ≤ 4 * (dℕ + 1) := by omega
        obtain ⟨k2, hk2pos, -, hnorm⟩ :=
          prop89_bohr_of_niceness34_264 hA₀ne hBoxpos hinjCube hvmid hR
            hcardIm cardK265 h4 hkE hk2 hkchoice h3rep hμd hρpos.le hB_eq hreg
        have hsafe : IsSafe262 A₀ (modMap262 Ns') (bohrSet Γ ρ) :=
          bohr_isSafe_of_doubledCube_eq264 hNpos hδ'pos hδ'le hmrep hA₀U hB_eq
        have hφadd : ∀ a b, modMap262 Ns' (a + b)
            = modMap262 Ns' a + modMap262 Ns' b :=
          fun a b => modMap_add264 a b
        have hRelG : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
            RelTransfer264 (G := ∀ i, ZMod (Ns' i)) c₀ c₁ := h.hRel
        have h85 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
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
                2 * Real.log 2 ≤ D263) := by
          intro Γ0 ρ0 A M L k ε ν η Dexp D263 hρ0 hρ2 hreg0 hdpos hM hL
            hε0 hν0 hν1 hηdef hνle hdecay hSS hD263bd
          exact Sub298CrootSisask.exists_km85_of_ss51_output264
            hρ0 hρ2 hreg0 hdpos hM hL hε0 hν0 hν1 hηdef hνle hdecay
            hSS hD263bd
        have h77 : ∀ {Nmon : ℕ} [NeZero Nmon]
            {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
            Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
            0 ≤ ρ0 → ρ0 ≤ 1 →
            ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon)
              (c : Fin R → ZMod Nmon) (L : Fin R → ℕ),
              P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
              P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
              (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ)
                ≤ (P.card : ℝ) := by
          intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
          obtain ⟨data⟩ := h.hSuccMin hΓcne hprim
          exact Sub297OneStep.prop77_of_succMin264 data hρ0nn hρ1le hcardle
        have hdensA2 : (2 : ℝ) ^ (-(d0 + 1))
            ≤ ((A₀.image (modMap262 Ns')).card : ℝ) /
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
          rw [hcardIm, cardK265]
          exact hdensA₀half
        obtain ⟨rbound, sbound, hstage3, hrbound, hsbound⟩ :=
          h.hB3stage3 hprime hinjNs hreg hρpos hρle1 hΓ1 hΓle
            (hA₀ne.image _) hdensA2 hk2pos h85 h77 (h.hB1ss51 hRelG) hRelG
        -- Lem. 8.4 nice branch. The Sub294/Sub291 wrappers
        -- (`nice_then_increment810`, `prop89_then_lemma84_of_stage12_263`)
        -- carry an explicit `[Fintype H]` hypothesis, unavailable at
        -- `H = Fin r' → ℤ`; reproved here from Sub291 stages 1+2 and
        -- Sub288 `lemma84_of_inputs262` at the finite group, plus the
        -- safety pullback directly from `IsSafe262`.
        obtain ⟨hstage1, hstage2⟩ :=
          stage1_and_stage2_of_isRegular263 (G := ∀ i, ZMod (Ns' i))
            (hA₀ne.image _) hρpos.le hΓ1 (by norm_num) (by norm_num) hk2pos
            hreg hnorm
        obtain ⟨P, Rprog, θ, hprog, hPsub, hrankP, hsboundP, hdensP⟩ :=
          lemma84_of_inputs262 (G := ∀ i, ZMod (Ns' i)) (hA₀ne.image _)
            ⟨0, zero_mem_bohrSet hρpos.le⟩ (by norm_num) (by norm_num)
            hstage1 hstage2 hstage3
        have h32 : (1 : ℝ) + 1 / 4 / 8 = 1 + 1 / 32 := by norm_num
        rw [h32] at hdensP
        have hfreePull : Freiman2HomG262
            (A₀.filter (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns') := by
          intro x hx y hy u hu v hv hsum
          have hs := hsafe θ
          rw [Finset.mem_filter] at hx hy hu hv
          exact hs x (Finset.mem_filter.mpr ⟨hx.1, hPsub hx.2⟩)
            y (Finset.mem_filter.mpr ⟨hy.1, hPsub hy.2⟩)
            u (Finset.mem_filter.mpr ⟨hu.1, hPsub hu.2⟩)
            v (Finset.mem_filter.mpr ⟨hv.1, hPsub hv.2⟩) hsum
        obtain ⟨Nsnext, Anext, hAnextsub, hdensNextEq, hcountNext,
          hcardNext⟩ :=
          h.hNextPack (Ns := Ns) (A := A) (A' := A') (φ810 := φ810) (P := P)
            (A2 := A₀.image (modMap262 Ns')) rfl hprog hfreePull hφfree
            hinjMod
        refine ⟨⟨Rprog, Nsnext, Anext⟩, hAnextsub, ?_, ?_, ?_, hcountNext⟩
        · -- Density increment `(1+1/1024)·μ ≤ μ_next`.
          show (1 + 1 / 1024) * density261 A (box261 Ns)
            ≤ density261 Anext (box261 Nsnext)
          have hdensNextEq' : density261 Anext (box261 Nsnext)
              = ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) / (P.card : ℝ) :=
            hdensNextEq
          rw [hdensNextEq']
          have hGcyc : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
              = ((box261 Ns').card : ℝ) := cardK265
          have hA2card : ((A₀.image (modMap262 Ns')).card : ℝ)
              = (A₀.card : ℝ) := by exact_mod_cast hcardIm
          have hstep1 : (1 + 1 / 1024) * density261 A (box261 Ns)
              ≤ (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                  * density261 A (box261 Ns)) := by
            have hfac := (factor_unified810).1
            have hmul := mul_le_mul_of_nonneg_right hfac hμnn
            have heq : (1 + 1 / 32) * (1 - 5 * (1 / 512 : ℝ))
                  * density261 A (box261 Ns)
                = (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                  * density261 A (box261 Ns)) := by ring
            rw [heq] at hmul
            exact hmul
          have hstep2 : (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                * density261 A (box261 Ns))
              ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) / (P.card : ℝ) := by
            have h1 : (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                ≤ ((A₀.image (modMap262 Ns')).card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
              rw [hA2card, hGcyc]
              exact hdensA₀ge
            have hmul := mul_le_mul_of_nonneg_left h1
              (show (0 : ℝ) ≤ 1 + 1 / 32 by norm_num)
            exact le_trans hmul hdensP
          exact le_trans hstep1 hstep2
        · -- Rank step.
          show (Rprog : ℝ) ≤ (r : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
          have hΓle' : (Γ.card : ℝ) ≤ (r : ℝ) := by
            refine le_trans hΓle ?_
            exact_mod_cast hr'le
          linarith [hrankP, hrbound, hΓle']
        · -- Size step.
          show (2 : ℝ) ^ (-(loss265 h d0 r)) * (A.card : ℝ)
            ≤ (Anext.card : ℝ)
          have hGcycpos : (0 : ℝ)
              < ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
            exact_mod_cast Fintype.card_pos
          have hPpos : (0 : ℝ) < (P.card : ℝ) := by
            have hsbpos : (0 : ℝ) < sbound :=
              lt_of_lt_of_le (mul_pos hGcycpos
                (Real.rpow_pos_of_pos (by norm_num) _)) hsbound
            exact lt_of_lt_of_le hsbpos hsboundP
          have hPge : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                  + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                  + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
              ≤ (P.card : ℝ) :=
            le_trans hsbound hsboundP
          set loss3' : ℝ := C10 * (d0 + 2) ^ 10
            + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
            + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) with hloss3'def
          have hstep1 : (2 : ℝ) ^ (-loss3')
                * ((A₀.image (modMap262 Ns')).card : ℝ)
              ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := by
            have hmul1 : (1 + 1 / 32) *
                  (((A₀.image (modMap262 Ns')).card : ℝ) /
                    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) * (P.card : ℝ)
                ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) :=
              (le_div_iff₀ hPpos).mp hdensP
            have hnn1 : (0 : ℝ) ≤ (1 + 1 / 32) *
                (((A₀.image (modMap262 Ns')).card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) := by
              apply mul_nonneg (by norm_num)
              positivity
            have hmul2 := mul_le_mul_of_nonneg_left hPge hnn1
            have hGne : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≠ 0 :=
              hGcycpos.ne'
            have heq2 : (1 + 1 / 32) *
                  (((A₀.image (modMap262 Ns')).card : ℝ) *
                    (2 : ℝ) ^ (-loss3'))
                = (1 + 1 / 32) *
                  (((A₀.image (modMap262 Ns')).card : ℝ) /
                    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                  (((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                    (2 : ℝ) ^ (-loss3')) := by
              field_simp
            have hge1 : (1 : ℝ) ≤ 1 + 1 / 32 := by norm_num
            have hnn2 : (0 : ℝ) ≤ ((A₀.image (modMap262 Ns')).card : ℝ) *
                (2 : ℝ) ^ (-loss3') :=
              mul_nonneg (Nat.cast_nonneg _)
                (Real.rpow_pos_of_pos (by norm_num) _).le
            calc (2 : ℝ) ^ (-loss3')
                  * ((A₀.image (modMap262 Ns')).card : ℝ)
                = ((A₀.image (modMap262 Ns')).card : ℝ)
                  * (2 : ℝ) ^ (-loss3') := by ring
              _ = 1 * (((A₀.image (modMap262 Ns')).card : ℝ)
                  * (2 : ℝ) ^ (-loss3')) := by ring
              _ ≤ (1 + 1 / 32) * (((A₀.image (modMap262 Ns')).card : ℝ)
                  * (2 : ℝ) ^ (-loss3')) :=
                  mul_le_mul_of_nonneg_right hge1 hnn2
              _ = (1 + 1 / 32) *
                  (((A₀.image (modMap262 Ns')).card : ℝ) /
                    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                  (((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                    (2 : ℝ) ^ (-loss3')) := heq2
              _ ≤ (1 + 1 / 32) *
                  (((A₀.image (modMap262 Ns')).card : ℝ) /
                    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) * (P.card : ℝ) :=
                  mul_le_mul_of_nonneg_left hPge hnn1
              _ ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := hmul1
          have hloss3le : loss3'
              ≤ loss265 h d0 r
                - Csize * (r : ℝ) * Real.logb 2 (r : ℝ) := by
            have hr'cast : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
            have hCd2le : Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                ≤ Cd2 * (d0 + 2) ^ 2 * ((r : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg h.hCd2 (pow_nonneg (by linarith) 2))
            have hCrle : Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                ≤ Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by
              have hlogmono : Real.logb 2 ((r' : ℝ) + 1)
                  ≤ Real.logb 2 ((r : ℝ) + 1) :=
                logb2_mono265 (by positivity) (by linarith)
              have hlognn : (0 : ℝ) ≤ Real.logb 2 ((r' : ℝ) + 1) :=
                Real.logb_nonneg (by norm_num) (by
                  have hcc : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg _
                  linarith)
              have hstep : ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                  ≤ ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) :=
                mul_le_mul (by linarith) hlogmono hlognn (by positivity)
              calc Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                  = Cr * (((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)) := by ring
                _ ≤ Cr * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left hstep h.hCr
                _ = Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by ring
            unfold loss265
            rw [hloss3'def]
            linarith [hCd2le, hCrle]
          have hA2cardR : ((A₀.image (modMap262 Ns')).card : ℝ)
              = ((A'.image φ810).card : ℝ) := by
            rw [hcardIm, hcardIm810]
          rw [hcardNext]
          have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
          calc (2 : ℝ) ^ (-(loss265 h d0 r)) * (A.card : ℝ)
              ≤ (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
                * (2 : ℝ) ^ (-loss3') * (A.card : ℝ) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                apply mul_le_mul_of_nonneg_right _ hAcardnn
                apply Real.rpow_le_rpow_of_exponent_le
                  (by norm_num : (1 : ℝ) ≤ 2)
                linarith [hloss3le]
            _ = ((2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
                * (A.card : ℝ)) * (2 : ℝ) ^ (-loss3') := by ring
            _ ≤ ((A₀.image (modMap262 Ns')).card : ℝ) * (2 : ℝ) ^ (-loss3') := by
                rw [hA2cardR]
                exact mul_le_mul_of_nonneg_right hsize2pow
                  (Real.rpow_pos_of_pos (by norm_num) _).le
            _ = (2 : ℝ) ^ (-loss3')
                * ((A₀.image (modMap262 Ns')).card : ℝ) := by ring
            _ ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := hstep1
      · -- Direct branch: density factor `1+ε/2 = 1+1/1024`.
        right
        refine ⟨⟨r', Ns', A'.image φ810⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          exact hφbox a ha
        · show (1 + 1 / 1024) * density261 A (box261 Ns)
            ≤ density261 (A'.image φ810) (box261 Ns')
          have hfac : (1 + (1 / 512 : ℝ) / 2) = 1 + 1 / 1024 := by norm_num
          unfold density261
          rw [hcardIm810, ← hfac]
          exact hdensinc
        · show (r' : ℝ) ≤ (r : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
          have hr'cast : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
          have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 8)
          linarith [hr'cast, hKnn]
        · show (2 : ℝ) ^ (-(loss265 h d0 r)) * (A.card : ℝ)
            ≤ ((A'.image φ810).card : ℝ)
          have hle := csizeterm_le_loss265 h hd0 r
          have hmul : (2 : ℝ) ^ (-(loss265 h d0 r)) * (A.card : ℝ)
              ≤ (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
                * (A.card : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [hle])
          exact le_trans hmul hsize2pow
        · show ((midCount261 (A'.image φ810) : ℕ) : ℝ)
            ≤ ((midCount261 A : ℕ) : ℝ)
          have h1 : midCount261 (A'.image φ810) ≤ midCount261 A' :=
            midCount_image_le261 hφfree
          have h2 : midCount261 A' ≤ midCount261 A :=
            midCount261_mono hA'sub
          exact_mod_cast le_trans h1 h2

/-! ## §7. Initial configuration: `T ⊆ [0,M]` as a rank-1 box config -/

/-- Rank-1 embedding `x ↦ (x+1)` of `T ⊆ [0,M]` into `box261 (fun _ => M+1)`. -/
noncomputable def initA0265 (T : Finset ℤ) : Finset (Fin 1 → ℤ) :=
  T.image (fun x _ => x + 1)

theorem initA0265_subset {M : ℕ} {T : Finset ℤ}
    (hsub : T ⊆ Finset.Icc (0 : ℤ) (M : ℤ)) :
    initA0265 T ⊆ box261 (fun _ => M + 1) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hx01 := hsub hx
  rw [Finset.mem_Icc] at hx01
  obtain ⟨hx0, hxM⟩ := hx01
  rw [mem_box261]
  intro i
  show (1 : ℤ) ≤ x + 1 ∧ x + 1 ≤ ((M + 1 : ℕ) : ℤ)
  constructor <;> omega

theorem initA0265_card (T : Finset ℤ) :
    (initA0265 T).card = T.card := by
  apply Finset.card_image_of_injOn
  intro x _ y _ hxy
  have h0 : x + 1 = y + 1 := congrFun hxy 0
  omega

theorem initA0265_midCount (T : Finset ℤ) :
    ((midCount261 (initA0265 T) : ℕ) : ℝ) = midRepInt T := by
  have hfun1 : ∀ {f g : Fin 1 → ℤ}, f 0 = g 0 → f = g := by
    intro f g hfg
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    rw [hi]
    exact hfg
  have hnat : midCount261 (initA0265 T)
      = ((T ×ˢ T ×ˢ T).filter
          (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card := by
    unfold midCount261 midTripleSet261
    apply Finset.card_bij
      (fun t _ => (t.1 0 - 1, t.2.1 0 - 1, t.2.2 0 - 1))
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
      obtain ⟨⟨ht1, ht2, ht3⟩, htsum⟩ := ht
      unfold initA0265 at ht1 ht2 ht3
      obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp ht1
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp ht2
      obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp ht3
      have e1 : t.1 0 - 1 = a := by
        have h0 : a + 1 = t.1 0 := congrFun haeq 0
        omega
      have e2 : t.2.1 0 - 1 = b := by
        have h0 : b + 1 = t.2.1 0 := congrFun hbeq 0
        omega
      have e3 : t.2.2 0 - 1 = z := by
        have h0 : z + 1 = t.2.2 0 := congrFun hzeq 0
        omega
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [e1]; exact ha
      · rw [e2]; exact hb
      · rw [e3]; exact hz
      · show t.1 0 - 1 + (t.2.1 0 - 1) = t.2.2 0 - 1 + (t.2.2 0 - 1)
        have h0 : t.1 0 + t.2.1 0 = t.2.2 0 + t.2.2 0 := congrFun htsum 0
        omega
    · intro t _ s _ hts
      simp only [Prod.mk.injEq] at hts
      obtain ⟨h1, h2, h3⟩ := hts
      exact Prod.ext (hfun1 (by omega)) (Prod.ext (hfun1 (by omega))
        (hfun1 (by omega)))
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hs
      obtain ⟨⟨hs1, hs2, hs3⟩, hssum⟩ := hs
      refine ⟨((fun _ => s.1 + 1), (fun _ => s.2.1 + 1),
        (fun _ => s.2.2 + 1)), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact Finset.mem_image.mpr ⟨s.1, hs1, rfl⟩
        · exact Finset.mem_image.mpr ⟨s.2.1, hs2, rfl⟩
        · exact Finset.mem_image.mpr ⟨s.2.2, hs3, rfl⟩
        · funext i
          show s.1 + 1 + (s.2.1 + 1) = s.2.2 + 1 + (s.2.2 + 1)
          omega
      · exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  unfold midRepInt
  rw [hnat]

theorem box261_one_card (M : ℕ) :
    (box261 (fun _ : Fin 1 => M + 1)).card = M + 1 := by
  rw [card_box261]
  simp [Fin.prod_univ_one]

/-! ## §8. The greedy chain and termination

`nextCfg265` freezes at terminal configs (many-progs, or no step
exists); otherwise it chooses a `StepProps265` successor (existence
from `step265` at valid configs). Iterating from the rank-1 initial
config and applying Sub294 `exists_terminal810` at `γ = 1/1024`,
`c = 8`, `D = d0+2` gives a terminal index whose config still
satisfies the many-progressions bound (spread case by the step
contrapositive), with rank/size/count propagation. -/

noncomputable def nextCfg265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265) :
    Cfg265 :=
  @dite Cfg265 ((∃ c', StepProps265 h d0 c c')
      ∧ ¬ManyProps265 (Cprog := Cprog) c) (Classical.propDecidable _)
    (fun hex => Classical.choose hex.1) (fun _ => c)

theorem nextCfg265_of_not {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265)
    (hcond : ¬ ((∃ c', StepProps265 h d0 c c')
      ∧ ¬ManyProps265 (Cprog := Cprog) c)) :
    nextCfg265 h d0 c = c := by
  unfold nextCfg265
  rw [dif_neg hcond]

theorem nextCfg265_step {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265)
    (hcond : (∃ c', StepProps265 h d0 c c')
      ∧ ¬ManyProps265 (Cprog := Cprog) c) :
    StepProps265 h d0 c (nextCfg265 h d0 c) := by
  unfold nextCfg265
  rw [dif_pos hcond]
  exact Classical.choose_spec hcond.1

/-- Iterated greedy chain from an initial configuration. -/
noncomputable def seqCfg265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ)
    (c0 : Cfg265) (n : ℕ) : Cfg265 :=
  Nat.rec c0 (fun _ c => nextCfg265 h d0 c) n

theorem seqCfg265_zero {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c0 : Cfg265) :
    seqCfg265 h d0 c0 0 = c0 := rfl

theorem seqCfg265_succ {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c0 : Cfg265)
    (n : ℕ) :
    seqCfg265 h d0 c0 (n + 1) = nextCfg265 h d0 (seqCfg265 h d0 c0 n) := rfl

/-- Terminal predicate for the chain: many-progressions already, or
no Lemma 6.6 step exists (spread; many then follows from `step265`). -/
def TerminalAt265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265) :
    Prop :=
  ManyProps265 (Cprog := Cprog) c ∨ ¬∃ c', StepProps265 h d0 c c'

/-! ## §9. Final arithmetic: from the terminal bound to `KMInput230le265`

Assembles: `midCount A_n ≥ r_n^{-Cprog·r_n}·μ_n·|A_n|²`,
`μ_n ≥ 2^{-(d0+2)}`, `|A_n| ≥ 2^{-n·Lun}·|T|`, `n ≤ Cstep·(d0+2)`,
`r_n ≤ Rbound`, into
`|T|²·exp(-(Cexpl265·(log(2M/|T|))¹²)) ≤ midn`. -/

theorem final_arith265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css)
    {M cardT rn n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hrn : (rn : ℝ) ≤ Rbound265 h (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl265 h
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardTposR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardleM
    linarith
  have hd0le : d0 ≤ ℓ / Real.log 2 := by
    rw [hd0eq, hℓdef]
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hcardTposR]
    have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    push_cast
    linarith
  have hℓover : (1 : ℝ) ≤ ℓ / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    linarith [hℓge]
  have hDle : D ≤ 3 * ℓ / Real.log 2 := by
    have h2le : (2 : ℝ) ≤ 2 * (ℓ / Real.log 2) := by linarith [hℓover]
    have h3 : (3 : ℝ) * ℓ / Real.log 2 = 3 * (ℓ / Real.log 2) := by ring
    rw [hDdef, h3]
    linarith [hd0le, h2le]
  have hC0nn : (0 : ℝ) ≤ C0total265 h :=
    le_trans (show (0 : ℝ) ≤ 1 by norm_num) (C0total265_ge_one h)
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total265 h * D ^ 12 * Real.log 2
      ≤ Cexpl265 h * ℓ ^ 12 := by
    unfold Cexpl265
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC0nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total265 h * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total265 h * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total265 h * D ^ 12 * Real.log 2
        = (C0total265 h * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total265 h * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
  obtain ⟨hlog1, -⟩ := logb2_one_add_nonneg265 h
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hRbnn : (0 : ℝ) ≤ Rbound265 h D := by
    unfold Rbound265; positivity
  have hlogDle : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogDle (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hlogRb : Real.logb 2 (Rbound265 h D)
      ≤ (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D := by
    unfold Rbound265
    rw [Real.logb_mul (by linarith : (1 + Cstep265 * (K63 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLcD : Real.logb 2 (1 + Cstep265 * (K63 : ℝ))
        ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hlog1
      simpa using h1
    push_cast
    linarith [hLcD, h9D]
  have hRbge1 : (1 : ℝ) ≤ Rbound265 h D := by
    unfold Rbound265
    have h1 : (1 : ℝ) ≤ 1 + Cstep265 * (K63 : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hlogRbnn : (0 : ℝ) ≤ Real.logb 2 (Rbound265 h D) :=
    Real.logb_nonneg (by norm_num) hRbge1
  have hr' : (rn : ℝ) ≤ Rbound265 h D := hrn
  have hrankfactor : (2 : ℝ) ^ (-(Cprog * Rbound265 h D
        * Real.logb 2 (Rbound265 h D)))
      ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) := by
    by_cases hrn0 : rn = 0
    · subst hrn0
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
      have hnn : (0 : ℝ) ≤ Cprog * Rbound265 h D
          * Real.logb 2 (Rbound265 h D) :=
        mul_nonneg (mul_nonneg h.hCprog hRbnn) hlogRbnn
      calc (2 : ℝ) ^ (-(Cprog * Rbound265 h D * Real.logb 2 (Rbound265 h D)))
          ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    · have hrnpos : (0 : ℝ) < (rn : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hrn0
      have hrn1 : (1 : ℝ) ≤ (rn : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hrn0
      have heq : (rn : ℝ) ^ (-(Cprog * (rn : ℝ)))
          = (2 : ℝ) ^ (-(Cprog * (rn : ℝ) * Real.logb 2 (rn : ℝ))) :=
        rpow_eq265 hrnpos
      rw [heq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hlogmono : Real.logb 2 (rn : ℝ) ≤ Real.logb 2 (Rbound265 h D) :=
        logb2_mono265 hrnpos hr'
      have hlognn : (0 : ℝ) ≤ Real.logb 2 (rn : ℝ) :=
        Real.logb_nonneg (by norm_num) hrn1
      have hmul : Cprog * (rn : ℝ) * Real.logb 2 (rn : ℝ)
          ≤ Cprog * Rbound265 h D * Real.logb 2 (Rbound265 h D) := by
        have h1 : (rn : ℝ) * Real.logb 2 (rn : ℝ)
            ≤ Rbound265 h D * Real.logb 2 (Rbound265 h D) :=
          mul_le_mul hr' hlogmono hlognn hRbnn
        calc Cprog * (rn : ℝ) * Real.logb 2 (rn : ℝ)
            = Cprog * ((rn : ℝ) * Real.logb 2 (rn : ℝ)) := by ring
          _ ≤ Cprog * (Rbound265 h D * Real.logb 2 (Rbound265 h D)) :=
              mul_le_mul_of_nonneg_left h1 h.hCprog
          _ = Cprog * Rbound265 h D * Real.logb 2 (Rbound265 h D) := by ring
      linarith [hmul]
  have hAn' : (2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * D ^ 11)))
      * (cardT : ℝ) ≤ An := hAn
  have hAn2 : (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs265 h * D ^ 11))))
      * (cardT : ℝ) ^ 2 ≤ An ^ 2 := by
    have hstep : ((2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * D ^ 11)))
        * (cardT : ℝ)) ^ 2 ≤ An ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos (by norm_num) _).le hcardTposR.le) hAn' 2
    refine le_trans (le_of_eq ?_) hstep
    rw [mul_pow]
    have hpow2 : ((2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * D ^ 11)))) ^ 2
        = (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs265 h * D ^ 11)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow2]
  have hterm1 : Cprog * Rbound265 h D * Real.logb 2 (Rbound265 h D)
      ≤ (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 12 := by
    have hstep1 : Cprog * Rbound265 h D * Real.logb 2 (Rbound265 h D)
        ≤ Cprog * Rbound265 h D *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D) :=
      mul_le_mul_of_nonneg_left hlogRb (mul_nonneg h.hCprog hRbnn)
    have heq1 : Cprog * Rbound265 h D *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)
        = (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
            (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 10 := by
      unfold Rbound265
      have hpow : D ^ 9 * D = D ^ 10 := by rw [← pow_succ]
      calc Cprog * ((1 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)
          = (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) *
              (D ^ 9 * D) := by ring
        _ = (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) *
              D ^ 10 := by rw [hpow]
    have hnn1 : (0 : ℝ) ≤ Cprog * (1 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
      apply mul_nonneg _ (add_nonneg hlog1
        (div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le))
      exact mul_nonneg h.hCprog (by linarith)
    refine le_trans hstep1 (le_trans heq1.le ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD1 (by norm_num : 10 ≤ 12)) hnn1
  have hterm2 : D ≤ D ^ 12 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 12 := pow_le_pow_right₀ hD1 (by norm_num)
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs265 h * D ^ 11))
      ≤ (2 * Cstep265 * Closs265 h) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs265 h := Closs265_nonneg h
    have hstep : (n : ℝ) * (Closs265 h * D ^ 11)
        ≤ (Cstep265 * D) * (Closs265 h * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs265 h * D ^ 11))
        = (2 * Cstep265 * Closs265 h) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs265 h) * D ^ 12 := by rw [hpow]
  have hE : Cprog * Rbound265 h D * Real.logb 2 (Rbound265 h D) + D
        + 2 * ((n : ℝ) * (Closs265 h * D ^ 11))
      ≤ C0total265 h * D ^ 12 := by
    unfold C0total265
    linarith [hterm1, hterm2, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total265 h * D ^ 12)) ≤ midn := by
    have hfac1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hstep : (2 : ℝ) ^ (-(Cprog * Rbound265 h D
          * Real.logb 2 (Rbound265 h D)))
        * (2 : ℝ) ^ (-D) * ((2 : ℝ) ^ (-(2 * ((n : ℝ)
            * (Closs265 h * D ^ 11)))) * (cardT : ℝ) ^ 2)
        ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn * An ^ 2 := by
      have hmul1 : (2 : ℝ) ^ (-(Cprog * Rbound265 h D
              * Real.logb 2 (Rbound265 h D))) * (2 : ℝ) ^ (-D)
          ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn :=
        mul_le_mul hrankfactor hμn
          (Real.rpow_pos_of_pos (by norm_num) _).le hfac1
      have hnn1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn :=
        mul_nonneg hfac1 hμnn
      have h2 : ((2 : ℝ) ^ (-(Cprog * Rbound265 h D
              * Real.logb 2 (Rbound265 h D))) * (2 : ℝ) ^ (-D))
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs265 h * D ^ 11))))
            * (cardT : ℝ) ^ 2)
          ≤ ((rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn) * An ^ 2 :=
        mul_le_mul hmul1 hAn2 (by positivity) hnn1
      calc (2 : ℝ) ^ (-(Cprog * Rbound265 h D
              * Real.logb 2 (Rbound265 h D)))
            * (2 : ℝ) ^ (-D) * ((2 : ℝ) ^ (-(2 * ((n : ℝ)
                * (Closs265 h * D ^ 11)))) * (cardT : ℝ) ^ 2)
          = ((2 : ℝ) ^ (-(Cprog * Rbound265 h D
              * Real.logb 2 (Rbound265 h D))) * (2 : ℝ) ^ (-D))
            * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs265 h * D ^ 11))))
              * (cardT : ℝ) ^ 2) := by ring
        _ ≤ ((rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn) * An ^ 2 := h2
        _ = (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn * An ^ 2 := by ring
    refine le_trans ?_ (le_trans hstep hmany)
    have hE' : (2 : ℝ) ^ (-(C0total265 h * D ^ 12))
        ≤ (2 : ℝ) ^ (-(Cprog * Rbound265 h D
            * Real.logb 2 (Rbound265 h D))) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs265 h * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    have hmul := mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total265 h * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-(Cprog * Rbound265 h D
                * Real.logb 2 (Rbound265 h D))) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs265 h * D ^ 11))))) := hmul
      _ = (2 : ℝ) ^ (-(Cprog * Rbound265 h D
              * Real.logb 2 (Rbound265 h D)))
            * (2 : ℝ) ^ (-D) * ((2 : ℝ) ^ (-(2 * ((n : ℝ)
                * (Closs265 h * D ^ 11)))) * (cardT : ℝ) ^ 2) := by ring
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total265 h * D ^ 12))
      = Real.exp (-(C0total265 h * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])

/-! ## §10. Main assembly theorem -/

/-- **KMInput230 assembled from the five named inputs** (corrected
range `T.card ≤ M`; see §0 for the literal form's falsity).
`Cexpl265 h` is explicit in the record constants. -/
theorem kmInput230_of_inputs265
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    KMInput230le265 (Cexpl265 h) ∧ 0 < Cexpl265 h := by
  classical
  refine ⟨?_, Cexpl265_pos h⟩
  intro M T hTsub hTpos hTcardle
  have hM1 : 1 ≤ M := by omega
  have hcardTle : T.card ≤ M + 1 := by
    have h1 := Finset.card_le_card hTsub
    rw [Int.card_Icc] at h1
    simp at h1
    exact h1
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) with hd0def
  have hcardTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (T.card : ℝ) := by
    rw [le_div_iff₀ hcardTposR]
    have hcast : (T.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcardTle
    linarith
  have hd0nn : 0 ≤ d0 := by
    rw [hd0def]
    exact Real.logb_nonneg (by norm_num) hratio1
  set c0 : Cfg265 := ⟨1, fun _ => M + 1, initA0265 T⟩ with hc0def
  have hc0sub : c0.2.2 ⊆ box261 c0.2.1 := initA0265_subset hTsub
  have hc0card : c0.2.2.card = T.card := initA0265_card T
  have hc0boxcard : (box261 c0.2.1).card = M + 1 := box261_one_card M
  have hμ0eq : (2 : ℝ) ^ (-d0) = (T.card : ℝ) / ((M : ℝ) + 1) := by
    rw [hd0def, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num)
        (div_pos (by positivity) hcardTposR), inv_div]
  have hdens0 : density265 c0 = (2 : ℝ) ^ (-d0) := by
    unfold density265 density261
    rw [hc0card, hc0boxcard, hμ0eq]
    push_cast
    ring
  set seq : ℕ → Cfg265 := seqCfg265 h d0 c0 with hseqdef
  have hseq0 : seq 0 = c0 := seqCfg265_zero h d0 c0
  have hseqsucc : ∀ i, seq (i + 1) = nextCfg265 h d0 (seq i) :=
    fun i => seqCfg265_succ h d0 c0 i
  have hinvar : ∀ i, (seq i).2.2 ⊆ box261 (seq i).2.1
      ∧ (2 : ℝ) ^ (-d0) ≤ density265 (seq i) := by
    intro i
    induction i with
    | zero =>
      rw [hseq0]
      exact ⟨hc0sub, hdens0.ge⟩
    | succ i ih =>
      rw [hseqsucc i]
      by_cases hcond : (∃ c', StepProps265 h d0 (seq i) c')
          ∧ ¬ManyProps265 (Cprog := Cprog) (seq i)
      · have hstep := nextCfg265_step h d0 (seq i) hcond
        refine ⟨hstep.1, ?_⟩
        have hμnn : (0 : ℝ) ≤ density265 (seq i) := by
          unfold density265
          exact density261_nonneg _ _
        have hge : density265 (seq i)
            ≤ (1 + 1 / 1024) * density265 (seq i) := by
          have h1 : (1 : ℝ) ≤ 1 + 1 / 1024 := by norm_num
          calc density265 (seq i) = 1 * density265 (seq i) := by ring
            _ ≤ (1 + 1 / 1024) * density265 (seq i) :=
                mul_le_mul_of_nonneg_right h1 hμnn
        exact le_trans ih.2 (le_trans hge hstep.2.1)
      · rw [nextCfg265_of_not h d0 _ hcond]
        exact ih
  have hcardpos_seq : ∀ i, 0 < (seq i).2.2.card := by
    intro i
    by_contra hcon
    push_neg at hcon
    have hcard0 : (seq i).2.2.card = 0 := by omega
    have hμ0 : density265 (seq i) = 0 := by
      unfold density265 density261
      rw [hcard0]
      simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hle := (hinvar i).2
    rw [hμ0] at hle
    linarith
  have hstep_at : ∀ i, ¬TerminalAt265 h d0 (seq i) →
      StepProps265 h d0 (seq i) (seq (i + 1)) := by
    intro i hterm
    have hcond : (∃ c', StepProps265 h d0 (seq i) c')
        ∧ ¬ManyProps265 (Cprog := Cprog) (seq i) := by
      unfold TerminalAt265 at hterm
      push_neg at hterm
      exact ⟨hterm.2, hterm.1⟩
    rw [hseqsucc i]
    exact nextCfg265_step h d0 _ hcond
  have hfreeze : ∀ i, TerminalAt265 h d0 (seq i) → seq (i + 1) = seq i := by
    intro i hterm
    rw [hseqsucc i]
    apply nextCfg265_of_not
    rintro ⟨hex, hnmany⟩
    unfold TerminalAt265 at hterm
    rcases hterm with hm | hno
    · exact hnmany hm
    · exact hno hex
  have hfreeze_all : ∀ {j : ℕ}, TerminalAt265 h d0 (seq j) →
      ∀ n, seq (j + n) = seq j := by
    intro j hj n
    induction n with
    | zero => simp
    | succ n ih =>
      have hterm_n : TerminalAt265 h d0 (seq (j + n)) := by
        unfold TerminalAt265 at hj ⊢
        rw [ih]
        exact hj
      have h1 : seq (j + n + 1) = seq (j + n) := hfreeze _ hterm_n
      have h2 : j + (n + 1) = j + n + 1 := by ring
      rw [h2, h1, ih]
  have hnotterm_prefix : ∀ {i : ℕ}, ¬TerminalAt265 h d0 (seq i) →
      ∀ j, j < i → ¬TerminalAt265 h d0 (seq j) := by
    intro i hi j hj htermj
    apply hi
    have h1 : seq i = seq j := by
      have h2 := hfreeze_all htermj (i - j)
      rwa [Nat.add_sub_cancel' hj.le] at h2
    unfold TerminalAt265 at htermj ⊢
    rw [h1]
    exact htermj
  set Dchain : ℝ := d0 + 2 with hDchaindef
  have hDchain1 : (1 : ℝ) ≤ Dchain := by rw [hDchaindef]; linarith [hd0nn]
  have hDchainpos : (0 : ℝ) < Dchain := by linarith
  have hμle : ∀ i, density265 (seq i) ≤ 1 := by
    intro i
    unfold density265
    exact density261_le_one (hinvar i).1
  have hμ0D : (2 : ℝ) ^ (-Dchain) ≤ density265 (seq 0) := by
    rw [hseq0, hdens0]
    show (2 : ℝ) ^ (-(d0 + 2)) ≤ (2 : ℝ) ^ (-d0)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hd0nn]
  have hpre_n : ∀ i, (∀ j, j < i → ¬TerminalAt265 h d0 (seq j)) →
      (i : ℝ) ≤ Cstep265 * Dchain := by
    intro i hi
    have hsteps : ∀ j, j < i →
        (1 + 1 / 1024) * density265 (seq j) ≤ density265 (seq (j + 1)) :=
      fun j hj => (hstep_at j (hi j hj)).2.1
    have hdens := density_iter_prefix810 (μ := fun i => density265 (seq i))
      (γ := 1 / 1024) (by norm_num) i hsteps
    have hle1 : density265 (seq 0) * (1 + 1 / 1024) ^ i ≤ 1 := by
      have h1 : (1 + 1 / 1024) ^ i * density265 (seq 0)
          ≤ density265 (seq i) := hdens
      rw [mul_comm] at h1
      exact le_trans h1 (hμle i)
    have hlog := log_steps_bound261 (ε := 1 / 1024) (d := Dchain)
      (a := density265 (seq 0)) (n := i) (by norm_num) hμ0D hle1
    have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
      Real.log_pos (by norm_num)
    have hstep_eq : Cstep265 * Dchain
        = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
      unfold Cstep265
      ring
    rw [hstep_eq, le_div_iff₀ hlogpos]
    exact hlog
  have hpre_r : ∀ i, (∀ j, j < i → ¬TerminalAt265 h d0 (seq j)) →
      ((seq i).1 : ℝ) ≤ Rbound265 h Dchain := by
    intro i hi
    have hsteps : ∀ j, j < i →
        ((seq (j + 1)).1 : ℝ) ≤ ((seq j).1 : ℝ)
          + (K63 : ℝ) * Dchain ^ 8 :=
      fun j hj => (hstep_at j (hi j hj)).2.2.1
    have hdim := dim_iter_prefix810 (rseq := fun i => (seq i).1)
      (K := K63) (c := 8) (d := Dchain) i hsteps
    have hi_le := hpre_n i hi
    have hr0 : ((seq 0).1 : ℝ) = 1 := by
      rw [hseq0]
      rfl
    rw [hr0] at hdim
    have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * Dchain ^ 8 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
    have hmul : (i : ℝ) * ((K63 : ℝ) * Dchain ^ 8)
        ≤ (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8) :=
      mul_le_mul_of_nonneg_right hi_le hKnn
    have heq : (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
        = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
      calc (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
          = (Cstep265 * (K63 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
        _ = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
            rw [← pow_succ']
    rw [heq] at hmul
    have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
    unfold Rbound265
    linarith [hdim, hmul, hD9ge1]
  obtain ⟨n, hnterm, hnlog, hrn_n, hsn⟩ :=
    exists_terminal810 (TerminalAt := fun i => TerminalAt265 h d0 (seq i))
      (μ := fun i => density265 (seq i)) (rseq := fun i => (seq i).1)
      (s := fun i => Real.logb 2 ((seq i).2.2.card : ℝ))
      (γ := 1 / 1024) (d := Dchain)
      (L := Closs265 h * Dchain ^ 11) (K := K63) (c := 8)
      (by norm_num)
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμ0D)
      hμ0D hμle
      (by
        intro i
        by_cases hterm : TerminalAt265 h d0 (seq i)
        · exact Or.inl hterm
        · exact Or.inr (hstep_at i hterm).2.1)
      (by
        intro i hterm
        exact (hstep_at i hterm).2.2.1)
      (by
        intro i hterm
        show Real.logb 2 ((seq i).2.2.card : ℝ)
            - Closs265 h * Dchain ^ 11
          ≤ Real.logb 2 ((seq (i + 1)).2.2.card : ℝ)
        have hstep := hstep_at i hterm
        have hr_i : ((seq i).1 : ℝ) ≤ Rbound265 h (d0 + 2) :=
          hpre_r i (hnotterm_prefix hterm)
        have hloss := loss_bound265 h hd0nn hr_i
        have hsize_mul := hstep.2.2.2.1
        have hcardpos_i : (0 : ℝ) < ((seq i).2.2.card : ℝ) := by
          exact_mod_cast hcardpos_seq i
        have hexple : -(Closs265 h * (d0 + 2) ^ 11)
            ≤ -(loss265 h d0 (seq i).1) := by linarith [hloss]
        have hge : (2 : ℝ) ^ (-(Closs265 h * Dchain ^ 11))
              * ((seq i).2.2.card : ℝ)
            ≤ ((seq (i + 1)).2.2.card : ℝ) := by
          refine le_trans ?_ hsize_mul
          apply mul_le_mul_of_nonneg_right _ hcardpos_i.le
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexple
        calc Real.logb 2 ((seq i).2.2.card : ℝ) - Closs265 h * Dchain ^ 11
            = Real.logb 2 ((2 : ℝ) ^ (-(Closs265 h * Dchain ^ 11))
                * ((seq i).2.2.card : ℝ)) := by
              rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
                hcardpos_i.ne', logb2_rpow_neg265]
              ring
          _ ≤ Real.logb 2 ((seq (i + 1)).2.2.card : ℝ) :=
              logb2_mono265
                (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hcardpos_i) hge)
  have hmany_n : ManyProps265 (Cprog := Cprog) (seq n) := by
    rcases hnterm with hm | hno
    · exact hm
    · have hstep := step265 h hd0nn (seq n) (hinvar n).1 (hinvar n).2
      rcases hstep with hm | ⟨c', hc'⟩
      · exact hm
      · exact absurd ⟨c', hc'⟩ hno
  have hcount : ∀ i, ((midCount261 (seq i).2.2 : ℕ) : ℝ) ≤ midRepInt T := by
    intro i
    induction i with
    | zero =>
      rw [hseq0]
      exact (initA0265_midCount T).le
    | succ i ih =>
      rw [hseqsucc i]
      by_cases hcond : (∃ c', StepProps265 h d0 (seq i) c')
          ∧ ¬ManyProps265 (Cprog := Cprog) (seq i)
      · exact le_trans (nextCfg265_step h d0 _ hcond).2.2.2.2 ih
      · rw [nextCfg265_of_not h d0 _ hcond]
        exact ih
  have hn_le : (n : ℝ) ≤ Cstep265 * (d0 + 2) := by
    have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
      Real.log_pos (by norm_num)
    have hstep_eq : Cstep265 * (d0 + 2)
        = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
      rw [hDchaindef]
      unfold Cstep265
      ring
    rw [hstep_eq, le_div_iff₀ hlogpos]
    exact hnlog
  have hrn_n' : ((seq n).1 : ℝ) ≤ Rbound265 h (d0 + 2) := by
    have hr0 : ((seq 0).1 : ℝ) = 1 := by
      rw [hseq0]
      rfl
    rw [hr0] at hrn_n
    have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * Dchain ^ 8 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
    have hn_le' : (n : ℝ) ≤ Cstep265 * Dchain := hn_le
    have hmul : (n : ℝ) * ((K63 : ℝ) * Dchain ^ 8)
        ≤ (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8) :=
      mul_le_mul_of_nonneg_right hn_le' hKnn
    have heq : (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
        = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
      calc (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
          = (Cstep265 * (K63 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
        _ = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
            rw [← pow_succ']
    rw [heq] at hmul
    have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
    have htarget : ((seq n).1 : ℝ) ≤ Rbound265 h Dchain := by
      unfold Rbound265
      linarith [hrn_n, hmul, hD9ge1]
    exact htarget
  have hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * (d0 + 2) ^ 11)))
      * (T.card : ℝ) ≤ ((seq n).2.2.card : ℝ) := by
    have hcardpos_n : (0 : ℝ) < ((seq n).2.2.card : ℝ) := by
      exact_mod_cast hcardpos_seq n
    have hs0eq : Real.logb 2 ((seq 0).2.2.card : ℝ)
        = Real.logb 2 (T.card : ℝ) := by
      rw [hseq0]
      show Real.logb 2 (c0.2.2.card : ℝ) = Real.logb 2 (T.card : ℝ)
      rw [hc0card]
    rw [hs0eq] at hsn
    have hLHS : (2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * Dchain ^ 11)))
          * (T.card : ℝ)
        = (2 : ℝ) ^ (Real.logb 2 (T.card : ℝ)
            - (n : ℝ) * (Closs265 h * Dchain ^ 11)) := by
      have e1 : (2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * Dchain ^ 11)))
            * (T.card : ℝ)
          = (2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * Dchain ^ 11)))
            * (2 : ℝ) ^ (Real.logb 2 (T.card : ℝ)) := by
        rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1) hcardTposR]
      rw [e1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have htarget : (2 : ℝ) ^ (-((n : ℝ) * (Closs265 h * Dchain ^ 11)))
          * (T.card : ℝ)
        ≤ ((seq n).2.2.card : ℝ) := by
      rw [hLHS, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1) hcardpos_n]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsn
    exact htarget
  have hμn' : (2 : ℝ) ^ (-(d0 + 2)) ≤ density265 (seq n) := by
    refine le_trans ?_ (hinvar n).2
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hd0nn]
  have hμnn' : (0 : ℝ) ≤ density265 (seq n) := by
    unfold density265
    exact density261_nonneg _ _
  have hm : ((seq n).1 : ℝ) ^ (-(Cprog * ((seq n).1 : ℝ)))
      * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
      ≤ midRepInt T := by
    have hm1 : ((seq n).1 : ℝ) ^ (-(Cprog * ((seq n).1 : ℝ)))
        * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
        ≤ ((midCount261 (seq n).2.2 : ℕ) : ℝ) := hmany_n
    exact le_trans hm1 (hcount n)
  exact final_arith265 h hM1 hTpos hTcardle hd0nn hd0def hm hμn' hAn
    hn_le hrn_n' hμnn'

/-- The literal `KMInput230 (Cexpl265 h)` modulo the edge case
`T.card > M` (which includes the unsatisfiable `M = 1, T = {0,1}`
case; see `not_kmInput230265`). -/
theorem kmInput230_full_of_inputs265
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css)
    (hedge : ∀ (M : ℕ) (T : Finset ℤ),
      T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card → M < T.card →
      (T.card : ℝ) ^ 2
        * Real.exp (-(Cexpl265 h
            * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ midRepInt T) :
    KMInput230 (Cexpl265 h) := by
  intro M T hsub hpos
  by_cases hle : T.card ≤ M
  · exact (kmInput230_of_inputs265 h).1 M T hsub hpos hle
  · exact hedge M T hsub hpos (lt_of_not_ge hle)

end Erdos787Analytic.Sub302KmAssembly

#print axioms Erdos787Analytic.Sub302KmAssembly.not_kmInput230265
#print axioms Erdos787Analytic.Sub302KmAssembly.step265
#print axioms Erdos787Analytic.Sub302KmAssembly.loss_bound265
#print axioms Erdos787Analytic.Sub302KmAssembly.final_arith265
#print axioms Erdos787Analytic.Sub302KmAssembly.kmInput230_of_inputs265
#print axioms Erdos787Analytic.Sub302KmAssembly.kmInput230_full_of_inputs265
