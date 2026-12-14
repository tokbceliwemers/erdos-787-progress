import Erdos787Analytic.Sub539Equid
import Erdos787Analytic.Sub541Pull
import Erdos787Analytic.Sub523Cover
import Erdos787Analytic.Sub535Dens490km
import Erdos787Analytic.Sub518Evens
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub410Iteration
import Erdos787Analytic.Sub411ArbitraryBox
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub406Step403
import Erdos787Analytic.Sub399Capstone13
import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub312Bridges

/-!
# Sub494 — `EquidZMod490` at produced tuples, second attempt:
KM pullback from Sub541Pull, GAP-thin closure, honest interfaces

Scratch only: `C:\Temp\opencode\sub494_equid2.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub494_equid2.lean` (retry once). No `sorry`.
Namespace `Erdos787Analytic.Sub544Equid2`.

## Verdict (details in the `.md`)

* **Pullback493, provenance form: discharged modulo `UniformStepPull407`**
  (`pullback493_provenance494`). Sub541 `km_dichotomy_pull492` returns the
  terminal dense piece `T` *with* `PullData T A0 φ`; `PullData` is converted
  to Sub539 `StepPullback493` (`stepPullback_of_pullData494`, the two notions
  coincide — forward midpoint preservation + injectivity), and if some
  terminal side is `≥ 4kf-2`, Meshalkin (`exists_AP_in_dense_box`, which
  needs every `Ms i > 0`, proved from positive density as
  `Ms_pos_of_density494`) gives a length-`2kf` AP in `T`, hence in `A0`
  (`PullData.exists_AP`). The remaining disjunct is exactly Sub541's thin
  terminal box. Sub539's `Pullback493` as quantified over bare numerics is
  *not* asserted: it is stronger than the provenance statement.
* **Piece pair counts are exact** (`pairCount_piece_eq494`):
  at a cover datum, a parity-homogeneous piece `V_{t,p}` has
  `pairCountZ490 (t+Q) V_{t,p} = |V_{t,p}|²` (Sub523 midpoint lemma +
  Sub539 `pairCount ≤ |V|²`). So the piece inequality is `|V|² ≤ R·pairSet`.
* **Small pieces are free** (diagonal): `pairSet241c` counts ordered pairs
  `(a,b) ∈ V²` with `a+b ∈ 2S`, *including* `(a,a)`, so `|V| ≤ pairSet`
  (`Sub241cPairstep.card_le_pairSet241c`, §0 checked against the def).
  Hence `|V| ≤ R ⇒ |V|² ≤ R·pairSet` (Sub539 `pairCount_le_of_card_le493`).
  A violator forces `R < |V|` and `R < |signedBox|` (Sub539).
* **GAP-thin subcase closed unconditionally** (new): if every cover side
  `L i ≤ 2kf`, then `|signedBox| ≤ (4kf)^d` with `d ≤ 8000·log kf + 24001`,
  and `d·log(4kf) ≤ kf` for `kf ≥ 10^12` (`dim_mul_log_four_le_kf494`).
  With the strong cover budget `dim·log2 + ET490 ≤ 5kf`
  (`cover_budget_strong494`, reproved here — Sub523 export is only
  `≤ 363kf`), the chosen `ER494 = 363kf + log 8 − dim·log2 − ET490`
  satisfies `kf ≤ ER494`, so `|V| ≤ |signedBox| ≤ exp(kf) ≤ R` and the
  diagonal bound closes the piece. No KM used.
* **Thin KM terminal, `j = 0`: closed unconditionally** (in
  `equidZMod494`): size `|Ã| ≤ |T| ≤ ∏Ms i ≤ (4kf)^s` with `s ≤ 2`, so
  `|Ã| ≤ (4kf)² = exp(2·log(4kf)) ≤ exp(kf) ≤ R`.
* **Many-triples and thin (`j ≥ 1`) branches: named interfaces, and both
  are budget-incompatible for `kf ≤ 10^80`** (proved):
  `ManyBound494 ER d0u := J407 B407·(d0u+2)^12·log 2 ≤ ER` is exactly
  Sub539's many-triples budget; it contradicts `ER ≤ 363kf + log 8`
  (`manyBound_incompat494`, Sub539 numerics `≥ 10^86`). `ThinBound494`
  (the thin size exponent `j·B407·(d0+2)^11·log 2 + s·log(4kf) ≤ ER` for
  `j ≥ 1`) contradicts the same budget already at `j = 1, s = 0` when
  `1 ≤ Cstep265·d0u` (`thinBound_incompat494`), since the exponent is
  `≥ 10^83`. So `equidZMod494` below is **modulo `UniformStepPull407 B407`
  (sibling interface) + `ManyBound494` + `ThinBound494`**, and in the
  range `10^12 ≤ kf ≤ 10^80` its interface hypotheses are jointly
  inconsistent with the Sub523 budget: the Fin-1 KM route does *not*
  close `EquidZMod490` within `363·kf`. Applying KM to `X''` instead of
  `Ã` does not fix this: it lower-bounds midpoints in `Ã`, while
  `EquidZMod490` needs an *upper* bound on pairs with sum in `t+Q`
  (`pairCount = |V|²` here, so it needs a *lower* bound on `pairSet`
  of strength `|V|²/R` — exactly `ManyBound494`). Honest verdict:
  reduction + provenance pullback + GAP-thin/`j=0` closures proved;
  remaining obstruction is precisely the two named interfaces, both
  false (incompatible with budget) in range. The Fin-1 box/density
  datum (`hboxdens`, Sub539's, without the `Pullback493` conjunct —
  that conjunct is discharged here) remains an explicit hypothesis.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub523Cover
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub518Evens
open Erdos787Analytic.Sub503Transfer
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub412KMFinal
open Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub405Local403.Local
open Erdos787Analytic.Sub406Step403
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub541Pull
open Erdos787Analytic.Sub539Equid
open scoped Pointwise

namespace Erdos787Analytic.Sub544Equid2

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

/-! ## §0. `pairSet241c` checked: ordered pairs, diagonal included -/

/-- `pairSet241c S V = #{(a,b) ∈ V ×ˢ V : a + b ∈ 2S}` (Sub241c def,
`Sub241cPairstep:127-129`): **ordered** pairs, diagonal `(a,a)` included
(since `a + a ∈ 2S` for `a ∈ S`). Hence `|V| ≤ pairSet241c S V` for
`V ⊆ S` (`card_le_pairSet241c`), which is the `small-piece diagonal term`:
no `|Ã| − |Ã|/Ramsey`-type loss, and `max(pairSet, |V|) = pairSet`. -/
theorem pairSet241c_spec494 {N : ℕ} [NeZero N] {S V : Finset (ZMod N)} :
    pairSet241c S V =
      ((((V ×ˢ V).filter
        (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)) := rfl

/-- Diagonal bound, restated: `|V| ≤ pairSet241c S V` for `V ⊆ S`. -/
theorem card_le_pairSet494 {N : ℕ} [NeZero N] {S V : Finset (ZMod N)}
    (hVS : V ⊆ S) : (V.card : ℝ) ≤ pairSet241c S V :=
  Sub241cPairstep.card_le_pairSet241c hVS

/-- **Small pieces are free** (Sub539 `pairCount_le_of_card_le493`):
`|V| ≤ R` and `V ⊆ S` give `pairCountZ490 W V ≤ R · pairSet241c S V`. -/
theorem pairCount_le_of_card_le494 {N : ℕ} [NeZero N] {S W V : Finset (ZMod N)}
    (hVS : V ⊆ S) {R : ℝ} (hR : 0 ≤ R) (hcard : (V.card : ℝ) ≤ R) :
    pairCountZ490 W V ≤ R * pairSet241c S V :=
  Sub539Equid.pairCount_le_of_card_le493 hVS hR hcard

/-- A violator forces `R < |V|` (Sub539 `lt_card_of_violator493`). -/
theorem lt_card_of_violator494 {N : ℕ} [NeZero N] {S W V : Finset (ZMod N)}
    (hVS : V ⊆ S) {R : ℝ} (hR : 0 ≤ R)
    (hviol : R * pairSet241c S V < pairCountZ490 W V) :
    R < (V.card : ℝ) :=
  Sub539Equid.lt_card_of_violator493 hVS hR hviol

/-- A violator forces `R < |signedBox490 L|` (Sub539
`lt_signedBox_of_violator493`, via `pairCount ≤ |V|·|midSet| ≤ |V|·|W|`). -/
theorem lt_signedBox_of_violator494 {N d : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {t : ZMod N} {V : Finset (ZMod N)}
    (hVS : V ⊆ S) (hVne : V.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hviol : R * pairSet241c S V <
      pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L)) V) :
    R < ((signedBox490 L).card : ℝ) :=
  Sub539Equid.lt_signedBox_of_violator493 hVS hVne hR hviol

/-! ## §1. Pullback discharge: `PullData` = `StepPullback493`, provenance form -/

/-- **Sub541 `PullData` → Sub539 `StepPullback493`** (same data:
image, injectivity on `T`, forward midpoint preservation). -/
theorem stepPullback_of_pullData494 {s r : ℕ} {T : Finset (Fin s → ℤ)}
    {A : Finset (Fin r → ℤ)} {φ : (Fin s → ℤ) → (Fin r → ℤ)}
    (hφ : PullData T A φ) : StepPullback493 A T φ := by
  refine ⟨hφ.1, ?_, hφ.2.2⟩
  intro x hx y hy hxy
  exact hφ.2.1 x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy

/-- **Sub539 `StepPullback493` → Sub541 `PullData`** (converse). -/
theorem pullData_of_stepPullback494 {s r : ℕ} {T : Finset (Fin s → ℤ)}
    {A : Finset (Fin r → ℤ)} {φ : (Fin s → ℤ) → (Fin r → ℤ)}
    (hφ : StepPullback493 A T φ) : PullData T A φ := by
  refine ⟨hφ.1, ?_, hφ.2.2⟩
  intro x hx y hy hxy
  exact hφ.2.1 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy

/-- **All terminal sides positive**: density `≥ 1 − ε`, `ε < 1`, in
`box261 Ms` forces `0 < Ms i` for every `i` (else the box is empty and
the density is `0`). -/
theorem Ms_pos_of_density494 {s : ℕ} {Ms : Fin s → ℕ} {T : Finset (Fin s → ℤ)}
    {ε : ℝ} (hε : ε < 1) (hT : T ⊆ box261 Ms)
    (hdens : 1 - ε ≤ density261 T (box261 Ms)) : ∀ i, 0 < Ms i := by
  intro i
  by_contra hcon
  push_neg at hcon
  have hzi : Ms i = 0 := by omega
  have hcard0 : (box261 Ms).card = 0 := by
    rw [card_box261]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzi
  have hTcard0 : T.card = 0 := by
    have hle := Finset.card_le_card hT
    rw [hcard0] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hTempty : T = ∅ := Finset.card_eq_zero.mp hTcard0
  rw [hTempty] at hdens
  simp only [density261, Finset.card_empty, Nat.cast_zero, zero_div] at hdens
  linarith

/-- **Pullback493 discharged in provenance form** (modulo
`UniformStepPull407 B407`, from Sub541 `km_dichotomy_pull492`):
for `A0 ⊆ box261 Ns0` of density `≥ 2^{-d0}` with `max 2 r0 ≤ 2`, either
the many-triples bound for `A0`, or a dense terminal piece `T` with
`PullData T A0 φ` — hence `StepPullback493 A0 T φ` — *and* a length-`2kf`
AP in `T` and in `A0` (when some side `≥ 4kf-2`; Meshalkin), or the thin
terminal piece (all sides `< 4kf-2`). This is the statement Sub539's
`equidZMod490_of_pullback493` consumes, with `Pullback493` replaced by
this trichotomy (the thin disjunct is the new named remainder). -/
theorem pullback493_provenance494 {kf r0 : ℕ} {Ns0 : Fin r0 → ℕ}
    {A0 : Finset (Fin r0 → ℤ)} {d0 : ℝ} (hk : 2 ≤ kf) (hd0 : 0 ≤ d0)
    (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2)
    (hstep : UniformStepPull407 B407) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ (∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
          T ⊆ box261 Ms ∧
          1 - epsilon493 kf ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ ∧
          StepPullback493 A0 T φ ∧
          (∃ a d : Fin s → ℤ, d ≠ 0 ∧ ∀ jj < 2 * kf, a + jj • d ∈ T) ∧
          (∃ a0 d0v : Fin r0 → ℤ, d0v ≠ 0 ∧ ∀ jj < 2 * kf, a0 + jj • d0v ∈ A0))
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
          T ⊆ box261 Ms ∧
          1 - epsilon493 kf ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ ∧
          ∀ i, Ms i < 4 * kf - 2 := by
  rcases km_dichotomy_pull492 (ε := epsilon493 kf) hd0 hsub0 hdens0 hr0
      (epsilon493_pos493 hk) (epsilon493_lt_one493 hk) hstep with
    hmany | ⟨j, s, Ms, T, φ, hTsub, hdensT, hsize, hrank, hmid, hj, hφ⟩
  · exact Or.inl hmany
  · by_cases hside : ∃ i0, 4 * kf - 2 ≤ Ms i0
    · obtain ⟨i0, hi0⟩ := hside
      have hMs : ∀ i, 0 < Ms i :=
        Ms_pos_of_density494 (epsilon493_lt_one493 hk) hTsub hdensT
      have hdens' : 1 - 1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)))
          ≤ density261 T (box261 Ms) := by
        have he : epsilon493 kf
            = 1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ))) := by
          simp only [epsilon493]
        rw [he] at hdensT
        exact hdensT
      obtain ⟨a, d, hd, hAPt⟩ :=
        exists_AP_in_dense_box hk hMs hTsub hdens' i0 hi0
      obtain ⟨a0, d0v, hd0v, hAPa⟩ := hφ.exists_AP hd (by omega) hAPt
      have hdensT' : 1 - epsilon493 kf ≤ density261 T (box261 Ms) := by
        have he : epsilon493 kf
            = 1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ))) := by
          simp only [epsilon493]
        rw [he]
        exact hdens'
      refine Or.inr (Or.inl ⟨j, s, Ms, T, φ, hTsub, hdensT', hsize, hrank,
        hmid, hj, hφ, stepPullback_of_pullData494 hφ, ⟨a, d, hd, hAPt⟩,
        ⟨a0, d0v, hd0v, hAPa⟩⟩)
    · refine Or.inr (Or.inr ⟨j, s, Ms, T, φ, hTsub, hdensT, hsize, hrank,
        hmid, hj, hφ, ?_⟩)
      intro i
      by_contra hcon
      push_neg at hcon
      exact hside ⟨i, hcon⟩

/-- **Fin-1 AP → ℤ AP**: a length-`L` AP in `A.image intEmb493`
(`intEmb493 x = fun _ => x`) with nonzero step gives a ℤ AP in `A`
(Sub539's Fin-1 conversion, isolated). -/
theorem exists_intAP_of_fin1AP494 {A : Finset ℤ} {x0 step : Fin 1 → ℤ}
    (hstep : step ≠ 0) {L : ℕ} (hL2 : 2 ≤ L)
    (hAP : ∀ j < L, x0 + j • step ∈ A.image intEmb493) :
    ∃ a0 s : ℤ, s ≠ 0 ∧ ∀ j < L, a0 + (j : ℤ) * s ∈ A := by
  have hy0mem : x0 ∈ A.image intEmb493 := by
    have h := hAP 0 (by omega)
    simpa using h
  obtain ⟨a0, ha0A, hy0eq⟩ := Finset.mem_image.mp hy0mem
  have hy00 : x0 0 = a0 := (congrFun hy0eq 0).symm
  have hs0 : step 0 ≠ 0 := by
    intro hd0v
    apply hstep
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Pi.zero_apply]
    exact hd0v
  refine ⟨a0, step 0, hs0, fun j hj => ?_⟩
  obtain ⟨a, haA, haeq⟩ := Finset.mem_image.mp (hAP j hj)
  have hval : a = a0 + (j : ℤ) * step 0 := by
    have h0 := congrFun haeq 0
    simp only [Pi.add_apply, nsmul_eq_mul] at h0
    rw [hy00] at h0
    exact h0
  rw [← hval]
  exact haA

/-! ## §2. Piece pair counts are exact at a cover datum -/

/-- **Exact piece pair count**: for `V` inside one translated signed GAP
box with constant parity vector, every pair has its midpoint in `t + Q`
(Sub523 `gap_midpoint_mem_translated_boxZ490`), so
`pairCountZ490 (t+Q) V = |V|²` (with Sub539 `pairCount ≤ |V|²`).
Hence the `EquidZMod490` piece inequality at `V_{t,p}` is exactly
`|V_{t,p}|² ≤ R · pairSet241c S V_{t,p}` — KM on `Ã` supplies lower
bounds on `pairSet` (via `midCount ≤ pairSet`), never upper bounds on
`pairCount`; the many-triples branch is therefore the *only* KM input
that can close a violator, at cost `1/c0`. -/
theorem pairCount_piece_eq494 {N d : ℕ} [NeZero N] {c : Fin d → ZMod N}
    {L : Fin d → ℕ} {coordOf : ZMod N → Fin d → ℤ} {t : ZMod N}
    {V : Finset (ZMod N)}
    (hrep : ∀ a ∈ V, coordOf a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coordOf a))
    (hpar : ∀ a ∈ V, ∀ b ∈ V, parityVecZ490 coordOf a = parityVecZ490 coordOf b) :
    pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L)) V = (V.card : ℝ) ^ 2 :=
  le_antisymm Sub539Equid.pairCountZ490_le_card_sq493
    (Sub523Cover.card_sq_le_pairCount_translatedZ490 hrep hpar)

/-- A piece's card is at most the signed box card (coordinates injective
on the piece, Sub539 `coordSet_card493`). -/
theorem card_piece_le_signedBox494 {N d : ℕ} [NeZero N] {c : Fin d → ZMod N}
    {L : Fin d → ℕ} {coordOf : ZMod N → Fin d → ℤ} {t : ZMod N}
    {V : Finset (ZMod N)}
    (hrep : ∀ a ∈ V, coordOf a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coordOf a)) :
    (V.card : ℝ) ≤ ((signedBox490 L).card : ℝ) := by
  have himg : V.image coordOf ⊆ signedBox490 L := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (hrep a ha).1
  have hcard := Finset.card_le_card himg
  rw [Sub539Equid.coordSet_card493 hrep] at hcard
  exact_mod_cast hcard

/-! ## §3. Numerics: logs, strong cover budget, `ER494`, signed-box volume -/

/-- `log kf ≤ kf / 250000000` for `kf ≥ 10^12` (Sub523 sqrt bound). -/
theorem log_kf_le494 {kf : ℕ} (hkf12 : 10 ^ 12 ≤ kf) :
    Real.log (kf : ℝ) ≤ (kf : ℝ) / 250000000 := by
  have hLsqrt : Real.log (kf : ℝ) ≤ Real.sqrt (kf : ℝ) / 250 :=
    Sub523Cover.log_le_sqrt_div490_spec hkf12
  have hkfR : (10 : ℝ) ^ 12 ≤ (kf : ℝ) := by exact_mod_cast hkf12
  have hKpos : (0 : ℝ) < (kf : ℝ) := by positivity
  have hs106 : (1000000 : ℝ) ≤ Real.sqrt (kf : ℝ) := by
    have h1 : Real.sqrt ((10 : ℝ) ^ 12) = 1000000 := by
      rw [show ((10 : ℝ) ^ 12) = (1000000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt ((10 : ℝ) ^ 12) ≤ Real.sqrt (kf : ℝ) :=
      Real.sqrt_le_sqrt hkfR
    rwa [h1] at h2
  have hsK : (1000000 : ℝ) * Real.sqrt (kf : ℝ) ≤ (kf : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hs106 (Real.sqrt_nonneg (kf : ℝ))
    rwa [Real.mul_self_sqrt hKpos.le] at h
  have hs_le : Real.sqrt (kf : ℝ) ≤ (kf : ℝ) / 1000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    linarith
  linarith [hLsqrt, hs_le]

/-- `(log kf)² ≤ kf / 62500` for `kf ≥ 10^12`. -/
theorem log_kf_sq_le494 {kf : ℕ} (hkf12 : 10 ^ 12 ≤ kf) :
    (Real.log (kf : ℝ)) ^ 2 ≤ (kf : ℝ) / 62500 := by
  have hLsqrt : Real.log (kf : ℝ) ≤ Real.sqrt (kf : ℝ) / 250 :=
    Sub523Cover.log_le_sqrt_div490_spec hkf12
  have hLnn : 0 ≤ Real.log (kf : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ kf))
  have h := pow_le_pow_left₀ hLnn hLsqrt 2
  have heq : (Real.sqrt (kf : ℝ) / 250) ^ 2 = (kf : ℝ) / 62500 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  rwa [heq] at h

/-- `log (4kf) ≤ log kf + 2`. -/
theorem log_four_kf_le494 {kf : ℕ} (hkf12 : 10 ^ 12 ≤ kf) :
    Real.log (4 * (kf : ℝ)) ≤ Real.log (kf : ℝ) + 2 := by
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have e : Real.log (4 * (kf : ℝ)) = Real.log 4 + Real.log (kf : ℝ) :=
    Real.log_mul (by norm_num) hkpos.ne'
  rw [e]
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h2 := Sub523Cover.log_two_le_one490
    have ee : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [ee]
    linarith
  linarith

/-- `2·log(4kf) ≤ kf` for `kf ≥ 10^12` (the `j = 0` thin bound). -/
theorem two_mul_log_four_kf_le494 {kf : ℕ} (hkf12 : 10 ^ 12 ≤ kf) :
    2 * Real.log (4 * (kf : ℝ)) ≤ (kf : ℝ) := by
  have h1 := log_four_kf_le494 hkf12
  have h2 := log_kf_le494 hkf12
  have hkfR : (10 : ℝ) ^ 12 ≤ (kf : ℝ) := by exact_mod_cast hkf12
  have h12 : ((10 : ℝ) ^ 12) = 1000000000000 := by norm_num
  linarith [h1, h2, hkfR, h12]

/-- **Strong cover budget**: `dim·log 2 + ET490 ≤ 5·kf` for
`kf ≥ 10^12`, `Gc ≤ 8000·log kf + 24000` (Sub523 `cover_budget490` proof,
strengthened conclusion — in fact `≤ 4kf` by the same estimates; the
exported Sub523 statement is only `≤ 363kf`, which does not leave room
for `ER ≥ kf`). -/
theorem cover_budget_strong494 {kf Gc : ℕ} (hkf12 : 10 ^ 12 ≤ kf)
    (hGc : (Gc : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000) :
    (((Gc + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Gc ≤ 5 * (kf : ℝ) := by
  have hkfR : (10 : ℝ) ^ 12 ≤ (kf : ℝ) := by exact_mod_cast hkf12
  have h12 : ((10 : ℝ) ^ 12) = 1000000000000 := by norm_num
  have hKnn : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hLnn : 0 ≤ Real.log (kf : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ kf))
  have hLsmall := log_kf_le494 hkf12
  have hLsq := log_kf_sq_le494 hkf12
  have hGnn : (0 : ℝ) ≤ (Gc : ℝ) := Nat.cast_nonneg _
  have hRpos : (0 : ℝ) < (Gc : ℝ) + 1 := by linarith
  have hRle : (Gc : ℝ) + 1 ≤ 24001 * (Real.log (kf : ℝ) + 1) := by linarith [hGc, hLnn]
  have hlog24001 : Real.log 24001 ≤ 15 := by
    have h := Sub523Cover.log_le_of_le_pow2_490 (n := 15) (by norm_num)
      (by norm_num : (24001 : ℝ) ≤ (2 : ℝ) ^ 15)
    simpa using h
  have hlog200 : Real.log 200 ≤ 8 := by
    have h := Sub523Cover.log_le_of_le_pow2_490 (n := 8) (by norm_num)
      (by norm_num : (200 : ℝ) ≤ (2 : ℝ) ^ 8)
    simpa using h
  have hlog20 : Real.log 20 ≤ 5 := by
    have h := Sub523Cover.log_le_of_le_pow2_490 (n := 5) (by norm_num)
      (by norm_num : (20 : ℝ) ≤ (2 : ℝ) ^ 5)
    simpa using h
  have hlogR : Real.log ((Gc : ℝ) + 1) ≤ 15 + Real.log (kf : ℝ) := by
    calc Real.log ((Gc : ℝ) + 1)
        ≤ Real.log (24001 * (Real.log (kf : ℝ) + 1)) :=
          Real.log_le_log hRpos hRle
      _ = Real.log 24001 + Real.log (Real.log (kf : ℝ) + 1) :=
          Real.log_mul (by norm_num) (by positivity : Real.log (kf : ℝ) + 1 ≠ 0)
      _ ≤ 15 + Real.log (kf : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < Real.log (kf : ℝ) + 1 by linarith [hLnn])
          linarith [hlog24001, h1]
  have hlog200R2 : Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
      ≤ 38 + 2 * Real.log (kf : ℝ) := by
    have e : Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
        = Real.log 200 + 2 * Real.log ((Gc : ℝ) + 1) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hRpos.ne'), Real.log_pow]
      push_cast
      ring
    rw [e]
    linarith [hlog200, hlogR]
  have hlog20R : Real.log (20 * ((Gc : ℝ) + 1)) ≤ 20 + Real.log (kf : ℝ) := by
    have e : Real.log (20 * ((Gc : ℝ) + 1))
        = Real.log 20 + Real.log ((Gc : ℝ) + 1) :=
      Real.log_mul (by norm_num) hRpos.ne'
    rw [e]
    linarith [hlog20, hlogR]
  have hET0 : ET490 Gc ≤ ((Gc : ℝ) + 1) * (58 + 3 * Real.log (kf : ℝ)) := by
    have h1 : ((Gc : ℝ) + 1) * Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
        ≤ ((Gc : ℝ) + 1) * (38 + 2 * Real.log (kf : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog200R2 (by positivity)
    have h2 : (Gc : ℝ) * Real.log (20 * ((Gc : ℝ) + 1))
        ≤ ((Gc : ℝ) + 1) * (20 + Real.log (kf : ℝ)) := by
      calc (Gc : ℝ) * Real.log (20 * ((Gc : ℝ) + 1))
          ≤ (Gc : ℝ) * (20 + Real.log (kf : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog20R hGnn
        _ ≤ ((Gc : ℝ) + 1) * (20 + Real.log (kf : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith [hLnn])
    unfold ET490
    calc ((Gc : ℝ) + 1) * Real.log (200 * ((Gc : ℝ) + 1) ^ 2)
          + (Gc : ℝ) * Real.log (20 * ((Gc : ℝ) + 1))
        ≤ ((Gc : ℝ) + 1) * (38 + 2 * Real.log (kf : ℝ))
          + ((Gc : ℝ) + 1) * (20 + Real.log (kf : ℝ)) := add_le_add h1 h2
      _ = ((Gc : ℝ) + 1) * (58 + 3 * Real.log (kf : ℝ)) := by ring
  have hET1 : ET490 Gc
      ≤ 24000 * (Real.log (kf : ℝ)) ^ 2 + 536003 * Real.log (kf : ℝ) + 1392058 := by
    have hle : ((Gc : ℝ) + 1) * (58 + 3 * Real.log (kf : ℝ))
        ≤ (8000 * Real.log (kf : ℝ) + 24001) * (58 + 3 * Real.log (kf : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [hGc]) (by linarith [hLnn])
    have heq : (8000 * Real.log (kf : ℝ) + 24001) * (58 + 3 * Real.log (kf : ℝ))
        = 24000 * (Real.log (kf : ℝ)) ^ 2 + 536003 * Real.log (kf : ℝ) + 1392058 := by
      ring
    rw [heq] at hle
    exact le_trans hET0 hle
  have hdimlog : ((Gc : ℝ) + 1) * Real.log 2 ≤ (Gc : ℝ) + 1 := by
    calc ((Gc : ℝ) + 1) * Real.log 2 ≤ ((Gc : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left Sub523Cover.log_two_le_one490 (by linarith)
      _ = (Gc : ℝ) + 1 := mul_one _
  have h24000L2 : 24000 * (Real.log (kf : ℝ)) ^ 2 ≤ (kf : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hLsq (show (0 : ℝ) ≤ 24000 by norm_num)
    linarith [h, hKnn]
  have h536 : 536003 * Real.log (kf : ℝ) ≤ (kf : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hLsmall (show (0 : ℝ) ≤ 536003 by norm_num)
    linarith [h, hKnn]
  have hconst : (1392058 : ℝ) ≤ (kf : ℝ) := by linarith [hkfR, h12]
  have hGc1le : (Gc : ℝ) + 1 ≤ (kf : ℝ) := by
    have h8000 : 8000 * Real.log (kf : ℝ) ≤ 8000 * ((kf : ℝ) / 250000000) :=
      mul_le_mul_of_nonneg_left hLsmall (by norm_num)
    linarith [hGc, h8000, hkfR, h12, hKnn]
  have hcast : (((Gc + 1 : ℕ)) : ℝ) = (Gc : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith [hdimlog, hET1, h24000L2, h536, hconst, hGc1le]

/-- `ET490 Gc ≥ 0` (logs of quantities `≥ 1`). -/
theorem ET490_nonneg494 (Gc : ℕ) : 0 ≤ ET490 Gc := by
  have hGcnn : (0 : ℝ) ≤ (Gc : ℝ) := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 200 * ((Gc : ℝ) + 1) ^ 2 := by
    have hsq : (1 : ℝ) ≤ ((Gc : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (by linarith)
    nlinarith [hsq]
  have h2 : (1 : ℝ) ≤ 20 * ((Gc : ℝ) + 1) := by linarith
  unfold ET490
  exact add_nonneg (mul_nonneg (by linarith) (Real.log_nonneg h1))
    (mul_nonneg hGcnn (Real.log_nonneg h2))

/-- The exponent budget left for `ER` at a cover datum. -/
noncomputable def ER494 (kf Gc : ℕ) : ℝ :=
  363 * (kf : ℝ) + Real.log 8 - (((Gc + 1 : ℕ)) : ℝ) * Real.log 2 - ET490 Gc

/-- `ER494 ≤ 363kf + log 8` (the discarded terms are nonnegative). -/
theorem ER494_le494 (kf Gc : ℕ) :
    ER494 kf Gc ≤ 363 * (kf : ℝ) + Real.log 8 := by
  have hdim : (0 : ℝ) ≤ (((Gc + 1 : ℕ)) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hET := ET490_nonneg494 Gc
  unfold ER494
  linarith

/-- `kf ≤ ER494` under the strong cover budget (room for the GAP-thin
and `j = 0` thin closures). -/
theorem kf_le_ER494494 {kf Gc : ℕ} (hkf12 : 10 ^ 12 ≤ kf)
    (hGc : (Gc : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000) :
    (kf : ℝ) ≤ ER494 kf Gc := by
  have hstrong := cover_budget_strong494 hkf12 hGc
  have hlog8 : (0 : ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hkfpos : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  unfold ER494
  linarith [hstrong, hlog8, hkfpos]

/-- **GAP-thin volume in log form**: `d·log(4kf) ≤ kf` for
`d = Gc+1 ≤ 8000·log kf + 24001`, `kf ≥ 10^12`. -/
theorem dim_mul_log_four_le_kf494 {kf Gc : ℕ} (hkf12 : 10 ^ 12 ≤ kf)
    (hGc : (Gc : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24000) :
    (((Gc + 1 : ℕ)) : ℝ) * Real.log (4 * (kf : ℝ)) ≤ (kf : ℝ) := by
  have hLnn : 0 ≤ Real.log (kf : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ kf))
  have hLsmall := log_kf_le494 hkf12
  have hLsq := log_kf_sq_le494 hkf12
  have hcast : (((Gc + 1 : ℕ)) : ℝ) = (Gc : ℝ) + 1 := by push_cast; ring
  have hdle : (((Gc + 1 : ℕ)) : ℝ) ≤ 8000 * Real.log (kf : ℝ) + 24001 := by
    rw [hcast]; linarith [hGc]
  have hlogle := log_four_kf_le494 hkf12
  have hkf1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast (by omega : 1 ≤ kf)
  have hlognn : (0 : ℝ) ≤ Real.log (4 * (kf : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hprod : (((Gc + 1 : ℕ)) : ℝ) * Real.log (4 * (kf : ℝ))
      ≤ (8000 * Real.log (kf : ℝ) + 24001) * (Real.log (kf : ℝ) + 2) :=
    mul_le_mul hdle hlogle hlognn (by linarith)
  have h8000sq : 8000 * (Real.log (kf : ℝ)) ^ 2 ≤ 8000 * ((kf : ℝ) / 62500) :=
    mul_le_mul_of_nonneg_left hLsq (by norm_num)
  have h40001 : 40001 * Real.log (kf : ℝ) ≤ 40001 * ((kf : ℝ) / 250000000) :=
    mul_le_mul_of_nonneg_left hLsmall (by norm_num)
  have hkfR : (10 : ℝ) ^ 12 ≤ (kf : ℝ) := by exact_mod_cast hkf12
  have h12 : ((10 : ℝ) ^ 12) = 1000000000000 := by norm_num
  calc (((Gc + 1 : ℕ)) : ℝ) * Real.log (4 * (kf : ℝ))
      ≤ (8000 * Real.log (kf : ℝ) + 24001) * (Real.log (kf : ℝ) + 2) := hprod
    _ = 8000 * (Real.log (kf : ℝ)) ^ 2 + 40001 * Real.log (kf : ℝ) + 48002 := by ring
    _ ≤ (kf : ℝ) := by linarith [h8000sq, h40001, hkfR, h12, Nat.cast_nonneg (α := ℝ) kf]

/-- **Signed-box volume, all sides `≤ 2kf`**: `|signedBox| ≤ (4kf)^d`
(Sub539 `signedBox_card493`). -/
theorem signedBox_card_le494 {d : ℕ} {L : Fin d → ℕ} {kf : ℕ}
    (hL : ∀ i, 0 < L i) (hsmall : ∀ i, L i ≤ 2 * kf) :
    ((signedBox490 L).card : ℝ) ≤ (4 * (kf : ℝ)) ^ d := by
  rw [Sub539Equid.signedBox_card493 hL]
  have hnat : (∏ i, (2 * L i - 1)) ≤ (4 * kf) ^ d := by
    calc (∏ i, (2 * L i - 1)) ≤ ∏ _i : Fin d, (4 * kf) := by
          apply Finset.prod_le_prod
          intro i _
          have hi := hsmall i
          omega
      _ = (4 * kf) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ((∏ i, (2 * L i - 1) : ℕ) : ℝ) ≤ (((4 * kf) ^ d : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = (4 * (kf : ℝ)) ^ d := by norm_cast

/-- **Thin exponent lower bound**: for `j ≥ 1`, the thin-branch size
exponent is `≥ 10^83` (Sub539 `B407 ≥ 10^80`, `(d0+2)^11 ≥ 2^11`,
`log 2 ≥ 0.69`; the `s·log(4kf)` term is nonnegative). -/
theorem thin_exponent_ge494 {kf j s : ℕ} {d0 : ℝ} (hkf : 1 ≤ kf) (hj : 1 ≤ j)
    (hd0 : 0 ≤ d0) :
    (10 ^ 83 : ℝ) ≤ (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
      + (s : ℝ) * Real.log (4 * (kf : ℝ)) := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hB := Sub539Equid.B407_ge493
  have hpow : (2048 : ℝ) ≤ (d0 + 2) ^ 11 := by
    calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (d0 + 2) ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith) 11
  have hlog := Sub539Equid.log_two_ge493
  have hkfR1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hsecond : (0 : ℝ) ≤ (s : ℝ) * Real.log (4 * (kf : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  have step1 : (10 ^ 80 : ℝ) ≤ (j : ℝ) * B407 := by
    calc (10 ^ 80 : ℝ) = 1 * (10 ^ 80 : ℝ) := by ring
      _ ≤ (j : ℝ) * B407 :=
          mul_le_mul hjR hB (by norm_num) (Nat.cast_nonneg _)
  have hprod2 : (10 ^ 80 : ℝ) * 2048 ≤ (j : ℝ) * B407 * (d0 + 2) ^ 11 :=
    mul_le_mul step1 hpow (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith [hB]))
  calc (10 ^ 83 : ℝ) ≤ ((10 ^ 80 : ℝ) * 2048) * 0.69 := by norm_num
    _ ≤ (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2 :=
        mul_le_mul hprod2 hlog (by norm_num)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (by linarith [hB])) (pow_nonneg (by linarith) 11))
    _ ≤ (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
          + (s : ℝ) * Real.log (4 * (kf : ℝ)) := by linarith [hsecond]

/-! ## §4. The two named interfaces, and their budget incompatibility -/

/-- **Many-triples interface**: `J407 B407·(d0+2)^12·log 2 ≤ ER` at the
uniform density exponent `d0` — exactly the hypothesis under which
Sub539's many-triples branch closes at `R = exp ER`
(`2^{J(d0+2)^12} ≤ R`). -/
def ManyBound494 (ER d0 : ℝ) : Prop :=
  J407 B407 * (d0 + 2) ^ 12 * Real.log 2 ≤ ER

/-- **Thin interface**: for every thin terminal datum with `j ≥ 1`
(and `d0 ≤ d0u`, `j ≤ Cstep265·d0`, rank bound), the thin size exponent
`j·B407·(d0+2)^11·log 2 + s·log(4kf)` is `≤ ER`. The `j = 0` thin case
needs no interface (closed in `equidZMod494` from `kf ≤ ER`). -/
def ThinBound494 (kf : ℕ) (ER d0u : ℝ) : Prop :=
  ∀ (j s : ℕ) (d0 : ℝ), 1 ≤ j → 0 ≤ d0 → d0 ≤ d0u →
    (j : ℝ) ≤ Cstep265 * d0 →
    (((max 2 s : ℕ)) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 →
    (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
      + (s : ℝ) * Real.log (4 * (kf : ℝ)) ≤ ER

/-- **ManyBound494 is incompatible with the Sub523 budget for
`kf ≤ 10^80`** (Sub539 `manyExponent_gt_budget493`: the exponent is
`≥ 10^86` for every `d0 ≥ 0`). -/
theorem manyBound_incompat494 {kf : ℕ} {ER d0u : ℝ} (hkf : kf ≤ 10 ^ 80)
    (hd0u : 0 ≤ d0u) (hER : ER ≤ 363 * (kf : ℝ) + Real.log 8)
    (hMany : ManyBound494 ER d0u) : False := by
  have hgt := Sub539Equid.manyExponent_gt_budget493 hkf hd0u
  rw [show Sub539Equid.J493 = J407 B407 from rfl] at hgt
  unfold ManyBound494 at hMany
  linarith

/-- **In particular, `ManyBound494 (ER494 kf Gc) d0u` is false for
`10^12 ≤ kf ≤ 10^80`** — the many-triples branch cannot close
`EquidZMod490` at the budget `R = exp(ER494)` in this range, for any
uniform density exponent `d0u ≥ 0`. -/
theorem manyBound_ER494_false494 {kf Gc : ℕ} {d0u : ℝ} (hkf : kf ≤ 10 ^ 80)
    (hd0u : 0 ≤ d0u) : ¬ ManyBound494 (ER494 kf Gc) d0u :=
  fun hMany => manyBound_incompat494 hkf hd0u (ER494_le494 kf Gc) hMany

/-- **ThinBound494 (`j ≥ 1`) is incompatible with the budget** whenever
`1 ≤ Cstep265·d0u` (so `j = 1` is an allowed instance) and
`kf ≤ 10^80`: the exponent at `(j,s,d0) = (1,0,d0u)` is `≥ 10^83`. -/
theorem thinBound_incompat494 {kf : ℕ} {ER d0u : ℝ} (hkf : kf ≤ 10 ^ 80)
    (hkf1 : 1 ≤ kf) (hd0u : 0 ≤ d0u) (hj1 : (1 : ℝ) ≤ Cstep265 * d0u)
    (hER : ER ≤ 363 * (kf : ℝ) + Real.log 8)
    (hThin : ThinBound494 kf ER d0u) : False := by
  have hrank : (((max 2 0 : ℕ)) : ℝ)
      ≤ 2 + (1 : ℝ) * (K63_278 : ℝ) * (d0u + 2) ^ 8 := by
    have hnn : (0 : ℝ) ≤ (1 : ℝ) * (K63_278 : ℝ) * (d0u + 2) ^ 8 := by positivity
    rw [show max 2 0 = 2 from max_eq_left (by norm_num)]
    norm_num
    linarith [hnn]
  have hexp := hThin 1 0 d0u le_rfl hd0u le_rfl hj1 hrank
  have hge := thin_exponent_ge494 (j := 1) (s := 0) (d0 := d0u) hkf1 le_rfl hd0u
  have hkfR : (kf : ℝ) ≤ (10 : ℝ) ^ 80 := by exact_mod_cast hkf
  have hlog8 : Real.log 8 ≤ 7 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    linarith
  have hnum : (363 : ℝ) * (10 : ℝ) ^ 80 + 7 < (10 : ℝ) ^ 84 := by norm_num
  norm_num at hexp hge
  linarith [hexp, hge, hER, hkfR, hlog8, hnum]

/-- `2^E · y^s = exp(E·log 2 + s·log y)` (generic form, abstract `E`:
avoiding `rpow_def_of_pos` unification against the concrete
`B407`-expression, which times out by `whnf` unfolding `B407`). -/
theorem rpow_mul_pow_eq_exp494 {E y : ℝ} (hy : 0 < y) {s : ℕ} :
    (2 : ℝ) ^ E * y ^ s = Real.exp (E * Real.log 2 + (s : ℝ) * Real.log y) := by
  have h2 : (2 : ℝ) ^ E = Real.exp (E * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [h2, Real.exp_add, Real.exp_nat_mul, Real.exp_log hy]

/-! ## §5. Main theorem: `EquidZMod490` modulo the named interfaces -/

/-- **`EquidZMod490` at a produced tuple modulo `UniformStepPull407 B407`
+ `ManyBound494` + `ThinBound494`** (the box/density datum `hboxdens` is
Sub539's, minus its `Pullback493` conjunct; the pullback is discharged
by `pullback493_provenance494`). `R = exp(ER494 kf |Γ|)`, and the
log-budget holds with equality. Case structure per piece `V_{t,p}`:
small (`|V| ≤ R`, diagonal) / GAP-thin (all `L i ≤ 2kf`, volume
`≤ exp(kf) ≤ R`, diagonal) / long GAP side, where Fin-1 KM
(`pullback493_provenance494` at `B1 = Ã.image intEmb493`) gives:
many-triples (closed by `ManyBound494`: `pairSet ≥ c0|V|²` and
`pairCount = |V|²`), a length-`2kf` AP in `B1` (→ ℤ AP in `Ã ⊆ Xpp`,
contra evens), or a thin terminal piece (`j = 0`: volume `(4kf)^s`,
`s ≤ 2`, `≤ R`; `j ≥ 1`: closed by `ThinBound494` via the size bound
`|V| ≤ 2^{jB(d0+2)^11}·|T| ≤ exp(exponent) ≤ R`, contra small-case
negation). By §4 the two interface hypotheses are incompatible with
`ER494 ≤ 363kf + log 8` for `kf ≤ 10^80`, so this is a reduction with
honest, budget-refuted interfaces in range — see the `.md`. -/
theorem equidZMod494 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {dtup : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp dtup f)
    (hf : IsAddFreimanIso 2 (↑Xpp : Set ℤ) (↑(Xpp.image f) : Set (ZMod N)) f)
    (hkf12 : 10 ^ 12 ≤ kf)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {Tc : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (hcover : CoverDatum490 (kf := kf) (S := Xpp.image f)
      Γ ρ P c L Tc pieceOf coordOf)
    (hstep : UniformStepPull407 B407)
    {d0u : ℝ} (hd0u : 0 ≤ d0u)
    (hboxdens : ∀ (V : Finset (ZMod N)), V ⊆ Xpp.image f → ∀ t ∈ Tc,
      ∀ p : Fin (Γ.card + 1) → ℤ,
      ∃ (Ns0 : Fin 1 → ℕ) (d0 : ℝ), 0 ≤ d0 ∧ d0 ≤ d0u ∧
        ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
          intEmb493) ⊆ box261 Ns0 ∧
        (2 : ℝ) ^ (-d0) ≤ density261
          ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
            intEmb493) (box261 Ns0))
    (hMany : ManyBound494 (ER494 kf Γ.card) d0u)
    (hThin : ThinBound494 kf (ER494 kf Γ.card) d0u) :
    ∃ R ER : ℝ, 0 ≤ R ∧ R ≤ Real.exp ER ∧
      (((Γ.card + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Γ.card + ER
        ≤ 363 * (kf : ℝ) + Real.log 8 ∧
      EquidZMod490 (S := Xpp.image f) (T := Tc) (c := c) (L := L)
        (pieceOf := pieceOf) (coordOf := coordOf) (R := R) := by
  classical
  obtain ⟨_hρeq, _hΓdis, _hΓsub, hΓcard, _hPeq, _hproper, _hPsub, hLpos,
    _hBohrP, _hTS, hrep, _hTexp, _hTN, _hbudgetCover⟩ := hcover
  set ER := ER494 kf Γ.card with hERdef
  have hERge_kf : (kf : ℝ) ≤ ER := by
    rw [hERdef]
    exact kf_le_ER494494 hkf12 hΓcard
  have hMany' : J407 B407 * (d0u + 2) ^ 12 * Real.log 2 ≤ ER := hMany
  refine ⟨Real.exp ER, ER, (Real.exp_pos ER).le, le_rfl, ?_, ?_⟩
  · rw [hERdef]
    unfold ER494
    linarith
  · intro V hV t ht p
    set Vtp : Finset (ZMod N) :=
      V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p) with hVtpdef
    set Atil : Finset ℤ := preimage493 Xpp f Vtp with hAtildef
    set B1 : Finset (Fin 1 → ℤ) := Atil.image intEmb493 with hB1def
    have hVtpS : Vtp ⊆ Xpp.image f := (Finset.filter_subset _ _).trans hV
    have hcardB1 : B1.card = Vtp.card := by
      rw [hB1def, card_image_intEmb493]
      exact card_preimage493 hf hVtpS
    have hmidle : ((midCount261 B1 : ℕ) : ℝ) ≤ pairSet241c (Xpp.image f) Vtp :=
      midCountInt_le_pairSet493 hf hVtpS
    have hrepV : ∀ a ∈ Vtp, coordOf a ∈ signedBox490 L
        ∧ a = t + gapEvalZ490 c (coordOf a) := by
      intro a ha
      have haS : a ∈ Xpp.image f := hVtpS ha
      have hpa : pieceOf a = t := (Finset.mem_filter.mp ha).2.1
      obtain ⟨_htT, hcoord, heq⟩ := hrep a haS
      refine ⟨hcoord, ?_⟩
      rw [hpa] at heq
      exact heq
    have hparV : ∀ a ∈ Vtp, ∀ b ∈ Vtp,
        parityVecZ490 coordOf a = parityVecZ490 coordOf b := by
      intro a ha b hb
      have hpa : parityVecZ490 coordOf a = p := (Finset.mem_filter.mp ha).2.2
      have hpb : parityVecZ490 coordOf b = p := (Finset.mem_filter.mp hb).2.2
      rw [hpa, hpb]
    rw [pairCount_piece_eq494 hrepV hparV]
    have hdiag : (Vtp.card : ℝ) ≤ pairSet241c (Xpp.image f) Vtp :=
      card_le_pairSet494 hVtpS
    by_cases hsmall : (Vtp.card : ℝ) ≤ Real.exp ER
    · calc (Vtp.card : ℝ) ^ 2 = (Vtp.card : ℝ) * (Vtp.card : ℝ) := by ring
        _ ≤ Real.exp ER * pairSet241c (Xpp.image f) Vtp :=
            mul_le_mul hsmall hdiag (Nat.cast_nonneg _) (Real.exp_pos ER).le
    · by_cases hGAPthin : ∀ i, L i ≤ 2 * kf
      · exfalso
        apply hsmall
        calc (Vtp.card : ℝ) ≤ ((signedBox490 L).card : ℝ) :=
              card_piece_le_signedBox494 hrepV
          _ ≤ (4 * (kf : ℝ)) ^ (Γ.card + 1) :=
              signedBox_card_le494 hLpos hGAPthin
          _ = Real.exp ((((Γ.card + 1 : ℕ)) : ℝ) * Real.log (4 * (kf : ℝ))) := by
              have h4pos : (0 : ℝ) < 4 * (kf : ℝ) := by
                have hk1 : (1 : ℝ) ≤ (kf : ℝ) := by
                  exact_mod_cast (by omega : 1 ≤ kf)
                linarith
              rw [Real.exp_nat_mul, Real.exp_log h4pos]
          _ ≤ Real.exp ER :=
              Real.exp_le_exp.mpr
                ((dim_mul_log_four_le_kf494 hkf12 hΓcard).trans hERge_kf)
      · obtain ⟨Ns0, d0, hd0, hd0le, hBsub, hdensB⟩ := hboxdens V hV t ht p
        have hkf2 : 2 ≤ kf := by omega
        rcases pullback493_provenance494 (kf := kf) hkf2 hd0 hBsub hdensB
            (by norm_num) hstep with hmany | hlong | hthin
        · -- Many-triples branch, closed by ManyBound494.
          have hJnn : (0 : ℝ) ≤ J407 B407 :=
            (Sub410Iteration.J407_pos Sub412KMFinal.B407_nonneg412).le
          have hexple : (J407 B407) * (d0 + 2) ^ 12
              ≤ (J407 B407) * (d0u + 2) ^ 12 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) (by linarith) 12) hJnn
          have hexpER : (J407 B407) * (d0 + 2) ^ 12 * Real.log 2 ≤ ER :=
            le_trans (mul_le_mul_of_nonneg_right hexple
              (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le) hMany'
          have hRge : (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12) ≤ Real.exp ER :=
            two_pow_le_exp_of_manyBudget493 hexpER
          have hc0inv : (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) *
              (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
          have hmanype : (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2 ≤
              pairSet241c (Xpp.image f) Vtp := by
            calc (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2
                = (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (B1.card : ℝ) ^ 2 := by
                  rw [hcardB1]
              _ ≤ ((midCount261 B1 : ℕ) : ℝ) := hmany
              _ ≤ pairSet241c (Xpp.image f) Vtp := hmidle
          calc (Vtp.card : ℝ) ^ 2
              = ((2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2) *
                  (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12) := by
                rw [show ((2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2) *
                      (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12)
                    = (Vtp.card : ℝ) ^ 2 *
                      ((2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) *
                        (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12)) from by ring,
                  hc0inv, mul_one]
            _ ≤ pairSet241c (Xpp.image f) Vtp * Real.exp ER :=
                mul_le_mul hmanype hRge (Real.rpow_nonneg (by norm_num) _)
                  (Sub523Cover.pairSet241c_nonneg490 _ _)
            _ = Real.exp ER * pairSet241c (Xpp.image f) Vtp := by ring
        · -- Dense long-side branch: AP in B1 → ℤ AP in Atil ⊆ Xpp, contra evens.
          obtain ⟨_j, _s, _Ms, _T, _φ, _hTsub, _hdensT, _hsize, _hrank, _hmidT,
            _hjT, _hφpull, _hψstep, _hAPT, x0v, stepv, hstepv, hAPv⟩ := hlong
          obtain ⟨a0, sint, hsint, hAPint⟩ :=
            exists_intAP_of_fin1AP494 hstepv (by omega) hAPv
          have hfullXpp : ∀ j : ℕ, j ≤ 2 * kf - 1 → a0 + (j : ℤ) * sint ∈ Xpp := by
            intro j hj
            have hjL : j < 2 * kf := by omega
            exact preimage493_subset (hAPint j hjL)
          exact False.elim (no_fullAP_produced493 hprod hsint
            (show 2 * kf ≤ (2 * kf - 1) + 2 by omega) hfullXpp)
        · -- Thin terminal branch.
          obtain ⟨j, s, Ms, T, _φ, hTsub, _hdensT, hsize, hrank, _hmidT, hjT,
            _hφpull, hthin⟩ := hthin
          have hkposR : (0 : ℝ) < (kf : ℝ) := by
            exact_mod_cast (by omega : 0 < kf)
          have hMsle : ∀ i, Ms i ≤ 4 * kf := by
            intro i
            have hlt := hthin i
            omega
          have hTlebox : (T.card : ℝ) ≤ (4 * (kf : ℝ)) ^ s := by
            have hnatprod : (∏ i, Ms i) ≤ (4 * kf) ^ s := by
              calc (∏ i, Ms i) ≤ ∏ _i : Fin s, (4 * kf) := by
                    apply Finset.prod_le_prod
                    intro i _
                    exact hMsle i
                _ = (4 * kf) ^ s := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            calc (T.card : ℝ) ≤ ((box261 Ms).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hTsub
              _ = ((∏ i, Ms i : ℕ) : ℝ) := by rw [card_box261]
              _ ≤ (((4 * kf) ^ s : ℕ) : ℝ) := by exact_mod_cast hnatprod
              _ = (4 * (kf : ℝ)) ^ s := by norm_cast
          by_cases hj0 : j = 0
          · -- j = 0: |V| ≤ |T| ≤ (4kf)^s, s ≤ 2, so |V| ≤ exp(kf) ≤ R.
            exfalso
            apply hsmall
            subst hj0
            simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, one_mul] at hsize
            have hs2 : s ≤ 2 := by
              simp only [Nat.cast_zero, zero_mul, add_zero] at hrank
              have hmax : max 2 s ≤ 2 := by exact_mod_cast hrank
              omega
            have h4pos : (0 : ℝ) < 4 * (kf : ℝ) := by linarith
            have h4ge1 : (1 : ℝ) ≤ 4 * (kf : ℝ) := by
              have hk1 : (1 : ℝ) ≤ (kf : ℝ) := by
                exact_mod_cast (by omega : 1 ≤ kf)
              linarith
            calc (Vtp.card : ℝ) = (B1.card : ℝ) := by rw [hcardB1]
              _ ≤ (T.card : ℝ) := hsize
              _ ≤ (4 * (kf : ℝ)) ^ s := hTlebox
              _ ≤ (4 * (kf : ℝ)) ^ 2 := pow_le_pow_right₀ h4ge1 hs2
              _ = Real.exp (2 * Real.log (4 * (kf : ℝ))) := by
                  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                    Real.exp_nat_mul, Real.exp_log h4pos]
              _ ≤ Real.exp ER :=
                  Real.exp_le_exp.mpr
                    ((two_mul_log_four_kf_le494 hkf12).trans hERge_kf)
          · -- j ≥ 1: size bound + ThinBound494 gives |V| ≤ R, contra hsmall.
            exfalso
            apply hsmall
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
            have hEeq : (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
                = ((j : ℝ) * (B407 * (d0 + 2) ^ 11)) * Real.log 2 := by ring
            have hThinE := hThin j s d0 hj1 hd0 hd0le hjT hrank
            rw [hEeq] at hThinE
            have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11)) :=
              Real.rpow_pos_of_pos (by norm_num) _
            have hVleT : (Vtp.card : ℝ)
                ≤ (2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11)) * (T.card : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hsize hpos2.le
              have h2inv : (2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11))
                  * (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) = 1 := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                simp
              have heq : (2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11))
                  * ((2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11)))
                    * (B1.card : ℝ)) = (Vtp.card : ℝ) := by
                calc (2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11))
                      * ((2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11)))
                        * (B1.card : ℝ))
                    = ((2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11))
                        * (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))))
                      * (B1.card : ℝ) := by ring
                  _ = (B1.card : ℝ) := by rw [h2inv, one_mul]
                  _ = (Vtp.card : ℝ) := by rw [hcardB1]
              rw [heq] at hmul
              exact hmul
            have h4pos : (0 : ℝ) < 4 * (kf : ℝ) := by linarith
            calc (Vtp.card : ℝ)
                ≤ (2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11)) * (T.card : ℝ) := hVleT
              _ ≤ (2 : ℝ) ^ ((j : ℝ) * (B407 * (d0 + 2) ^ 11))
                    * (4 * (kf : ℝ)) ^ s :=
                  mul_le_mul_of_nonneg_left hTlebox hpos2.le
              _ = Real.exp (((j : ℝ) * (B407 * (d0 + 2) ^ 11)) * Real.log 2
                    + (s : ℝ) * Real.log (4 * (kf : ℝ))) :=
                  rpow_mul_pow_eq_exp494 h4pos
              _ ≤ Real.exp ER := Real.exp_le_exp.mpr hThinE

/-- **Fibre uniformity modulo the same interfaces** (`equidZMod494` +
Sub523 `fibreUniformInt_of_cover490`), at `8·exp(363·kf)`. -/
theorem fibreUniform494 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {dtup : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp dtup f)
    (hf : IsAddFreimanIso 2 (↑Xpp : Set ℤ) (↑(Xpp.image f) : Set (ZMod N)) f)
    (hkf12 : 10 ^ 12 ≤ kf)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {Tc : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (hcover : CoverDatum490 (kf := kf) (S := Xpp.image f)
      Γ ρ P c L Tc pieceOf coordOf)
    (hstep : UniformStepPull407 B407)
    {d0u : ℝ} (hd0u : 0 ≤ d0u)
    (hboxdens : ∀ (V : Finset (ZMod N)), V ⊆ Xpp.image f → ∀ t ∈ Tc,
      ∀ p : Fin (Γ.card + 1) → ℤ,
      ∃ (Ns0 : Fin 1 → ℕ) (d0 : ℝ), 0 ≤ d0 ∧ d0 ≤ d0u ∧
        ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
          intEmb493) ⊆ box261 Ns0 ∧
        (2 : ℝ) ^ (-d0) ≤ density261
          ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
            intEmb493) (box261 Ns0))
    (hMany : ManyBound494 (ER494 kf Γ.card) d0u)
    (hThin : ThinBound494 kf (ER494 kf Γ.card) d0u) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f
      (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨R, ER, hR, hRle, hbudget, hEquid⟩ :=
    equidZMod494 hprod hf hkf12 hcover hstep hd0u hboxdens hMany hThin
  exact Sub523Cover.fibreUniformInt_of_cover490 hprod hcover hR hRle hbudget hEquid

end Erdos787Analytic.Sub544Equid2

#print axioms Erdos787Analytic.Sub544Equid2.pairSet241c_spec494
#print axioms Erdos787Analytic.Sub544Equid2.stepPullback_of_pullData494
#print axioms Erdos787Analytic.Sub544Equid2.pullback493_provenance494
#print axioms Erdos787Analytic.Sub544Equid2.pairCount_piece_eq494
#print axioms Erdos787Analytic.Sub544Equid2.cover_budget_strong494
#print axioms Erdos787Analytic.Sub544Equid2.dim_mul_log_four_le_kf494
#print axioms Erdos787Analytic.Sub544Equid2.manyBound_ER494_false494
#print axioms Erdos787Analytic.Sub544Equid2.thinBound_incompat494
#print axioms Erdos787Analytic.Sub544Equid2.equidZMod494
#print axioms Erdos787Analytic.Sub544Equid2.fibreUniform494
