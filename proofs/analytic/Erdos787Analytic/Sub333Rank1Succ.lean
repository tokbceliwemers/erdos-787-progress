import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub332Iiiw

/-!
# Sub272: rank-1 density gain → `StepProps269` successor packaging

Scratch only: `C:\Temp\opencode\sub272_rank1succ.lean` (+ report
`C:\Temp\opencode\sub272_rank1succ.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub272_rank1succ.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verbatim targets (read in Sub322 / Sub329)

`StepProps269` (`Sub322KmRecord2.lean:79-86`):
```lean
def StepProps269 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (d0 : ℝ) (c c' : Cfg265) :
    Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)
```

`Rank1Needed271` (amended field, `Sub329Rank1Fix.lean:211-218`):
```lean
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
```

`RothInput271` (`Sub329Rank1Fix.lean:230-238`): the same disjunction
outside the diagonal regime `μ|A| ≤ 2` (extra hypothesis
`2 < density261 A (box261 Ns) * (A.card : ℝ)`). One gain application
suffices: one `step269` step is one successor, so no iteration beyond
one packaging is needed. Sub329 proves the gain
(`dens_gain_of_W270271`: `∃ x', β(1+1/64) ≤ dens127 S B' x'` from
`W270Span271`) and the prefix-anchored packaging
(`exists_step_of_prefix_gain271`); the remaining gap was iterating/
packaging that gain to a `StepProps269` successor.

## What is proved here (namespace `Erdos787Analytic.Sub333Rank1Succ`)

1. **Interval-translate packaging, outright**
   (`exists_step_of_interval_gain272`): the prefix case generalised to
   an arbitrary anchored interval translate `s + box261 tt` in
   `Fin 1 → ℤ`: `A' := ((A ∩ (s + box tt)) image (· - s)) ⊆ box tt`
   has the translate-back density in `box tt`, the same cardinality as
   `A ∩ (s + box tt)`, and `midCount261 A' = midCount261 (A ∩ (s+box tt))
   ≤ midCount261 A` (translation invariance,
   `midCount261_image_sub272`). Gain `≥ (1+1/1024)μ` + size retention
   give a genuine `StepProps269` successor `⟨1, tt, A'⟩`.
2. **Abstract translate-back** (`translateBack272 S B' x' :=
   ((S ∩ (x' + B')) image (· - x'))`): subset of `B'`, cardinality
   preserved, and its density ratio is exactly `dens127 S B' x'`
   (`dens127_eq_translateBack272`).
3. **Packaged abstract gain ⇒ step** (`exists_step_of_abstract_gain272`):
   from `μ(1+1/64) ≤ dens127 S B' x'`, a ℤ representative
   `A' ⊆ box261 tt` with `|A'| = |translateBack272 S B' x'|`,
   `|box tt| = |B'|`, `midCount261 A' ≤ midCount261 A`, and the Bohr
   size bound `2^{-loss269}·|box Ns| ≤ |B'|`, one successor
   `c' = ⟨1, tt, A'⟩` satisfies all five `StepProps269` fields
   (density weakened `1/64 → 1/1024`; size derived in
   `size_retention_of_density_gain272`; rank `1 ≤ 1 + K63(d0+2)^8`).
4. **Sub332 explicit-`c₀` route, weakened**
   (`dens_gain1024_of_iiiW272`): Sub332 `dens_gain_of_iiiW271` gives
   `β(1+c₀) ≤ dens127` with
   `c₀ = τ₀²|B|/(4|G|) − τ₀²/(10000|Γ|)`. Modulo the explicit extra
   hypothesis `1/1024 ≤ c₀` this weakens to `(1+1/1024)`. Sub332 alone
   does **not** give `1/1024 ≤ c₀` (see report): `c₀` can be negative
   or arbitrarily small positive.
5. **Final reduction** (`hRank1Needed272`): `Rank1Needed271` modulo
   (a) the normalised (iii-W270) at `c₀ = 1/64`
   (`Sub329Rank1Fix.W270Span271`, for every finite abelian `G`), and
   (b) the explicit realisation/packaging input
   `Rank1RealizePack272`: every non-diagonal rank-1 configuration
   (`μ ≤ 1/2`, `μ|A| > 2`) is realised in some finite abelian group
   with the full Sub329 gain setup, the β-identification
   `|X|/|Bohr(Γ,ρ)| = μ`, (iii-β) logged (automatic: `μ ≤ 1/2 ≤ 64/65`,
   `beta_le_64_65_of_half272`), (iii-Q)
   `(1/32) ≤ (|X|/|S|)τ₀²/2` (the `RelPerStep269` `hc1le` form; not
   consumed by the direct density-gain route — see report), a floor
   radius `ρ'`, the Bohr size bound, and the ∀`x'` Bohr→ℤ-box
   packaging cardinalities. Diagonal case is unconditional
   (Sub329 `many14_of_small271`). The packaging/realisation input is
   **not** proved here; it is the remaining gap, stated exactly.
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
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub332Iiiw

namespace Erdos787Analytic.Sub333Rank1Succ

/-! ## §1. Arithmetic weakenings and the (iii-β) guard -/

/-- Density gain at `1/64` weakens to the `StepProps269` factor
`1/1024` (for `μ ≥ 0`). -/
theorem gain1024_of_gain64_272 {μ d : ℝ} (hμ : 0 ≤ μ)
    (h : μ * (1 + 1 / 64) ≤ d) : (1 + 1 / 1024) * μ ≤ d := by
  have hle : (1 + 1 / 1024 : ℝ) * μ ≤ (1 + 1 / 64 : ℝ) * μ :=
    mul_le_mul_of_nonneg_right (by norm_num) hμ
  rw [mul_comm (1 + 1 / 64 : ℝ) μ] at hle
  exact le_trans hle h

/-- **(iii-β) is automatic in the rank-1 regime:** `μ ≤ 1/2` implies
the necessary guard `μ ≤ 64/65` of `weighted_ge270` (Sub325 §B) at
`c₀ = 1/64` (since `1/(1+1/64) = 64/65`). -/
theorem beta_le_64_65_of_half272 {μ : ℝ} (hμ : μ ≤ 1 / 2) :
    μ ≤ 64 / 65 := by linarith

theorem one_le_one_add_one_div_1024 : (1 : ℝ) ≤ 1 + 1 / 1024 := by norm_num

/-! ## §2. Translation invariance in `ℤ^r` (midpoint counts, cards) -/

theorem sub_const_inj272 {r : ℕ} (s : Fin r → ℤ) :
    Function.Injective (fun a : Fin r → ℤ => a - s) := by
  intro a b hab
  have h := congrArg (fun z => z + s) hab
  simpa using h

/-- Cardinality is preserved by translating a finset in `ℤ^r` back by
a constant. -/
theorem card_image_sub272 {r : ℕ} (A : Finset (Fin r → ℤ)) (s : Fin r → ℤ) :
    (A.image (fun a => a - s)).card = A.card :=
  Finset.card_image_of_injective A (sub_const_inj272 s)

/-- **Midpoint counts are translation invariant**: translating `A` by
`-s` bijects midpoint triples (`(x-s)+(y-s) = (z-s)+(z-s) ↔ x+y = z+z`). -/
theorem midCount261_image_sub272 {r : ℕ} (A : Finset (Fin r → ℤ))
    (s : Fin r → ℤ) :
    midCount261 (A.image (fun a => a - s)) = midCount261 A := by
  classical
  have hset : midTripleSet261 (A.image (fun a => a - s)) =
      (midTripleSet261 A).image
        (fun t => (t.1 - s, t.2.1 - s, t.2.2 - s)) := by
    ext t
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hsum⟩
      obtain ⟨a, ha, haeq⟩ := h1
      obtain ⟨b, hb, hbeq⟩ := h2
      obtain ⟨c, hc, hceq⟩ := h3
      refine ⟨(a, b, c), ⟨⟨ha, hb, hc⟩, ?_⟩, ?_⟩
      · rw [← haeq, ← hbeq, ← hceq] at hsum
        linear_combination hsum
      · exact Prod.ext haeq (Prod.ext hbeq hceq)
    · rintro ⟨u, ⟨⟨h1, h2, h3⟩, hsum⟩, rfl⟩
      refine ⟨⟨⟨u.1, h1, rfl⟩, ⟨u.2.1, h2, rfl⟩, ⟨u.2.2, h3, rfl⟩⟩, ?_⟩
      linear_combination hsum
  have hinj : Function.Injective
      (fun t : (Fin r → ℤ) × (Fin r → ℤ) × (Fin r → ℤ) =>
        (t.1 - s, t.2.1 - s, t.2.2 - s)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    have key : ∀ u v : Fin r → ℤ, u - s = v - s → u = v := by
      intro u v huv
      have hh := congrArg (fun z => z + s) huv
      simpa using hh
    simp only [Prod.mk.injEq]
    exact ⟨key a a' h.1, key b b' h.2.1, key c c' h.2.2⟩
  unfold midCount261
  rw [hset, Finset.card_image_of_injective _ hinj]

/-- MidCount of a translated-back interval piece is at most the
midCount of the ambient set (translation invariance + monotonicity). -/
theorem midCount261_interval_piece_le272 {r : ℕ} (A : Finset (Fin r → ℤ))
    (s : Fin r → ℤ) (tt : Fin r → ℕ) :
    midCount261 ((A ∩ (box261 tt).image (fun b => s + b)).image
        (fun a => a - s)) ≤ midCount261 A := by
  rw [midCount261_image_sub272]
  exact midCount261_mono Finset.inter_subset_left

/-! ## §3. Interval-translate packaging (generalised prefix case, proved) -/

/-- The translated-back interval piece lies in the successor box. -/
theorem interval_piece_subset_box272
    {A : Finset (Fin 1 → ℤ)} (s : Fin 1 → ℤ) (tt : Fin 1 → ℕ) :
    ((A ∩ (box261 tt).image (fun b => s + b)).image (fun a => a - s))
      ⊆ box261 tt := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨-, hb⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hb
  rw [add_sub_cancel_left]
  exact hbB

/-- Density of the translated-back interval piece in `box261 tt` is
the interval density `|A ∩ (s + box tt)| / |box tt|`. -/
theorem density261_interval_piece272 {A : Finset (Fin 1 → ℤ)}
    (s : Fin 1 → ℤ) (tt : Fin 1 → ℕ) :
    density261 ((A ∩ (box261 tt).image (fun b => s + b)).image
        (fun a => a - s)) (box261 tt)
      = ((A ∩ (box261 tt).image (fun b => s + b)).card : ℝ)
        / ((box261 tt).card : ℝ) := by
  unfold density261
  rw [card_image_sub272]

/-- **Interval-translate packaging (proved outright).** Generalises
Sub327/Sub329 `exists_step_of_prefix_gain270/271` (the case `s = 0`,
anchored at `1`) to a translate `s + box261 tt` anywhere: if the
translated-back piece `A' = ((A ∩ (s + box tt)) image (· - s))` has
density gain `(1+1/1024)μ` in `box261 tt` and size retention
`≥ 2^{-loss269}·|A|`, then `c' = ⟨1, tt, A'⟩` is a genuine
`StepProps269` successor of `⟨1, Ns, A⟩`. -/
theorem exists_step_of_interval_gain272 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (s : Fin 1 → ℤ) (tt : Fin 1 → ℕ)
    (hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 ((A ∩ (box261 tt).image (fun b => s + b)).image
          (fun a => a - s)) (box261 tt))
    (hsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (((A ∩ (box261 tt).image (fun b => s + b)).image
          (fun a => a - s)).card : ℝ)) :
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  refine ⟨⟨1, tt, ((A ∩ (box261 tt).image (fun b => s + b)).image
    (fun a => a - s))⟩, interval_piece_subset_box272 s tt, ?_, ?_, hsize, ?_⟩
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 ((A ∩ (box261 tt).image (fun b => s + b)).image
          (fun a => a - s)) (box261 tt)
    exact hgain
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · exact_mod_cast midCount261_interval_piece_le272 A s tt

/-! ## §4. Size retention from density gain + box-size ratio -/

/-- **Size retention derived.** If `A'` has density `≥ (1+1/1024)μ` in
`box261 tt` and `|box tt| ≥ 2^{-loss269}·|box Ns|` (both boxes
nonempty), then `|A'| ≥ 2^{-loss269}·|A|`: the `StepProps269` size
field. The extra factor `(1+1/1024) ≥ 1` is dropped. -/
theorem size_retention_of_density_gain272 {Csize C10 Cd2 Cr d0 : ℝ}
    {Ns tt : Fin 1 → ℕ} {A A' : Finset (Fin 1 → ℤ)}
    (hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ))
    (hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ))
    (hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt))
    (hboxratio : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ) ≤ ((box261 tt).card : ℝ)) :
    (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ) := by
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg A _
  have hAcard : (A.card : ℝ)
      = density261 A (box261 Ns) * ((box261 Ns).card : ℝ) := by
    unfold density261
    rw [div_mul_cancel₀ _ hboxNs.ne']
  have hA'card : density261 A' (box261 tt) * ((box261 tt).card : ℝ)
      = (A'.card : ℝ) := by
    unfold density261
    rw [div_mul_cancel₀ _ hboxTt.ne']
  have hgain' : (1 + 1 / 1024) * density261 A (box261 Ns)
        * ((box261 tt).card : ℝ) ≤ (A'.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hgain hboxTt.le
    rwa [hA'card] at hmul
  calc (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      = density261 A (box261 Ns)
          * ((2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
            * ((box261 Ns).card : ℝ)) := by rw [hAcard]; ring
    _ ≤ density261 A (box261 Ns) * ((box261 tt).card : ℝ) :=
        mul_le_mul_of_nonneg_left hboxratio hμnn
    _ ≤ (1 + 1 / 1024) * density261 A (box261 Ns)
          * ((box261 tt).card : ℝ) := by
        have hnn : (0 : ℝ) ≤ density261 A (box261 Ns)
            * ((box261 tt).card : ℝ) := mul_nonneg hμnn hboxTt.le
        calc density261 A (box261 Ns) * ((box261 tt).card : ℝ)
            = 1 * (density261 A (box261 Ns) * ((box261 tt).card : ℝ)) :=
              (one_mul _).symm
          _ ≤ (1 + 1 / 1024)
                * (density261 A (box261 Ns) * ((box261 tt).card : ℝ)) :=
              mul_le_mul_of_nonneg_right one_le_one_add_one_div_1024 hnn
          _ = (1 + 1 / 1024) * density261 A (box261 Ns)
                * ((box261 tt).card : ℝ) := by ring
    _ ≤ (A'.card : ℝ) := hgain'

/-! ## §5. Abstract translate-back in a finite abelian group -/

/-- Translate the gain piece in `x' + B'` back into `B'`:
`A'₀ = (S ∩ (x' + B')) − x'`. -/
def translateBack272 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S B' : Finset G) (x' : G) : Finset G :=
  (S ∩ B'.image (fun b => x' + b)).image (fun a => a - x')

theorem translateBack272_subset272 {G : Type*} [AddCommGroup G]
    [DecidableEq G] (S B' : Finset G) (x' : G) :
    translateBack272 S B' x' ⊆ B' := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨-, hb⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hb
  rw [add_sub_cancel_left]
  exact hbB

theorem card_translateBack272 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S B' : Finset G) (x' : G) :
    (translateBack272 S B' x').card
      = (S ∩ B'.image (fun b => x' + b)).card := by
  unfold translateBack272
  rw [Finset.card_image_of_injOn]
  intro a _ b _ hab
  have h := congrArg (fun z => z + x') hab
  simpa using h

/-- The density ratio of the translate-back piece is exactly
`dens127 S B' x' = |S ∩ (x'+B')| / |B'|` (definition of `d127`). -/
theorem dens127_eq_translateBack272 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S B' : Finset G) (x' : G) :
    dens127 S B' x'
      = ((translateBack272 S B' x').card : ℝ) / ((B'.card : ℝ)) := by
  rw [card_translateBack272]
  rfl

/-! ## §6. Packaged abstract gain ⇒ `StepProps269` successor -/

/-- **Gain→successor packaging (fixed abstract ambient, proved).**
Given the `β(1+1/64)` gain at `x'` with `β = μ =
density261 A (box261 Ns)`, a ℤ representative `A' ⊆ box261 tt` of the
translate-back piece with the same cardinality, `|box261 tt| = |B'|`,
midCount nonincrease, and the Bohr size bound
`2^{-loss269}·|box261 Ns| ≤ |B'|`, the config `⟨1, tt, A'⟩` is a
`StepProps269` successor. One application suffices (one step = one
successor); no iteration is needed. -/
theorem exists_step_of_abstract_gain272 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G]
    {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A A' : Finset (Fin 1 → ℤ)} {tt : Fin 1 → ℕ}
    {S B' : Finset G} {x' : G}
    (hgain64 : density261 A (box261 Ns) * (1 + 1 / 64)
      ≤ dens127 S B' x')
    (hAsub : A' ⊆ box261 tt)
    (hAcard : (A'.card : ℝ) = ((translateBack272 S B' x').card : ℝ))
    (hboxcard : ((box261 tt).card : ℝ) = ((B'.card : ℝ)))
    (hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ))
    (hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ))
    (hBsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ) ≤ ((B'.card : ℝ)))
    (hmid : midCount261 A' ≤ midCount261 A) :
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg A _
  have hdensA' : density261 A' (box261 tt) = dens127 S B' x' := by
    unfold density261
    rw [hAcard, hboxcard, dens127_eq_translateBack272]
  have hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt) := by
    rw [hdensA']
    exact gain1024_of_gain64_272 hμnn hgain64
  have hboxratio : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ) ≤ ((box261 tt).card : ℝ) := by
    rwa [hboxcard]
  have hsize := size_retention_of_density_gain272 (Csize := Csize)
    (C10 := C10) (Cd2 := Cd2) (Cr := Cr) (d0 := d0) hboxNs hboxTt hgain
    hboxratio
  refine ⟨⟨1, tt, A'⟩, hAsub, ?_, ?_, hsize, ?_⟩
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt)
    exact hgain
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · exact_mod_cast hmid

/-! ## §7. Sub332 explicit-`c₀` gain, weakened to `1/1024` modulo `c₀` -/

/-- **Sub332 route (proved modulo `1/1024 ≤ c₀`).** Sub332
`dens_gain_of_iiiW271` at its explicit
`c₀ = τ₀²|B|/(4|G|) − τ₀²/(10000|Γ|)`, weakened to the
`StepProps269` factor `1+1/1024` under the explicit extra hypothesis
`hc0ge : 1/1024 ≤ c₀`. This hypothesis is **not** supplied by Sub332
(`c₀` may be negative, and the positive form in
`iiiW270_proved_pos` is only `τ₀²|B|/(8|G|) > 0`, arbitrarily small);
see report. -/
theorem dens_gain1024_of_iiiW272 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {S X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
    (hc0ge : (1 / 1024 : ℝ) ≤ τ0 ^ 2
        * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)
        / (4 * (Fintype.card G : ℝ))
      - τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ))) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ∃ x' : G,
        ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
          * (1 + (1 / 1024 : ℝ)) ≤
          dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  intro ρ' hρ'ge hρ'le hreg'
  obtain ⟨x', hx'⟩ := Erdos787Analytic.Sub332Iiiw.dens_gain_of_iiiW271
    hρ0 hρ2 hdpos hregB hX hXB hlink hχact hτ0pos hτ014 hτ0coeff
    ρ' hρ'ge hρ'le hreg'
  refine ⟨x', le_trans ?_ hx'⟩
  have hβnn : (0 : ℝ) ≤ (X.card : ℝ)
      / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ hβnn
  linarith [hc0ge]

/-! ## §8. Realisation + Bohr→ℤ-box packaging input (exact remaining gap) -/

/-- A finite abelian group bundled with its instances (so the
realisation below can quantify existentially over the ambient group
in which a given rank-1 config is realised, e.g. a `ZMod p` embedding
or a product of cyclic groups from Prop 8.10's `Ns'`). -/
structure FinAddCommGroup272 : Type 1 where
  carrier : Type
  [instAddCommGroup : AddCommGroup carrier]
  [instFintype : Fintype carrier]
  [instDecidableEq : DecidableEq carrier]

instance (𝔊 : FinAddCommGroup272) : AddCommGroup 𝔊.carrier :=
  𝔊.instAddCommGroup

instance (𝔊 : FinAddCommGroup272) : Fintype 𝔊.carrier :=
  𝔊.instFintype

instance (𝔊 : FinAddCommGroup272) : DecidableEq 𝔊.carrier :=
  𝔊.instDecidableEq

/-- **Realisation + Bohr→ℤ-box packaging (272 remaining input, exact
form).** Every non-diagonal rank-1 configuration (`μ ≤ 1/2`,
`μ|A| > 2`, `2^{-d0} ≤ μ`) is realised in some finite abelian group
`G` with the full Sub329 gain setup `(γ, ρ, S, X, χ, τ₀)` and one
floor radius `ρ'`, together with:
* β-identification `|X|/|Bohr(Γ,ρ)| = μ` (so `β = μ ≤ 1/2 ≤ 64/65`,
  the (iii-β) guard, automatic by `beta_le_64_65_of_half272`);
* (iii-Q) `(1/32) ≤ (|X|/|S|)·τ₀²/2` (the `RelPerStep269` `hc1le`
  hypothesis; logged here because the per-step dichotomy route
  consumes it, though the direct density-gain route below does not);
* the Bohr size bound `2^{-loss269}·|box261 Ns| ≤ |Bohr(Γ∪{χ},ρ')|`
  (feeds `size_retention_of_density_gain272`);
* ∀-`x'` Bohr→ℤ-box packaging: some `tt, A'` with `A' ⊆ box261 tt`,
  `|A'| = |translateBack272 S B' x'|`, `|box261 tt| = |B'|`, and
  `midCount261 A' ≤ midCount261 A` (the Freiman/proper-position
  embedding of the Bohr piece `B'` as a ℤ box; **not proved here** —
  in rank 1 `B'` in a `ZMod p` embedding is an interval-like Bohr set,
  and packaging it as `box261 tt` is the remaining embedding step). -/
def Rank1RealizePack272 {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∃ (𝔊 : FinAddCommGroup272) (k : ℕ) (γ : Fin k → AddChar 𝔊.carrier ℂ)
      (ρ : ℝ) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
      (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
      (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
      (S X : Finset 𝔊.carrier) (hS : S.Nonempty) (hX : X.Nonempty)
      (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
      (χ : AddChar 𝔊.carrier ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
      (τ0 : ℝ) (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
      (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
      (hlink : ∃ x0 : 𝔊.carrier, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
        (fun b => x0 + b)).image (fun s => s - x0))
      (ρ' : ℝ) (hρ'pos : 0 < ρ')
      (hρ'ge : floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ')
      (hρ'le : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X)
      (hreg' : IsRegularBohr (insert χ (Finset.univ.image γ)) ρ')
      (hβid : (X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)
        = density261 A (box261 Ns))
      (hQ : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 / 2)
      (hBsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ)
        ≤ ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ)),
    ∀ x' : 𝔊.carrier, ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
      A' ⊆ box261 tt ∧
      (A'.card : ℝ) = ((translateBack272 S
          (bohrSet (insert χ (Finset.univ.image γ)) ρ') x').card : ℝ) ∧
      ((box261 tt).card : ℝ)
        = ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ∧
      midCount261 A' ≤ midCount261 A

/-! ## §9. Final reduction: `hRank1Needed272` -/

/-- **`hRank1Needed272` (modulo normalised (iii-W270) and
realisation/packaging).** Conclusion is Sub329's amended field
`Rank1Needed271` verbatim. Hypotheses, with exact statements:
* `hW270`: normalised (iii-W270) at `c₀ = 1/64` — Sub329
  `W270Span271` for every finite abelian group (the snoc-span bound
  `(|G|/|B|)(1+1/64) ≤ ∑_{ψ ∈ spanChars268 (snoc γ χ)} …`; stronger
  than what Sub332 proves outright, see §7);
* `hRealize`: `Rank1RealizePack272` above (realisation of each
  non-diagonal rank-1 config in some `G` with β-identification,
  (iii-Q), Bohr size bound, and ∀`x'` Bohr→ℤ-box packaging).
Proof: diagonal `μ|A| ≤ 2` is Sub329 `many14_of_small271`
unconditional; otherwise Sub329 `dens_gain_of_W270271` gives
`μ(1+1/64) ≤ dens127 S B' x'` at one floor radius, and
`exists_step_of_abstract_gain272` packages it (single application;
no iteration) into a `StepProps269` successor. (iii-β) is automatic
(`beta_le_64_65_of_half272`); (iii-Q) is carried in `hRealize` for
the `RelPerStep269` route and is not needed for this density clause. -/
theorem hRank1Needed272 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G))
    (hRealize : Rank1RealizePack272 (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)) :
    Erdos787Analytic.Sub329Rank1Fix.Rank1Needed271 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens hμle
  by_cases hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
  · exact Or.inl (Erdos787Analytic.Sub329Rank1Fix.many14_of_small271 hsmall)
  · obtain ⟨𝔊, k, γ, ρ, hρ0, hρ2, hreg, hdpos, S, X, hS, hX, hXB, χ, hχact,
        τ0, hτ0pos, hτ014, hτ0coeff, hlink, ρ', hρ'pos, hρ'ge, hρ'le, hreg',
        hβid, _hQ, hBsize, hpack⟩ :=
      hRealize hd0 hsub hdens hμle (not_le.mp hsmall)
    obtain ⟨x', hx'gain⟩ :=
      Erdos787Analytic.Sub329Rank1Fix.dens_gain_of_W270271
        (hW270 (G := 𝔊.carrier)) γ hρ0 hρ2 hreg hdpos hS hX hXB χ hχact
        hτ0pos hτ014 hτ0coeff hlink hρ'pos hρ'ge hρ'le hreg'
    rw [hβid] at hx'gain
    obtain ⟨tt, A', hAsub, hAcard, hboxcard, hmid⟩ := hpack x'
    have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
    have hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
      by_contra hc
      push_neg at hc
      have h0 : ((box261 Ns).card : ℝ) = 0 :=
        le_antisymm hc (Nat.cast_nonneg _)
      have hμ0 : density261 A (box261 Ns) = 0 := by
        unfold density261
        rw [h0, div_zero]
      linarith [hμpos, hμ0.le]
    have hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ) := by
      rw [hboxcard]
      exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ'pos.le⟩
    exact Or.inr (exists_step_of_abstract_gain272 hd0 hx'gain hAsub hAcard
      hboxcard hboxNs hboxTt hBsize hmid)

end Erdos787Analytic.Sub333Rank1Succ

#print axioms Erdos787Analytic.Sub333Rank1Succ.midCount261_image_sub272
#print axioms Erdos787Analytic.Sub333Rank1Succ.exists_step_of_interval_gain272
#print axioms Erdos787Analytic.Sub333Rank1Succ.size_retention_of_density_gain272
#print axioms Erdos787Analytic.Sub333Rank1Succ.exists_step_of_abstract_gain272
#print axioms Erdos787Analytic.Sub333Rank1Succ.dens_gain1024_of_iiiW272
#print axioms Erdos787Analytic.Sub333Rank1Succ.hRank1Needed272
