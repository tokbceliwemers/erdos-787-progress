import Erdos787Analytic.Sub294Km810

/-!
# Sub266 (KM Prop 8.10, bridge B2): proof of Prop 8.10 modulo named inputs

Scratch only: `C:\Temp\opencode\sub266_prop810.lean` (+ report
`C:\Temp\opencode\sub266_prop810.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`.

Sub271 copy: verbatim copy of Sub307Prop810.lean, modified only to
restate the main theorem in explicit-constants form
`prop810810_explicit271` (constants `Cp810 ε`, `Cs810 ε` defined in §7
from Sub307's proof lines 671-672; no per-instance `∃ Cprog Csize`
after `r, Ns, A`), plus the `ε = 1/512` arithmetic corollaries
`Cp810_512`, `Cs810_512` and specialised corollary
`prop810810_explicit271_at512`. Namespace `Sub271Prop810Exp`.

Paper: Kelley--Meka, arXiv:2302.05537v6, Prop 8.10
`obtaining-nice-config` (tex 2570--2586 statement, 2587--2669 proof).
Conclusion form is Sub294's `Erdos787Analytic.Sub294Km810.Prop810Outcome810`
verbatim (checked by `#check`): many progressions
`(r:ℝ)^(-(Cprog*r)) * μ * |A|² ≤ midCount261 A`, or
`∃ r' Ns' A' φ, A' ⊆ A ∧ (∀ a ∈ A', φ a ∈ box261 Ns') ∧ Freiman2Hom261 A' φ
∧ r' ≤ r ∧ (r:ℝ)^(-(Csize*r)) * |A| ≤ |A'|`
and (nice image at density `≥ (1-5ε)μ`, `IsNice810 (ε/(2r)) Ns' (A'.image φ)`)
or (density `≥ (1+ε/2)μ`).

**r = 1 flaw in the Sub294 form (load-bearing).** At `r = 1` both symbolic
factors equal `1` for every `Cprog, Csize`
(`(1:ℝ)^(-(C*1)) = 1`), so the outcome would require `|A'| ≥ |A|`
(hence `A' = A`) and `μ·|A|² ≤ midCount A`. This is false for the full
interval `A = [2] ⊆ ℤ`, `ε = 1/10`, `μ = 1`: `midCount = 2 < 4 = μ|A|²`;
the nice branch would need an injective Freiman `φ : {1,2} → [p]`
(`p` odd prime) with `R_{φ(A)}(2φz) ≤ (μ'/4)|A| = 1/p ≤ 1/3`, impossible
since `R ≥ 1` (the pair `(z,z)`); the increment branch needs density
`≥ 1 + ε/2 > 1`. So the literal outcome is unprovable at `r = 1` (the
paper's `r^{-O(r)}` is meant with an ε-dependent constant factor, which
is `1` at `r = 1` in Sub294's encoding). At `r = 0` it holds by the
many-progressions branch (factor `(0:ℝ)^0 = 1`, box card `1`).
The main theorem `prop810810` therefore carries the hypothesis `2 ≤ r`
(the only change to the Sub294 form needed for truth; `Cprog, Csize`
are then chosen depending on `ε`, as the paper's footnote allows).

Contents, following the paper proof (tex 2587--2669):
* §1 generic averaging (`exists_ge_avg810`), Freiman-2 for translations,
  `rPlus262` monotonicity, `midCount261 A = Σ_z R_A(2z)`
  (`midCount_eq_sum_rPlus810`), translation invariance of `rPlus262`.
* §2 Markov pruning for niceness (4): `prune810 A ε` keeps
  `R_A(2x) ≤ (4/ε)·𝔼_z R_A(2z)` and retains `≥ (1-ε/4)|A|`
  (`prune_card_ge810`, tex 2603--2607).
* §3 one-coordinate fixing pigeonhole (`exists_slice_ge810`, tex
  2592--2601 core), single-prime Bertrand interval
  (`exists_prime810` via Mathlib `Nat.bertrand` =
  `Nat.exists_prime_lt_and_le_two_mul`), composite-length fallback
  (`exists_nat_length810`).
* §4 constant algebra (`factor_increment810`, `factor_nice810` with the
  sharp `(1-2ε)` from `X₁+X₂ ≤ 3ε`, which repairs the paper's
  `(1-ε/2)` upper-portion factor: `(1-ε)(1-2ε)(1-ε/4) ≥ 1-5ε`),
  the `μ₁''/μ₂''` dichotomy + Markov translate choice
  (`dichotomy810`, tex 2625--2648, via `exists_ge_avg810` applied to
  `μ₁+μ₂`), and `r`-power bookkeeping (`rpow_neg_le810`).
* §5 subcube definitions (`subBox810`, `upperSubBox810` with
  `lo810 = ⌊2δp⌋₊+1`, `upLen810`, `mu1_810`, `mu2_810`, `dens_810`,
  `transBox810 = ∏[-p_i,N_i]`), card lemmas, membership characterisation
  of the upper sub-box, `dens = (|U|/|P|)·μ₁`.
* §6 named inputs (the only unproved analytic/arithmetic facts):
  `PrimeSupply810` (distinct odd primes `p_i ∈ [δN_i/2, δN_i]`; this is
  where small-coordinate fixing (tex 2592--2601) and the many-primes
  supply (tex 2590, PNT-strength) are absorbed — Bertrand alone gives
  only one prime per interval, see `exists_prime810`),
  `SmoothingInput810` (one-sided smoothing expectations
  `𝔼_a μ_i''(a) ≥ (1-ε/2)μ'`, meant to follow from
  `(1+δ)^{-r}μ' ≥ (1-δr)μ'`, tex 2634--2637),
  `AlignmentInput810` (`a+v+b-b' ∈ U_a`, the floor check of tex
  2616--2628).
* §7 `prop810810`: assembly to `Prop810Outcome810` — increment branch
  on `U_a` (box `upLen810`), increment branch on a translate of the
  difference cube `B` (box `2m810+1`, averaging over `b'`),
  nice branch (`IsNice810` (1)--(4) from prime supply, upper-sub-box
  membership, the μ₂'' sum identity, pruning + translation invariance
  of `rPlus`), or many progressions when niceness (4) fails
  (`Σ_z R_A(2z) ≥ (ε/16)μ''|A||A''| ≥ r^{-Cprog·r}μ|A|²`, tex
  2649--2665).

Primality is used in the paper's Prop 8.10 proof only for niceness (1)
of the output (distinct odd primes for the downstream cyclic embedding
Prop 8.9); the averaging/smoothing/Markov core needs only the length
bounds `δN_i/2 ≤ p_i ≤ δN_i`. See report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810

namespace Erdos787Analytic.Sub328Prop810Exp

variable {r : ℕ}

/-! ## §1. Generic averaging, Freiman translations, representation counts -/

/-- Averaging: some value is at least the mean. -/
theorem exists_ge_avg810 {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (f : ι → ℝ) :
    ∃ a ∈ T, (∑ x ∈ T, f x) / (T.card : ℝ) ≤ f a := by
  have hcard : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have heq : (∑ _x ∈ T, (∑ y ∈ T, f y) / (T.card : ℝ)) = ∑ x ∈ T, f x := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((T.card : ℝ)) _,
      div_mul_cancel₀ _ (ne_of_gt hcard)]
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (f := fun _ =>
    (∑ y ∈ T, f y) / (T.card : ℝ)) (g := f) hT (le_of_eq heq)
  exact ⟨a, ha, hle⟩

/-- Translations are Freiman 2-homomorphisms (all orders in the paper). -/
theorem freiman2_add_const810 {A : Finset (Fin r → ℤ)} (k : Fin r → ℤ) :
    Freiman2Hom261 A (fun x => x + k) := by
  intro x _hx y _hy u _hu v _hv h
  linear_combination h

/-- Subtraction of a constant is a translation. -/
theorem freiman2_sub_const810 {A : Finset (Fin r → ℤ)} (k : Fin r → ℤ) :
    Freiman2Hom261 A (fun x => x - k) := by
  have h := freiman2_add_const810 (A := A) (-k)
  simpa only [sub_eq_add_neg] using h

/-- `R` is monotone in the set. -/
theorem rPlus_mono810 {A B : Finset (Fin r → ℤ)} (h : B ⊆ A) (x : Fin r → ℤ) :
    rPlus262 B x ≤ rPlus262 A x := by
  unfold rPlus262
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨h hp.1.1, h hp.1.2⟩, hp.2⟩

/-- `Σ_z R_A(2z)` counts the midpoint triples: `midCount261 A = Σ_z R_A(2z)`
(the bridge between the paper's `Σ_z R_A(2z)` and Sub294's `midCount261`). -/
theorem midCount_eq_sum_rPlus810 (A : Finset (Fin r → ℤ)) :
    (midCount261 A : ℝ) = ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := by
  classical
  have hnat : midCount261 A = ∑ z ∈ A, rPlus262 A (z + z) := by
    unfold midCount261 midTripleSet261 rPlus262
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := A) (by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product] at ht
      exact Finset.mem_coe.mpr ht.1.2.2)]
    apply Finset.sum_congr rfl
    intro z _hz
    apply Finset.card_bij (fun t _ => (t.1, t.2.1))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, hsum⟩, hz2⟩ := ht
      exact ⟨⟨h1, h2⟩, by rw [← hz2]; exact hsum⟩
    · intro t ht u hu htu
      simp only [Finset.mem_filter, Finset.mem_product] at ht hu
      have h1 : t.1 = u.1 :=
        congrArg (fun q : (Fin r → ℤ) × (Fin r → ℤ) => q.1) htu
      have h2 : t.2.1 = u.2.1 :=
        congrArg (fun q : (Fin r → ℤ) × (Fin r → ℤ) => q.2) htu
      have h3 : t.2.2 = u.2.2 := by
        have ht3 := ht.2; have hu3 := hu.2
        rw [ht3, hu3]
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.1, p.2, z), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product]
      exact ⟨⟨⟨hp.1.1, hp.1.2, _hz⟩, hp.2⟩, rfl⟩
  rw [hnat]
  push_cast
  rfl

/-- Translation invariance of `R` at doubled points. -/
theorem rPlus_image_add_const810 (A : Finset (Fin r → ℤ)) (c z : Fin r → ℤ) :
    rPlus262 (A.image (fun x => x + c)) ((z + c) + (z + c))
      = rPlus262 A (z + z) := by
  classical
  have hinj : Function.Injective (fun x : Fin r → ℤ => x + c) :=
    add_left_injective c
  have hset : (((A.image (fun x => x + c)) ×ˢ (A.image (fun x => x + c))).filter
        (fun p => p.1 + p.2 = (z + c) + (z + c)))
      = (((A ×ˢ A).filter (fun p => p.1 + p.2 = z + z)).image
          (fun p => (p.1 + c, p.2 + c))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨x0, hx0, rfl⟩, ⟨y0, hy0, rfl⟩⟩, hsum⟩
      exact ⟨(x0, y0), ⟨⟨hx0, hy0⟩, by linear_combination hsum⟩, rfl⟩
    · rintro ⟨⟨x0, y0⟩, ⟨⟨hx0, hy0⟩, hsum⟩, hxy⟩
      have h1 : x0 + c = x := congrArg Prod.fst hxy
      have h2 : y0 + c = y := congrArg Prod.snd hxy
      subst h1; subst h2
      exact ⟨⟨⟨x0, hx0, rfl⟩, ⟨y0, hy0, rfl⟩⟩, by linear_combination hsum⟩
  unfold rPlus262
  rw [hset, Finset.card_image_of_injective _ (fun p q h => Prod.ext
    (by have h1 := congrArg Prod.fst h; linear_combination h1)
    (by have h2 := congrArg Prod.snd h; linear_combination h2))]

/-! ## §2. Markov pruning for niceness (4) (tex 2603--2607) -/

/-- Mean of `R_A(2z)` over `z ∈ A`. -/
noncomputable def avgR810 (A : Finset (Fin r → ℤ)) : ℝ :=
  (∑ z ∈ A, (rPlus262 A (z + z) : ℝ)) / (A.card : ℝ)

/-- The pruned set of tex 2603: points with `R_A(2x) ≤ (4/ε)·𝔼_z R_A(2z)`. -/
noncomputable def prune810 (A : Finset (Fin r → ℤ)) (ε : ℝ) :
    Finset (Fin r → ℤ) :=
  A.filter (fun x => (rPlus262 A (x + x) : ℝ) ≤ (4 / ε) * avgR810 A)

theorem prune810_subset810 (A : Finset (Fin r → ℤ)) (ε : ℝ) :
    prune810 A ε ⊆ A := Finset.filter_subset _ _

theorem mem_prune810810 {A : Finset (Fin r → ℤ)} {ε : ℝ} {x : Fin r → ℤ} :
    x ∈ prune810 A ε ↔ x ∈ A ∧
      (rPlus262 A (x + x) : ℝ) ≤ (4 / ε) * avgR810 A := by
  simp [prune810, Finset.mem_filter]

theorem prune_spec810 {A : Finset (Fin r → ℤ)} {ε : ℝ} {x : Fin r → ℤ}
    (hx : x ∈ prune810 A ε) :
    (rPlus262 A (x + x) : ℝ) ≤ (4 / ε) * avgR810 A :=
  (mem_prune810810.mp hx).2

theorem avgR_nonneg810 (A : Finset (Fin r → ℤ)) : 0 ≤ avgR810 A := by
  unfold avgR810
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

theorem sum_rPlus_eq_avg810 {A : Finset (Fin r → ℤ)} (hA : A.Nonempty) :
    (∑ z ∈ A, (rPlus262 A (z + z) : ℝ)) = avgR810 A * (A.card : ℝ) := by
  have hcard : (A.card : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Finset.card_pos.mpr hA : (0 : ℝ) < (A.card : ℝ))
  unfold avgR810
  rw [div_mul_cancel₀ _ hcard]

/-- Markov: the pruned set keeps `≥ (1 - ε/4)|A|` points (tex 2606). -/
theorem prune_card_ge810 {A : Finset (Fin r → ℤ)} {ε : ℝ} (hε : 0 < ε)
    (hA : A.Nonempty) :
    (1 - ε / 4) * (A.card : ℝ) ≤ ((prune810 A ε).card : ℝ) := by
  classical
  set bad := A.filter (fun x => ¬ (rPlus262 A (x + x) : ℝ)
    ≤ (4 / ε) * avgR810 A) with hbaddef
  have hcard : ((prune810 A ε).card : ℝ) + (bad.card : ℝ) = (A.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := A) (p := fun x => (rPlus262 A (x + x) : ℝ) ≤ (4 / ε) * avgR810 A)
    rw [← hbaddef] at h
    have h' : (prune810 A ε).card + bad.card = A.card := h
    exact_mod_cast h'
  by_cases havg : avgR810 A = 0
  · have hsum0 : (∑ z ∈ A, (rPlus262 A (z + z) : ℝ)) = 0 := by
      rw [sum_rPlus_eq_avg810 hA, havg, zero_mul]
    have hall : ∀ z ∈ A, rPlus262 A (z + z) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := A) (f := fun z => (rPlus262 A (z + z) : ℝ))
        (fun z _ => by positivity)).mp hsum0
      intro z hz
      have hz0 := h z hz
      exact_mod_cast hz0
    have hprune : prune810 A ε = A := by
      apply Finset.Subset.antisymm (prune810_subset810 A ε)
      intro x hx
      rw [mem_prune810810]
      refine ⟨hx, ?_⟩
      rw [hall x hx, havg]
      simp
    rw [hprune]
    have hnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ ε / 4 by linarith) hnn]
  · have havgpos : 0 < avgR810 A :=
      lt_of_le_of_ne (avgR_nonneg810 A) (Ne.symm havg)
    have hsum_bad_le : (∑ x ∈ bad, (rPlus262 A (x + x) : ℝ))
        ≤ ∑ x ∈ A, (rPlus262 A (x + x) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    have hsum_bad_ge : (bad.card : ℝ) * ((4 / ε) * avgR810 A)
        ≤ ∑ x ∈ bad, (rPlus262 A (x + x) : ℝ) := by
      have hconst : (bad.card : ℝ) * ((4 / ε) * avgR810 A)
          = ∑ _x ∈ bad, ((4 / ε) * avgR810 A) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      apply Finset.sum_le_sum
      intro x hx
      rw [hbaddef, Finset.mem_filter] at hx
      exact le_of_lt (not_le.mp hx.2)
    have hle : (bad.card : ℝ) * ((4 / ε) * avgR810 A)
        ≤ avgR810 A * (A.card : ℝ) := by
      rw [← sum_rPlus_eq_avg810 hA]
      exact le_trans hsum_bad_ge hsum_bad_le
    have hεne : ε ≠ 0 := ne_of_gt hε
    have h2 : (bad.card : ℝ) * (4 / ε) ≤ (A.card : ℝ) := by
      apply (mul_le_mul_iff_left₀ havgpos).mp
      calc (bad.card : ℝ) * (4 / ε) * avgR810 A
          = (bad.card : ℝ) * ((4 / ε) * avgR810 A) := by ring
        _ ≤ avgR810 A * (A.card : ℝ) := hle
        _ = (A.card : ℝ) * avgR810 A := by ring
    have hbadle : (bad.card : ℝ) ≤ (ε / 4) * (A.card : ℝ) := by
      have hε4 : (0 : ℝ) ≤ ε / 4 := by linarith
      calc (bad.card : ℝ) = ((bad.card : ℝ) * (4 / ε)) * (ε / 4) := by
            field_simp
        _ ≤ (A.card : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_right h2 hε4
        _ = (ε / 4) * (A.card : ℝ) := by ring
    linarith [hcard, hbadle]

/-! ## §3. Fixing a small coordinate (core), Bertrand, composite lengths -/

/-- Fixing one coordinate at a density-maximising slice (tex 2592--2601,
pigeonhole core): some slice has `≥ |A|/N_{i₀}` points. Iterating this
over small coordinates and projecting (rank drop) is absorbed into
`PrimeSupply810` in §6. -/
theorem exists_slice_ge810 {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hA : A ⊆ box261 Ns) (hN : ∀ i, 0 < Ns i) (i0 : Fin r) :
    ∃ x ∈ Finset.Icc (1 : ℤ) (Ns i0 : ℤ),
      (A.card : ℝ) / (Ns i0 : ℝ)
        ≤ ((A.filter (fun a => a i0 = x)).card : ℝ) := by
  classical
  have hTne : (Finset.Icc (1 : ℤ) (Ns i0 : ℤ)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hN i0⟩⟩
  have hcardT : ((Finset.Icc (1 : ℤ) (Ns i0 : ℤ)).card : ℝ) = (Ns i0 : ℝ) := by
    rw [Int.card_Icc]
    simp
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun a : Fin r → ℤ => a i0) (s := A)
    (t := Finset.Icc (1 : ℤ) (Ns i0 : ℤ)) (by
      intro a ha
      rw [Finset.mem_coe] at ha ⊢
      have hab := hA ha
      rw [mem_box261] at hab
      exact Finset.mem_Icc.mpr (hab i0))
  obtain ⟨x, hx, hle⟩ := exists_ge_avg810 _ hTne
    (fun x => ((A.filter (fun a => a i0 = x)).card : ℝ))
  refine ⟨x, hx, ?_⟩
  have hsumr : (∑ x ∈ Finset.Icc (1 : ℤ) (Ns i0 : ℤ),
      ((A.filter (fun a => a i0 = x)).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast hfib.symm
  rw [hsumr, hcardT] at hle
  exact hle

/-- **Bertrand (Mathlib `Nat.bertrand`), one prime per interval**:
for `δN ≥ 4` there is a prime `p ≠ 2` with `δN/2 ≤ p ≤ δN`.
Distinctness for all coordinates simultaneously needs the
many-primes input `PrimeSupply810` (paper cites PNT, tex 2590). -/
theorem exists_prime810 {δ : ℝ} {N : ℕ} (hδN : 4 ≤ δ * (N : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ δ * (N : ℝ) / 2 ≤ (p : ℝ)
      ∧ (p : ℝ) ≤ δ * (N : ℝ) := by
  have hnn : (0 : ℝ) ≤ δ * (N : ℝ) / 2 := by linarith
  have hfloor2 : 2 ≤ ⌊δ * (N : ℝ) / 2⌋₊ :=
    Nat.le_floor (by exact_mod_cast (show (2 : ℝ) ≤ δ * (N : ℝ) / 2 by linarith))
  obtain ⟨p, hp, hgt, hle⟩ := Nat.bertrand ⌊δ * (N : ℝ) / 2⌋₊
    (by omega)
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have hlt := Nat.lt_floor_add_one (δ * (N : ℝ) / 2)
    have hpge : (⌊δ * (N : ℝ) / 2⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
      have h : ⌊δ * (N : ℝ) / 2⌋₊ + 1 ≤ p := hgt
      exact_mod_cast h
    linarith
  · have hfl := Nat.floor_le hnn
    have hple : (p : ℝ) ≤ 2 * (⌊δ * (N : ℝ) / 2⌋₊ : ℝ) := by exact_mod_cast hle
    linarith

/-- Composite fallback: an integer length in `[x/2, x]` for `x ≥ 2`
(no primality needed for the averaging core of Prop 8.10). -/
theorem exists_nat_length810 {x : ℝ} (hx : 2 ≤ x) :
    ∃ n : ℕ, x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x := by
  refine ⟨⌊x⌋₊, ?_, Nat.floor_le (by linarith)⟩
  have h1 := Nat.lt_floor_add_one x
  have h2 := Nat.floor_le (show (0 : ℝ) ≤ x by linarith)
  constructor <;> linarith

/-! ## §4. Constant algebra, dichotomy, `r`-power bookkeeping -/

/-- Increment factor: `(1+ε)(1-ε/4) ≥ 1+ε/2` (tex 2632). -/
theorem factor_increment810 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 + ε / 2 ≤ (1 + ε) * (1 - ε / 4) := by
  have h := mul_nonneg h0 (show (0 : ℝ) ≤ 1 - ε by linarith)
  nlinarith [h]

/-- Nice factor with the sharp `(1-2ε)`: `(1-ε)(1-2ε)(1-ε/4) ≥ 1-5ε`
(tex 2651; the paper's `(1-4ε)` is weakened from `X₁+X₂ ≤ 3ε`). -/
theorem factor_nice810 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10) :
    1 - 5 * ε ≤ (1 - ε) * (1 - 2 * ε) * (1 - ε / 4) := by
  have hε2 : ε ^ 2 ≤ (1 / 10) * ε := by
    have h := mul_le_mul_of_nonneg_left h1 h0
    nlinarith [h]
  have hε3 : ε ^ 3 ≤ ε ^ 2 / 10 := by
    have h := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 2)
    nlinarith [h]
  nlinarith [hε2, hε3, sq_nonneg ε, h0, mul_nonneg h0 h0]

/-- **The `μ₁''/μ₂''` dichotomy and Markov translate choice**
(tex 2625--2648): either some translate gives a `(1+ε)μ'` increment in
`μ₁` or `μ₂`, or some translate has both `≥ (1-2ε)μ'` (and both
`≤ (1+ε)μ'`). Proof: apply averaging to `X₁+X₂` (equivalently to
`μ₁+μ₂` against the uniform upper bound). -/
theorem dichotomy810 {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (μ1 μ2 : ι → ℝ) (μ' ε : ℝ) (hμ' : 0 < μ')
    (h1 : (1 - ε / 2) * μ' ≤ (∑ a ∈ T, μ1 a) / (T.card : ℝ))
    (h2 : (1 - ε / 2) * μ' ≤ (∑ a ∈ T, μ2 a) / (T.card : ℝ)) :
    (∃ a ∈ T, (1 + ε) * μ' ≤ μ1 a ∨ (1 + ε) * μ' ≤ μ2 a)
      ∨ (∃ a ∈ T, μ1 a ≤ (1 + ε) * μ' ∧ μ2 a ≤ (1 + ε) * μ'
          ∧ (1 - 2 * ε) * μ' ≤ μ1 a ∧ (1 - 2 * ε) * μ' ≤ μ2 a) := by
  by_cases hex : ∃ a ∈ T, (1 + ε) * μ' ≤ μ1 a ∨ (1 + ε) * μ' ≤ μ2 a
  · exact Or.inl hex
  · right
    push_neg at hex
    have hcard : (0 : ℝ) < (T.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hT
    have hsum1 : (1 - ε / 2) * μ' * (T.card : ℝ) ≤ ∑ a ∈ T, μ1 a :=
      (le_div_iff₀ hcard).mp h1
    have hsum2 : (1 - ε / 2) * μ' * (T.card : ℝ) ≤ ∑ a ∈ T, μ2 a :=
      (le_div_iff₀ hcard).mp h2
    obtain ⟨a, ha, hle⟩ := exists_ge_avg810 T hT (fun a => μ1 a + μ2 a)
    rw [Finset.sum_add_distrib] at hle
    have havgge : (2 - ε) * μ'
        ≤ ((∑ a ∈ T, μ1 a) + (∑ a ∈ T, μ2 a)) / (T.card : ℝ) := by
      rw [le_div_iff₀ hcard]
      have heq : ((2 - ε) * μ') * (T.card : ℝ)
          = (1 - ε / 2) * μ' * (T.card : ℝ)
            + (1 - ε / 2) * μ' * (T.card : ℝ) := by ring
      rw [heq]
      exact add_le_add hsum1 hsum2
    refine ⟨a, ha, (hex a ha).1.le, (hex a ha).2.le, ?_, ?_⟩
    · linarith [hle, havgge, (hex a ha).2.le]
    · linarith [hle, havgge, (hex a ha).1.le]

/-- `(r)^{-(C·r)} = ((r)^{-C})^r` (converting Sub294's `rpow` form). -/
theorem rpow_neg_mul_eq_pow810 {C : ℝ} {r : ℕ} :
    (r : ℝ) ^ (-(C * (r : ℝ))) = ((r : ℝ) ^ (-C)) ^ r := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.zero_le r
  rw [← Real.rpow_natCast ((r : ℝ) ^ (-C)) r, ← Real.rpow_mul hr0]
  congr 1
  ring

/-- **Symbolic-constant bound**: for `r ≥ 2`, `t ≥ 1`, `k ≥ 0`,
`r^{-(k + log₂ t)} ≤ 1/(t·r^k)`. Used to choose `Cprog, Csize`
(depending on `ε`) dominating every loss factor. -/
theorem rpow_neg_le810 {t k : ℝ} (ht : 1 ≤ t) (hk : 0 ≤ k)
    {r : ℝ} (hr : 2 ≤ r) :
    (r : ℝ) ^ (-(k + Real.logb 2 t)) ≤ 1 / (t * (r : ℝ) ^ k) := by
  have htpos : 0 < t := by linarith
  have hrpos : (0 : ℝ) < r := by linarith
  have hlognn : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht
  have h1 : t ≤ (r : ℝ) ^ (Real.logb 2 t) := by
    calc t = (2 : ℝ) ^ (Real.logb 2 t) :=
          (Real.rpow_logb (by norm_num) (by norm_num) htpos).symm
      _ ≤ (r : ℝ) ^ (Real.logb 2 t) :=
          Real.rpow_le_rpow (by norm_num) hr hlognn
  have h2 : t * (r : ℝ) ^ k ≤ (r : ℝ) ^ (k + Real.logb 2 t) := by
    rw [Real.rpow_add hrpos k (Real.logb 2 t)]
    have h := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg hrpos.le k)
    rw [mul_comm ((r : ℝ) ^ (Real.logb 2 t)) ((r : ℝ) ^ k)] at h
    exact h
  have hpos : 0 < t * (r : ℝ) ^ k :=
    mul_pos htpos (Real.rpow_pos_of_pos hrpos k)
  rw [Real.rpow_neg hrpos.le, one_div]
  exact inv_anti₀ hpos h2

/-- For `0 ≤ c ≤ 1` and `n ≥ 1`, `c^n ≤ c`. -/
theorem pow_le_self810 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) : c ^ n ≤ c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [pow_succ]
  calc c ^ m * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1) hc0
    _ = c := one_mul c

/-! ## §5. Subcube definitions and card/membership lemmas -/

/-- Lower endpoint of the upper portion (relative coordinates):
`lo_i = ⌊2δp_i⌋₊ + 1`, so relative coordinates `≥ lo_i` satisfy
`≥ 2δp_i` (niceness (2) after translation). -/
noncomputable def lo810 (δ : ℝ) (p : Fin r → ℕ) (i : Fin r) : ℕ :=
  ⌊2 * δ * (p i : ℝ)⌋₊ + 1

/-- Side lengths of the upper portion: `p_i + 1 - lo_i`. -/
noncomputable def upLen810 (δ : ℝ) (p : Fin r → ℕ) : Fin r → ℕ :=
  fun i => p i + 1 - lo810 δ p i

/-- Shift vector `lo - 1` (the lower-left corner offset of `U`). -/
noncomputable def shift810 (δ : ℝ) (p : Fin r → ℕ) : Fin r → ℤ :=
  fun i => (lo810 δ p i : ℤ) - 1

/-- The subcube `P_a = a + ∏[p_i]` (tex 2610). -/
noncomputable def subBox810 (a : Fin r → ℤ) (p : Fin r → ℕ) :
    Finset (Fin r → ℤ) :=
  (box261 p).image (fun y => a + y)

/-- The upper portion `U_a` of `P_a` (tex 2612, 2473):
`a + (shift) + ∏[upLen_i]`. -/
noncomputable def upperSubBox810 (δ : ℝ) (a : Fin r → ℤ) (p : Fin r → ℕ) :
    Finset (Fin r → ℤ) :=
  (box261 (upLen810 δ p)).image (fun y => a + shift810 δ p + y)

/-- `μ₁''(a) = |A' ∩ U_a| / |U_a|` (tex 2626). -/
noncomputable def mu1_810 (δ : ℝ) (A' : Finset (Fin r → ℤ)) (a : Fin r → ℤ)
    (p : Fin r → ℕ) : ℝ :=
  density261 (A' ∩ upperSubBox810 δ a p) (upperSubBox810 δ a p)

/-- Final density `μ''(a) = |A' ∩ U_a| / |P_a|` (tex 2651). -/
noncomputable def dens_810 (δ : ℝ) (A' : Finset (Fin r → ℤ)) (a : Fin r → ℤ)
    (p : Fin r → ℕ) : ℝ :=
  density261 (A' ∩ upperSubBox810 δ a p) (subBox810 a p)

/-- Middle-slice centre `v` (tex 2618, Def 8.8). -/
noncomputable def v810 (δ : ℝ) (p : Fin r → ℕ) : Fin r → ℤ :=
  fun i => ⌊(1 / 2 + δ / 2) * (p i : ℝ)⌋

/-- Half-side `m` of the difference cube `B` (tex 2619, Def 8.8). -/
noncomputable def m810 (δ : ℝ) (p : Fin r → ℕ) : Fin r → ℕ :=
  fun i => ⌊δ * (p i : ℝ) / 3⌋₊

/-- `μ₂''(a) = 𝔼_{b,b'∈B} 𝟙_{A'}(a+v+b-b')` (tex 2628). -/
noncomputable def mu2_810 (δ : ℝ) (A' : Finset (Fin r → ℤ)) (a : Fin r → ℤ)
    (p : Fin r → ℕ) : ℝ :=
  ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
    * ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
    * ∑ b ∈ cubeBox263 (m810 δ p), ∑ b' ∈ cubeBox263 (m810 δ p),
        (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0)

/-- Translate range `∏[-p_i, N_i]` for the smoothing average (tex 2634). -/
noncomputable def transBox810 (Ns p : Fin r → ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (-(p i : ℤ)) (Ns i : ℤ))

theorem card_subBox810 (a : Fin r → ℤ) (p : Fin r → ℕ) :
    (subBox810 a p).card = ∏ i, p i := by
  unfold subBox810
  rw [Finset.card_image_of_injective _ (add_right_injective a), card_box261]

theorem card_upperSubBox810 (δ : ℝ) (a : Fin r → ℤ) (p : Fin r → ℕ) :
    (upperSubBox810 δ a p).card = ∏ i, upLen810 δ p i := by
  unfold upperSubBox810
  have hinj : Function.Injective
      (fun y : Fin r → ℤ => a + shift810 δ p + y) := by
    intro x y h
    linear_combination h
  rw [Finset.card_image_of_injective _ hinj, card_box261]

theorem card_cubeBox810 (m : Fin r → ℕ) :
    (cubeBox263 m).card = ∏ i, (2 * m i + 1) := by
  unfold cubeBox263
  rw [Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  have h1 : ((m i : ℤ) + 1 - (-(m i : ℤ))) = 2 * (m i : ℤ) + 1 := by ring
  rw [h1]
  have h2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ 2 * (m i : ℤ) + 1 by positivity)
  exact_mod_cast h2

theorem mem_upper_iff810 {δ : ℝ} {p : Fin r → ℕ} {a x : Fin r → ℤ}
    (hlo : ∀ i, lo810 δ p i ≤ p i + 1) :
    x ∈ upperSubBox810 δ a p ↔
      ∀ i, (lo810 δ p i : ℤ) ≤ x i - a i ∧ x i - a i ≤ (p i : ℤ) := by
  have hup : ∀ i, ((upLen810 δ p i : ℕ) : ℤ)
      = (p i : ℤ) + 1 - (lo810 δ p i : ℤ) := by
    intro i
    unfold upLen810
    have h := hlo i
    omega
  unfold upperSubBox810
  constructor
  · intro hx i
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    rw [mem_box261] at hy
    obtain ⟨h1, h2⟩ := hy i
    rw [hup i] at h2
    have hxi : x i = a i + ((lo810 δ p i : ℤ) - 1) + y i := by
      have h := congrFun hyx i
      simp only [Pi.add_apply, shift810] at h
      omega
    constructor <;> omega
  · intro hx
    refine Finset.mem_image.mpr
      ⟨fun i => x i - a i - ((lo810 δ p i : ℤ) - 1), ?_, ?_⟩
    · rw [mem_box261]
      intro i
      obtain ⟨h1, h2⟩ := hx i
      rw [hup i]
      constructor <;> omega
    · funext i
      simp only [Pi.add_apply, shift810]
      ring

theorem upper_subset_subBox810 {δ : ℝ} {p : Fin r → ℕ}
    (hlo : ∀ i, lo810 δ p i ≤ p i + 1) (a : Fin r → ℤ) :
    upperSubBox810 δ a p ⊆ subBox810 a p := by
  intro x hx
  rw [mem_upper_iff810 hlo] at hx
  unfold subBox810
  refine Finset.mem_image.mpr ⟨fun i => x i - a i, ?_, ?_⟩
  · rw [mem_box261]
    intro i
    obtain ⟨h1, h2⟩ := hx i
    have hlo1 : (1 : ℤ) ≤ (lo810 δ p i : ℤ) := by
      unfold lo810
      omega
    constructor <;> omega
  · funext i
    simp only [Pi.add_apply]
    ring

/-- `dens = (|U|/|P|) · μ₁` (tex 2651 first equality). -/
theorem dens_eq810 {δ : ℝ} {A' : Finset (Fin r → ℤ)} {a : Fin r → ℤ}
    {p : Fin r → ℕ}
    (hU : (0 : ℝ) < ((upperSubBox810 δ a p).card : ℝ))
    (hP : (0 : ℝ) < ((subBox810 a p).card : ℝ)) :
    dens_810 δ A' a p
      = ((upperSubBox810 δ a p).card : ℝ) / ((subBox810 a p).card : ℝ)
        * mu1_810 δ A' a p := by
  unfold dens_810 mu1_810 density261
  field_simp

/-! ## §6. Named inputs -/

/-- **Prime supply** (arithmetic input, tex 2590--2601): distinct odd
primes `p_i ∈ [δN_i/2, δN_i]`. This absorbs the many-primes lower bound
in `[n/2,n]` for `n ≥ n₀` (PNT-strength; Mathlib's Bertrand gives only
one prime per interval, cf. `exists_prime810`) and the fixing of small
coordinates (`δN_i < n₀`, §3 core proved). Primality is needed only for
niceness (1) of the output. -/
def PrimeSupply810 (δ : ℝ) (Ns : Fin r → ℕ) : Prop :=
  ∃ p : Fin r → ℕ, Function.Injective p ∧ ∀ i, Nat.Prime (p i) ∧ p i ≠ 2
    ∧ δ * (Ns i : ℝ) / 2 ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ δ * (Ns i : ℝ)

/-- **One-sided smoothing** (analytic input, tex 2634--2637, paper's
`smoothing`/`one-sided`): for every `A' ⊆ A`, the translate-averaged
`μ₁'',μ₂''` are `≥ (1-ε/2)μ'` (mean to follow from
`(1+δ)^{-r}μ' ≥ (1-δr)μ'`, `δr = ε/2`). -/
def SmoothingInput810 (δ ε : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
    (p : Fin r → ℕ) : Prop :=
  ∀ A' ⊆ A,
    (1 - ε / 2) * density261 A' (box261 Ns)
        ≤ (∑ a ∈ transBox810 Ns p, mu1_810 δ A' a p)
          / ((transBox810 Ns p).card : ℝ)
      ∧ (1 - ε / 2) * density261 A' (box261 Ns)
        ≤ (∑ a ∈ transBox810 Ns p, mu2_810 δ A' a p)
          / ((transBox810 Ns p).card : ℝ)

/-- **Middle-slice alignment** (geometric input, tex 2616--2628):
`a+v+b-b' ∈ U_a` for `b,b' ∈ B` (floor check from
`v_i ≈ (1/2+δ/2)p_i`, `2m_i ≈ 2δp_i/3`, `U` lower edge `2δp_i`). -/
def AlignmentInput810 (δ : ℝ) (p : Fin r → ℕ) : Prop :=
  ∀ (a : Fin r → ℤ) (b b' : Fin r → ℤ),
    b ∈ cubeBox263 (m810 δ p) → b' ∈ cubeBox263 (m810 δ p) →
    a + v810 δ p + b - b' ∈ upperSubBox810 δ a p

/-! ## §7. Main theorem: Prop 8.10 modulo the §6 inputs -/

/-- Explicit `Cprog` (= Sub307 proof line 671). -/
noncomputable def Cp810 (ε : ℝ) : ℝ :=
  2 + Real.logb 2 (256 / ε ^ 2)

/-- Explicit `Csize` (= Sub307 proof line 672). -/
noncomputable def Cs810 (ε : ℝ) : ℝ :=
  3 + Real.logb 2 (24 / ε ^ 2) + Real.logb 2 (8 / ε)

/-- At `ε = 1/512`: `256 / ε² = 2²⁶`, so `Cp810 = 28`. -/
theorem Cp810_512 : Cp810 (1 / 512) = 28 := by
  unfold Cp810
  have h : (256 : ℝ) / ((1 / 512 : ℝ) ^ 2) = (2 : ℝ) ^ (26 : ℕ) := by norm_num
  rw [h, Real.logb_pow]
  norm_num [Real.logb_self_eq_one]

/-- At `ε = 1/512`: `Cs810 = 33 + logb 2 24`
(`24/ε² = 24·2¹⁸`, `8/ε = 2¹²`). -/
theorem Cs810_512 : Cs810 (1 / 512) = 33 + Real.logb 2 24 := by
  unfold Cs810
  have h1 : (24 : ℝ) / ((1 / 512 : ℝ) ^ 2) = 24 * (2 : ℝ) ^ (18 : ℕ) := by norm_num
  have h2 : (8 : ℝ) / (1 / 512 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
  rw [h1, h2, Real.logb_mul (by norm_num) (by positivity : (2 : ℝ) ^ (18 : ℕ) ≠ 0),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

set_option maxHeartbeats 3200000 in
/-- **Prop 8.10, explicit constants** (KM `obtaining-nice-config`), in
Sub294's exact outcome form `Prop810Outcome810`, for every
`ε ∈ (0, 1/10]` (hypotheses `hε0`, `hε1`) with `Cprog := Cp810 ε` and
`Csize := Cs810 ε` fixed *before* the instances `r, Ns, A` it is applied
to (no per-instance `∃ Cprog Csize` after `r, Ns, A`; `Cp810`/`Cs810` are
exactly the constants Sub307's proof sets at its lines 671-672), under
`2 ≤ r` (see header: the Sub294 form is false at `r = 1`), the
prime-supply input, the one-sided smoothing input, and the middle-slice
alignment input. -/
theorem prop810810_explicit271 {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr : 2 ≤ r) (hA : A ⊆ box261 Ns)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hprime : PrimeSupply810 (ε / (2 * (r : ℝ))) Ns)
    (hsmooth : ∀ p : Fin r → ℕ,
      (∀ i, ε / (2 * (r : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ ε / (2 * (r : ℝ)) * (Ns i : ℝ)) →
      SmoothingInput810 (ε / (2 * (r : ℝ))) ε Ns A p)
    (halign : ∀ p : Fin r → ℕ, AlignmentInput810 (ε / (2 * (r : ℝ))) p) :
    Prop810Outcome810 Ns A ε (Cp810 ε) (Cs810 ε) := by
  classical
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have hε2le : ε ^ 2 ≤ 1 := by
    have h := mul_le_mul hε1 hε1 hε0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith [h]
  have hlog24 : (0 : ℝ) ≤ Real.logb 2 (24 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le]))
  have hlog8 : (0 : ℝ) ≤ Real.logb 2 (8 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr (by linarith))
  have hlog256 : (0 : ℝ) ≤ Real.logb 2 (256 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le]))
  unfold Cp810 Cs810
  set Cp : ℝ := 2 + Real.logb 2 (256 / ε ^ 2) with hCpdef
  set Cs : ℝ := 3 + Real.logb 2 (24 / ε ^ 2) + Real.logb 2 (8 / ε) with hCsdef
  by_cases hAempty : A = ∅
  · subst hAempty
    unfold Prop810Outcome810
    left
    simp [density261]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    -- abbreviations and basic bounds
    set δ : ℝ := ε / (2 * (r : ℝ)) with hδdef
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hδpos : 0 < δ := by
      rw [hδdef]
      positivity
    have hδle : δ ≤ 1 / 40 := by
      rw [hδdef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
      linarith [hε1, hr2]
    have hδhalf : δ / 2 = ε / (4 * (r : ℝ)) := by
      rw [hδdef]
      field_simp
      ring
    have hNpos : ∀ i, 0 < Ns i := by
      obtain ⟨a0, ha0⟩ := hAne
      have h := hA ha0
      rw [mem_box261] at h
      intro i
      have hi1 := (h i).1
      have hi2 := (h i).2
      omega
    obtain ⟨p, hpinj, hp⟩ := hprime
    have hpbound : ∀ i, δ * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ δ * (Ns i : ℝ) :=
      fun i => ⟨(hp i).2.2.1, (hp i).2.2.2⟩
    have hppos : ∀ i, 0 < (p i : ℝ) := by
      intro i
      exact_mod_cast (hp i).1.pos
    set Apr : Finset (Fin r → ℤ) := prune810 A ε with hAprdef
    set μ : ℝ := density261 A (box261 Ns) with hμdef
    set μ' : ℝ := density261 Apr (box261 Ns) with hμ'def
    have hboxposR : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
      rw [card_box261]
      exact_mod_cast Finset.prod_pos (fun i _ => hNpos i)
    have hμpos : 0 < μ := by
      rw [hμdef]
      unfold density261
      exact div_pos (by exact_mod_cast Finset.card_pos.mpr hAne) hboxposR
    have hμnn : 0 ≤ μ := hμpos.le
    have hμ'nn : 0 ≤ μ' := density261_nonneg _ _
    have hprune_card : (1 - ε / 4) * (A.card : ℝ) ≤ (Apr.card : ℝ) := by
      have h := prune_card_ge810 hε0 hAne
      rwa [← hAprdef] at h
    have hμ'ge : (1 - ε / 4) * μ ≤ μ' := by
      rw [hμdef, hμ'def]
      unfold density261
      rw [← mul_div_assoc]
      gcongr
    have hμ'pos : 0 < μ' := by
      have h1 : (0 : ℝ) < (1 - ε / 4) * μ :=
        mul_pos (by linarith) hμpos
      linarith [hμ'ge]
    -- factor `μ ≤ (1+ε)μ'` (used in both increment branches)
    have hfac1 : (1 : ℝ) ≤ (1 + ε) * (1 - ε / 4) :=
      le_trans (by linarith) (factor_increment810 hε0.le (by linarith))
    have hμleμ' : μ ≤ (1 + ε) * μ' := by
      calc μ = 1 * μ := (one_mul μ).symm
        _ ≤ ((1 + ε) * (1 - ε / 4)) * μ :=
            mul_le_mul_of_nonneg_right hfac1 hμnn
        _ = (1 + ε) * ((1 - ε / 4) * μ) := by ring
        _ ≤ (1 + ε) * μ' :=
            mul_le_mul_of_nonneg_left hμ'ge (by linarith)
    -- products
    have hboxNsR : ((box261 Ns).card : ℝ) = ∏ i, (Ns i : ℝ) := by
      rw [card_box261]
      push_cast
      rfl
    have hprodNspos : (0 : ℝ) < ∏ i, (Ns i : ℝ) :=
      Finset.prod_pos (fun i _ => by exact_mod_cast hNpos i)
    have hprod_p_ge : (δ / 2) ^ r * (∏ i, (Ns i : ℝ)) ≤ ∏ i, (p i : ℝ) := by
      have h1 : ∏ i, (δ * (Ns i : ℝ) / 2) ≤ ∏ i, (p i : ℝ) :=
        Finset.prod_le_prod₀
          (fun i _ => by positivity) (fun i _ => (hpbound i).1)
      have h2 : (∏ i, (δ * (Ns i : ℝ) / 2))
          = (δ / 2) ^ r * ∏ i, (Ns i : ℝ) := by
        have h3 : ∀ i : Fin r, δ * (Ns i : ℝ) / 2 = (δ / 2) * (Ns i : ℝ) :=
          fun i => by ring
        rw [Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rwa [h2] at h1
    have hAcard_eq : (A.card : ℝ) = μ * ∏ i, (Ns i : ℝ) := by
      rw [hμdef]
      unfold density261
      rw [hboxNsR, div_mul_cancel₀ _ (ne_of_gt hprodNspos)]
    have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    -- upper-portion lengths
    have hflp : ∀ i, (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) ≤ 2 * δ * (p i : ℝ) :=
      fun i => Nat.floor_le (by positivity)
    have hlo_le : ∀ i, lo810 δ p i ≤ p i + 1 := by
      intro i
      have hle2 : 2 * δ * (p i : ℝ) ≤ (p i : ℝ) := by
        calc 2 * δ * (p i : ℝ) ≤ 1 * (p i : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith [hδle]) (by positivity)
          _ = (p i : ℝ) := one_mul _
      have hle : (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) ≤ (p i : ℝ) :=
        le_trans (hflp i) hle2
      have hnat : ⌊2 * δ * (p i : ℝ)⌋₊ ≤ p i := by exact_mod_cast hle
      unfold lo810
      omega
    have hup_ge : ∀ i, (1 - 2 * δ) * (p i : ℝ)
        ≤ ((upLen810 δ p i : ℕ) : ℝ) := by
      intro i
      have hcast : ((upLen810 δ p i : ℕ) : ℝ)
          = (p i : ℝ) + 1 - (lo810 δ p i : ℝ) := by
        unfold upLen810
        rw [Nat.cast_sub (hlo_le i)]
        push_cast
        ring
      have hloR : ((lo810 δ p i : ℕ) : ℝ)
          = (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) + 1 := by
        unfold lo810
        push_cast
        ring
      rw [hcast, hloR]
      have h := hflp i
      linarith
    have hup_pos : ∀ i, 0 < upLen810 δ p i := by
      intro i
      have hpos : (0 : ℝ) < (1 - 2 * δ) * (p i : ℝ) :=
        mul_pos (by linarith [hδle]) (hppos i)
      have h : (0 : ℝ) < ((upLen810 δ p i : ℕ) : ℝ) :=
        lt_of_lt_of_le hpos (hup_ge i)
      exact_mod_cast h
    have hUcardR : ∀ a : Fin r → ℤ,
        ((upperSubBox810 δ a p).card : ℝ)
          = ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
      intro a
      rw [card_upperSubBox810]
      push_cast
      rfl
    have hPcardR : ∀ a : Fin r → ℤ,
        ((subBox810 a p).card : ℝ) = ∏ i, (p i : ℝ) := by
      intro a
      rw [card_subBox810]
      push_cast
      rfl
    have hprod_p_pos : (0 : ℝ) < ∏ i, (p i : ℝ) :=
      Finset.prod_pos (fun i _ => hppos i)
    have hUP_ratio_ge : (1 - ε) * (∏ i, (p i : ℝ))
        ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
      have h1 : ∏ i, ((1 - 2 * δ) * (p i : ℝ))
          ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) :=
        Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (by linarith [hδle]) (by positivity))
          (fun i _ => hup_ge i)
      have h2 : (∏ i, ((1 - 2 * δ) * (p i : ℝ)))
          = (1 - 2 * δ) ^ r * ∏ i, (p i : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hδr : (r : ℝ) * δ = ε / 2 := by
        rw [hδdef]
        field_simp
      have hbern : (1 : ℝ) - ε ≤ (1 - 2 * δ) ^ r := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -2 * δ by linarith) r
        have hbase : (1 : ℝ) + -2 * δ = 1 - 2 * δ := by ring
        rw [hbase] at h
        have h2δr : (2 : ℝ) * (r : ℝ) * δ = ε := by linarith [hδr]
        linarith [h, h2δr]
      calc (1 - ε) * (∏ i, (p i : ℝ))
          ≤ (1 - 2 * δ) ^ r * (∏ i, (p i : ℝ)) :=
            mul_le_mul_of_nonneg_right hbern hprod_p_pos.le
        _ = ∏ i, ((1 - 2 * δ) * (p i : ℝ)) := h2.symm
        _ ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := h1
    -- `r`-power constants for the outcome factors
    have hrpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := by
      intro x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrpow3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := by
      intro x
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrsize1 : (r : ℝ) ^ (-Cs) ≤ ε / (8 * (r : ℝ)) := by
      have ht : (1 : ℝ) ≤ 8 / ε := (one_le_div hε0).mpr (by linarith)
      have h1 := rpow_neg_le810 (t := 8 / ε) (k := 2) ht (by norm_num) hr2
      have hCs2 : 2 + Real.logb 2 (8 / ε) ≤ Cs := by
        rw [hCsdef]; linarith [hlog24]
      have h2 : (r : ℝ) ^ (-Cs)
          ≤ (r : ℝ) ^ (-(2 + Real.logb 2 (8 / ε))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [hCs2])
      have h3 : (1 : ℝ) / ((8 / ε) * (r : ℝ) ^ (2 : ℝ))
          ≤ ε / (8 * (r : ℝ)) := by
        rw [hrpow2]
        have heq : (1 : ℝ) / ((8 / ε) * (r : ℝ) ^ 2)
            = ε / (8 * (r : ℝ) ^ 2) := by
          field_simp
        rw [heq]
        exact div_le_div_of_nonneg_left hε0.le (by positivity)
          (by nlinarith [hr1, hr0])
      exact le_trans h2 (le_trans h1 h3)
    have hrsize2 : (r : ℝ) ^ (-Cs) ≤ ε ^ 2 / (24 * (r : ℝ) ^ 2) := by
      have ht : (1 : ℝ) ≤ 24 / ε ^ 2 :=
        (one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le])
      have h1 := rpow_neg_le810 (t := 24 / ε ^ 2) (k := 3) ht (by norm_num) hr2
      have hCs3 : 3 + Real.logb 2 (24 / ε ^ 2) ≤ Cs := by
        rw [hCsdef]; linarith [hlog8]
      have h2 : (r : ℝ) ^ (-Cs)
          ≤ (r : ℝ) ^ (-(3 + Real.logb 2 (24 / ε ^ 2))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [hCs3])
      have h3 : (1 : ℝ) / ((24 / ε ^ 2) * (r : ℝ) ^ (3 : ℝ))
          ≤ ε ^ 2 / (24 * (r : ℝ) ^ 2) := by
        rw [hrpow3]
        have heq : (1 : ℝ) / ((24 / ε ^ 2) * (r : ℝ) ^ 3)
            = ε ^ 2 / (24 * (r : ℝ) ^ 3) := by
          field_simp
        rw [heq]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hrr : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
          calc (r : ℝ) ^ 2 = (r : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (r : ℝ) ^ 2 * (r : ℝ) :=
                mul_le_mul_of_nonneg_left hr1 (by positivity)
            _ = (r : ℝ) ^ 3 := by ring
        nlinarith [hrr]
      exact le_trans h2 (le_trans h1 h3)
    have hrprog : (r : ℝ) ^ (-Cp) ≤ (ε / 64) * (ε / (4 * (r : ℝ))) := by
      have ht : (1 : ℝ) ≤ 256 / ε ^ 2 :=
        (one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le])
      have h1 := rpow_neg_le810 (t := 256 / ε ^ 2) (k := 2) ht (by norm_num) hr2
      have h3 : (1 : ℝ) / ((256 / ε ^ 2) * (r : ℝ) ^ (2 : ℝ))
          ≤ (ε / 64) * (ε / (4 * (r : ℝ))) := by
        rw [hrpow2]
        have heq : (1 : ℝ) / ((256 / ε ^ 2) * (r : ℝ) ^ 2)
            = ε ^ 2 / (256 * (r : ℝ) ^ 2) := by
          field_simp
        have heq2 : ε ^ 2 / (256 * (r : ℝ) ^ 2) ≤ ε ^ 2 / (256 * (r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [hr1, hr0])
        have heq3 : ε ^ 2 / (256 * (r : ℝ))
            = (ε / 64) * (ε / (4 * (r : ℝ))) := by
          field_simp
          ring
        rw [heq]
        exact le_trans heq2 (le_of_eq heq3)
      have hCp' : (r : ℝ) ^ (-Cp)
          ≤ (r : ℝ) ^ (-(2 + Real.logb 2 (256 / ε ^ 2))) := by
        rw [← hCpdef]
      exact le_trans hCp' (le_trans h1 h3)
    have hfacsize : ((r : ℝ) ^ (-Cs)) ^ r ≤ (1 / 2) * (ε / (4 * (r : ℝ))) ^ r := by
      have h1 : ((r : ℝ) ^ (-Cs)) ^ r ≤ (ε / (8 * (r : ℝ))) ^ r :=
        pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrsize1 r
      have h2 : (ε / (8 * (r : ℝ))) ^ r ≤ (1 / 2) * (ε / (4 * (r : ℝ))) ^ r := by
        have heq : ε / (8 * (r : ℝ)) = (1 / 2) * (ε / (4 * (r : ℝ))) := by
          field_simp
          ring
        rw [heq, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_self810 (by norm_num) (by norm_num) (by omega))
          (by positivity)
      exact le_trans h1 h2
    -- smoothing averages and the dichotomy
    obtain ⟨hsm1, hsm2⟩ := hsmooth p hpbound Apr (prune810_subset810 A ε)
    rw [← hμ'def] at hsm1 hsm2
    have hTne : (transBox810 Ns p).Nonempty := by
      refine ⟨0, ?_⟩
      unfold transBox810
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      simp
    obtain hdich := dichotomy810 (transBox810 Ns p) hTne
      (fun a => mu1_810 δ Apr a p) (fun a => mu2_810 δ Apr a p) μ' ε
      hμ'pos hsm1 hsm2
    rcases hdich with ⟨a, _haT, hinc⟩ | ⟨a, _haT, hmu1le, hmu2le, hmu1ge, hmu2ge⟩
    · -- increment cases
      rcases hinc with hinc1 | hinc2
      · -- μ₁'' increment onto U_a, box = upLen810
        have hUpos : (0 : ℝ) < ((upperSubBox810 δ a p).card : ℝ) := by
          rw [hUcardR]
          exact Finset.prod_pos (fun i _ => by exact_mod_cast hup_pos i)
        have hmu1nn : 0 ≤ mu1_810 δ Apr a p := by
          have h := mul_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith) hμ'nn
          linarith [hinc1]
        have hcard_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
            = mu1_810 δ Apr a p * ((upperSubBox810 δ a p).card : ℝ) := by
          unfold mu1_810 density261
          rw [div_mul_cancel₀ _ (ne_of_gt hUpos)]
        have hdens_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
              / ((box261 (upLen810 δ p)).card : ℝ)
            = mu1_810 δ Apr a p := by
          have hboxup : ((box261 (upLen810 δ p)).card : ℝ)
              = ((upperSubBox810 δ a p).card : ℝ) := by
            rw [card_box261, hUcardR]
            push_cast
            rfl
          rw [hboxup, hcard_eq]
          exact mul_div_cancel_right₀ _ (ne_of_gt hUpos)
        have hsize : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
            ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
          rw [rpow_neg_mul_eq_pow810]
          have step1 : μ * ((1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ)) ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
            rw [hcard_eq, hUcardR]
            have hc1 : μ ≤ mu1_810 δ Apr a p := le_trans hμleμ' hinc1
            have hc2 : (1 - ε) * (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
              have hge : (1 - ε) * (∏ i, (p i : ℝ))
                  ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := hUP_ratio_ge
              have hpge : (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                  ≤ ∏ i, (p i : ℝ) := by
                rw [← hδhalf]
                exact hprod_p_ge
              calc (1 - ε) * (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                  = (1 - ε) * ((ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)) := by ring
                _ ≤ (1 - ε) * ∏ i, (p i : ℝ) :=
                    mul_le_mul_of_nonneg_left hpge (by linarith)
                _ ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := hge
            have hc2nn : (0 : ℝ) ≤ (1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ) :=
              mul_nonneg (mul_nonneg (by linarith) (by positivity))
                (Finset.prod_nonneg fun i _ => by positivity)
            exact mul_le_mul hc1 hc2 hc2nn hmu1nn
          have step2 : ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
              ≤ μ * ((1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                  * ∏ i, (Ns i : ℝ)) := by
            rw [hAcard_eq]
            have hfac : ((r : ℝ) ^ (-Cs)) ^ r
                ≤ (1 - ε) * (ε / (4 * (r : ℝ))) ^ r := by
              have h := hfacsize
              have h12 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
              calc ((r : ℝ) ^ (-Cs)) ^ r
                  ≤ (1 / 2) * (ε / (4 * (r : ℝ))) ^ r := h
                _ ≤ (1 - ε) * (ε / (4 * (r : ℝ))) ^ r :=
                    mul_le_mul_of_nonneg_right h12 (by positivity)
            calc ((r : ℝ) ^ (-Cs)) ^ r * (μ * ∏ i, (Ns i : ℝ))
                = μ * (((r : ℝ) ^ (-Cs)) ^ r * ∏ i, (Ns i : ℝ)) := by ring
              _ ≤ μ * ((1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                    * ∏ i, (Ns i : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hfac hprodNspos.le) hμnn
          exact le_trans step2 step1
        have hdens_inc : (1 + ε / 2) * μ
            ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
              / ((box261 (upLen810 δ p)).card : ℝ) := by
          rw [hdens_eq]
          calc (1 + ε / 2) * μ ≤ (1 + ε) * ((1 - ε / 4) * μ) := by
                have h := mul_le_mul_of_nonneg_right
                  (factor_increment810 hε0.le (by linarith)) hμnn
                have heq : ((1 + ε) * (1 - ε / 4)) * μ
                    = (1 + ε) * ((1 - ε / 4) * μ) := by ring
                rwa [heq] at h
            _ ≤ (1 + ε) * μ' :=
                mul_le_mul_of_nonneg_left hμ'ge (by linarith)
            _ ≤ mu1_810 δ Apr a p := hinc1
        unfold Prop810Outcome810
        refine Or.inr ⟨r, upLen810 δ p, Apr ∩ upperSubBox810 δ a p,
          fun x => x - (a + shift810 δ p), ?_, ?_, ?_, le_refl r, hsize,
          Or.inr ?_⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxU
          have hxy : x - (a + shift810 δ p) = y := by
            rw [← hyx]
            exact add_sub_cancel_left _ _
          show x - (a + shift810 δ p) ∈ box261 (upLen810 δ p)
          rw [hxy]
          exact hy
        · exact freiman2_sub_const810 _
        · rw [← hμdef]
          exact hdens_inc
      · -- μ₂'' increment onto a translate of B, box = 2m810+1
        have hBmne : (cubeBox263 (m810 δ p)).Nonempty := by
          refine ⟨0, ?_⟩
          rw [mem_cubeBox263]
          intro i
          simp
        have hBmcardpos : (0 : ℝ) < ((cubeBox263 (m810 δ p)).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hBmne
        set g : (Fin r → ℤ) → ℝ := fun b' =>
          ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
            * ∑ b ∈ cubeBox263 (m810 δ p),
                (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) with hgdef
        have hmu2eq : mu2_810 δ Apr a p
            = (∑ b' ∈ cubeBox263 (m810 δ p), g b')
              / ((cubeBox263 (m810 δ p)).card : ℝ) := by
          have hsumg : (∑ b' ∈ cubeBox263 (m810 δ p), g b')
              = ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                * ∑ b ∈ cubeBox263 (m810 δ p), ∑ b' ∈ cubeBox263 (m810 δ p),
                    (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
            rw [hgdef]
            simp only []
            rw [← Finset.mul_sum, Finset.sum_comm]
          rw [hsumg]
          unfold mu2_810
          rw [div_eq_inv_mul]
          ring
        obtain ⟨b', hb', hgle⟩ := exists_ge_avg810 _ hBmne g
        rw [← hmu2eq] at hgle
        set c0 : Fin r → ℤ := a + v810 δ p - b' with hc0def
        set Sbox : Finset (Fin r → ℤ) :=
          (cubeBox263 (m810 δ p)).image (fun b => c0 + b) with hSdef
        have hScard : (Sbox.card : ℝ) = ((cubeBox263 (m810 δ p)).card : ℝ) := by
          rw [hSdef, Finset.card_image_of_injective _ (add_right_injective c0)]
        have hBcard : ((cubeBox263 (m810 δ p)).card : ℝ)
            = ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) := by
          rw [card_cubeBox810]
          push_cast
          rfl
        have hApre_eq : Apr ∩ Sbox
            = ((cubeBox263 (m810 δ p)).filter
                (fun b => a + v810 δ p + b - b' ∈ Apr)).image
                (fun b => c0 + b) := by
          ext x
          simp only [hSdef, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          have hcb : ∀ b : Fin r → ℤ, c0 + b = a + v810 δ p + b - b' := by
            intro b
            rw [hc0def]
            abel
          constructor
          · rintro ⟨hxApr, b, hb, hbx⟩
            refine ⟨b, ⟨hb, ?_⟩, hbx⟩
            rw [← hcb b, hbx]
            exact hxApr
          · rintro ⟨b, ⟨hb, hbApr⟩, hbx⟩
            refine ⟨?_, b, hb, hbx⟩
            rw [← hbx, hcb b]
            exact hbApr
        have hAprecard : ((Apr ∩ Sbox).card : ℝ)
            = g b' * ((cubeBox263 (m810 δ p)).card : ℝ) := by
          have h1 : ((Apr ∩ Sbox).card : ℝ)
              = ((cubeBox263 (m810 δ p)).filter
                  (fun b => a + v810 δ p + b - b' ∈ Apr)).card := by
            rw [hApre_eq, Finset.card_image_of_injective _
              (add_right_injective c0)]
          rw [h1]
          have h2 : g b' * ((cubeBox263 (m810 δ p)).card : ℝ)
              = ∑ b ∈ cubeBox263 (m810 δ p),
                  (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
            rw [hgdef]
            simp only []
            have hcne : ((cubeBox263 (m810 δ p)).card : ℝ) ≠ 0 :=
              ne_of_gt hBmcardpos
            rw [mul_comm (((cubeBox263 (m810 δ p)).card : ℝ)⁻¹ * _)
              ((cubeBox263 (m810 δ p)).card : ℝ), ← mul_assoc,
              mul_inv_cancel₀ hcne, one_mul]
          rw [h2, Finset.sum_boole]
        have hmu2nn : 0 ≤ mu2_810 δ Apr a p := by
          have h := mul_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith) hμ'nn
          linarith [hinc2]
        have hdens_eq : ((Apr ∩ Sbox).card : ℝ)
              / ((box261 (fun i => 2 * m810 δ p i + 1)).card : ℝ) = g b' := by
          have hbox : ((box261 (fun i => 2 * m810 δ p i + 1)).card : ℝ)
              = ((cubeBox263 (m810 δ p)).card : ℝ) := by
            rw [card_box261, hBcard]
            push_cast
            rfl
          rw [hbox, hAprecard]
          exact mul_div_cancel_right₀ _ (ne_of_gt hBmcardpos)
        have hdens_inc : (1 + ε / 2) * μ
            ≤ ((Apr ∩ Sbox).card : ℝ)
              / ((box261 (fun i => 2 * m810 δ p i + 1)).card : ℝ) := by
          rw [hdens_eq]
          calc (1 + ε / 2) * μ ≤ (1 + ε) * ((1 - ε / 4) * μ) := by
                have h := mul_le_mul_of_nonneg_right
                  (factor_increment810 hε0.le (by linarith)) hμnn
                have heq : ((1 + ε) * (1 - ε / 4)) * μ
                    = (1 + ε) * ((1 - ε / 4) * μ) := by ring
                rwa [heq] at h
            _ ≤ (1 + ε) * μ' :=
                mul_le_mul_of_nonneg_left hμ'ge (by linarith)
            _ ≤ mu2_810 δ Apr a p := hinc2
            _ ≤ g b' := hgle
        have hmlow : ∀ i, δ * (p i : ℝ) / 3
            ≤ ((2 * m810 δ p i + 1 : ℕ) : ℝ) := by
          intro i
          have hcast : ((2 * m810 δ p i + 1 : ℕ) : ℝ)
              = 2 * (⌊δ * (p i : ℝ) / 3⌋₊ : ℝ) + 1 := by
            unfold m810
            push_cast
            ring
          rw [hcast]
          have hxnn : (0 : ℝ) ≤ δ * (p i : ℝ) / 3 := by positivity
          have hf1 := Nat.floor_le hxnn
          have hf2 := Nat.lt_floor_add_one (δ * (p i : ℝ) / 3)
          by_cases hx1 : δ * (p i : ℝ) / 3 ≤ 1
          · have hnn : (0 : ℝ) ≤ (⌊δ * (p i : ℝ) / 3⌋₊ : ℝ) := by positivity
            linarith
          · linarith
        have hsize : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
            ≤ ((Apr ∩ Sbox).card : ℝ) := by
          rw [rpow_neg_mul_eq_pow810, hAprecard]
          have hprod1 : ∏ i, (δ * (p i : ℝ) / 3)
              ≤ ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hmlow i)
          have hprod2 : (∏ i, (δ * (p i : ℝ) / 3))
              = (δ / 3) ^ r * ∏ i, (p i : ℝ) := by
            have h3 : ∀ i : Fin r, δ * (p i : ℝ) / 3 = (δ / 3) * (p i : ℝ) :=
              fun i => by ring
            rw [Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hgnn : (0 : ℝ) ≤ g b' := le_trans hmu2nn hgle
          have hstep : μ * ((δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ))
              ≤ g b' * ((cubeBox263 (m810 δ p)).card : ℝ) := by
            rw [hBcard]
            have hgle' : (1 + ε) * μ' ≤ g b' := le_trans hinc2 hgle
            have hc1 : μ ≤ g b' := le_trans hμleμ' hgle'
            have hc2 : (δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ)
                ≤ ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) := by
              have heq : (δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ)
                  = ((δ / 3) * (δ / 2)) ^ r * ∏ i, (Ns i : ℝ) := by ring_nf
              rw [heq, mul_pow]
              calc ((δ / 3) ^ r * (δ / 2) ^ r) * ∏ i, (Ns i : ℝ)
                  = (δ / 3) ^ r * ((δ / 2) ^ r * ∏ i, (Ns i : ℝ)) := by ring
                _ ≤ (δ / 3) ^ r * ∏ i, (p i : ℝ) :=
                    mul_le_mul_of_nonneg_left hprod_p_ge (by positivity)
                _ = ∏ i, (δ * (p i : ℝ) / 3) := hprod2.symm
                _ ≤ ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) := hprod1
            exact mul_le_mul hc1 hc2 (by positivity) hgnn
          have hδ6 : δ ^ 2 / 6 = ε ^ 2 / (24 * (r : ℝ) ^ 2) := by
            rw [hδdef]
            field_simp
            ring
          calc ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
              = μ * (((r : ℝ) ^ (-Cs)) ^ r * ∏ i, (Ns i : ℝ)) := by
                rw [hAcard_eq]; ring
            _ ≤ μ * ((ε ^ 2 / (24 * (r : ℝ) ^ 2)) ^ r * ∏ i, (Ns i : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrsize2 r)
                    hprodNspos.le) hμnn
            _ = μ * ((δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ)) := by rw [← hδ6]
            _ ≤ g b' * ((cubeBox263 (m810 δ p)).card : ℝ) := hstep
        unfold Prop810Outcome810
        refine Or.inr ⟨r, fun i => 2 * m810 δ p i + 1, Apr ∩ Sbox,
          fun x => x + (-c0 + (fun i => ((m810 δ p i : ℤ) + 1))), ?_, ?_, ?_,
          le_refl r, hsize, Or.inr ?_⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxS : x ∈ Sbox := (Finset.mem_inter.mp hx).2
          rw [hSdef] at hxS
          obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hxS
          show x + (-c0 + (fun i => ((m810 δ p i : ℤ) + 1))) ∈ _
          rw [mem_box261]
          intro i
          have hbi := (mem_cubeBox263.mp hb) i
          have hxi : x i = c0 i + b i := by
            have h := congrFun hbx i
            simpa only [Pi.add_apply] using h.symm
          have hφi : (x + (-c0 + (fun i => ((m810 δ p i : ℤ) + 1)))) i
              = b i + (m810 δ p i : ℤ) + 1 := by
            simp only [Pi.add_apply, Pi.neg_apply]
            rw [hxi]
            ring
          have hcast : (((2 * m810 δ p i + 1 : ℕ)) : ℤ)
              = 2 * (m810 δ p i : ℤ) + 1 := by
            push_cast
            ring
          rw [hφi, hcast]
          constructor <;> omega
        · exact freiman2_add_const810 _
        · rw [← hμdef]
          exact hdens_inc
    · -- dichotomy right case: nice configuration or many progressions
      have hUpos : (0 : ℝ) < ((upperSubBox810 δ a p).card : ℝ) := by
        rw [hUcardR]
        exact Finset.prod_pos (fun i _ => by exact_mod_cast hup_pos i)
      have hPpos : (0 : ℝ) < ((subBox810 a p).card : ℝ) := by
        rw [hPcardR]
        exact hprod_p_pos
      have hdens_ratio := dens_eq810 (A' := Apr) (a := a) (p := p) hUpos hPpos
      have hratio_ge : (1 - ε)
          ≤ ((upperSubBox810 δ a p).card : ℝ) / ((subBox810 a p).card : ℝ) := by
        rw [le_div_iff₀ hPpos, hUcardR, hPcardR]
        exact hUP_ratio_ge
      have hupcast : ∀ i, ((upLen810 δ p i : ℕ) : ℝ)
          = (p i : ℝ) + 1 - (lo810 δ p i : ℝ) := by
        intro i
        unfold upLen810
        rw [Nat.cast_sub (hlo_le i)]
        push_cast
        ring
      have hratio_le : ((upperSubBox810 δ a p).card : ℝ)
          / ((subBox810 a p).card : ℝ) ≤ 1 := by
        rw [div_le_one hPpos, hUcardR, hPcardR]
        apply Finset.prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        rw [hupcast i]
        have hlo1 : (1 : ℝ) ≤ ((lo810 δ p i : ℕ) : ℝ) := by
          unfold lo810
          have hnn : (0 : ℝ) ≤ (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) := by positivity
          push_cast
          linarith
        linarith
      have hmu1nn : 0 ≤ mu1_810 δ Apr a p := by
        have h := mul_pos (show (0 : ℝ) < 1 - 2 * ε by linarith) hμ'pos
        linarith [hmu1ge]
      have hdens_ge : (1 - ε) * mu1_810 δ Apr a p ≤ dens_810 δ Apr a p := by
        rw [hdens_ratio]
        exact mul_le_mul_of_nonneg_right hratio_ge hmu1nn
      have hdens_le : dens_810 δ Apr a p ≤ mu1_810 δ Apr a p := by
        rw [hdens_ratio]
        calc ((upperSubBox810 δ a p).card : ℝ)
              / ((subBox810 a p).card : ℝ) * mu1_810 δ Apr a p
            ≤ 1 * mu1_810 δ Apr a p :=
              mul_le_mul_of_nonneg_right hratio_le hmu1nn
          _ = mu1_810 δ Apr a p := one_mul _
      have hμdens_ge : (1 - 5 * ε) * μ ≤ dens_810 δ Apr a p := by
        calc (1 - 5 * ε) * μ
            ≤ (1 - ε) * (1 - 2 * ε) * (1 - ε / 4) * μ :=
              mul_le_mul_of_nonneg_right (factor_nice810 hε0.le hε1) hμnn
          _ = ((1 - ε) * (1 - 2 * ε)) * ((1 - ε / 4) * μ) := by ring
          _ ≤ ((1 - ε) * (1 - 2 * ε)) * μ' :=
              mul_le_mul_of_nonneg_left hμ'ge
                (mul_nonneg (by linarith) (by linarith))
          _ = (1 - ε) * ((1 - 2 * ε) * μ') := by ring
          _ ≤ (1 - ε) * mu1_810 δ Apr a p :=
              mul_le_mul_of_nonneg_left hmu1ge (by linarith)
          _ ≤ dens_810 δ Apr a p := hdens_ge
      have hcardApre_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
          = dens_810 δ Apr a p * ((subBox810 a p).card : ℝ) := by
        unfold dens_810 density261
        rw [div_mul_cancel₀ _ (ne_of_gt hPpos)]
      have hApre_size : (1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ)
          ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
        rw [hcardApre_eq, hPcardR]
        have hd1 : (1 / 2) * μ ≤ dens_810 δ Apr a p :=
          le_trans (mul_le_mul_of_nonneg_right
            (show (1 / 2 : ℝ) ≤ 1 - 5 * ε by linarith) hμnn) hμdens_ge
        have hpge : (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
            ≤ ∏ i, (p i : ℝ) := by
          rw [← hδhalf]
          exact hprod_p_ge
        have hdnn : (0 : ℝ) ≤ dens_810 δ Apr a p :=
          le_trans (mul_nonneg (by linarith) hmu1nn) hdens_ge
        calc (1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ)
            = ((1 / 2) * μ) * ((ε / (4 * (r : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ)) := by
              rw [hAcard_eq]; ring
          _ ≤ dens_810 δ Apr a p * ∏ i, (p i : ℝ) :=
              mul_le_mul hd1 hpge (by positivity) hdnn
      have hsize_out : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
          ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
        rw [rpow_neg_mul_eq_pow810]
        calc ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
            ≤ ((1 / 2) * (ε / (4 * (r : ℝ))) ^ r) * (A.card : ℝ) :=
              mul_le_mul_of_nonneg_right hfacsize hAcardnn
          _ = (1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ) := by ring
          _ ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := hApre_size
      have himage_card :
          ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)).card
            = (Apr ∩ upperSubBox810 δ a p).card :=
        Finset.card_image_of_injective _
          (fun x y h => by linear_combination h)
      have hdens_image : density261
            ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)) (box261 p)
          = dens_810 δ Apr a p := by
        unfold dens_810 density261
        rw [himage_card, card_box261, card_subBox810]
      by_cases hnice4 : ∀ w ∈ (Apr ∩ upperSubBox810 δ a p).image
            (fun x => x - a),
          (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
            (w + w) : ℝ)
            ≤ (density261 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                (box261 p) / 4)
              * (((Apr ∩ upperSubBox810 δ a p).image
                  (fun x => x - a)).card : ℝ)
      · -- nice branch: verify IsNice810 (1)--(4)
        have hnice : IsNice810 (ε / (2 * (r : ℝ))) p
            ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)) := by
          unfold IsNice810
          refine ⟨?_, hpinj, ?_, ?_, ?_, hnice4⟩
          · intro i
            exact ⟨(hp i).1, (hp i).2.1⟩
          · intro w hw
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
            have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
            have hxP := upper_subset_subBox810 hlo_le a hxU
            unfold subBox810 at hxP
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxP
            have hxy : x - a = y := by linear_combination -hyx
            show x - a ∈ box261 p
            rw [hxy]
            exact hy
          · intro w hw i
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
            have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
            rw [mem_upper_iff810 hlo_le] at hxU
            have h1 := (hxU i).1
            have h2 : (2 * δ * (p i : ℝ)) ≤ ((lo810 δ p i : ℕ) : ℝ) := by
              have hlt := Nat.lt_floor_add_one (2 * δ * (p i : ℝ))
              have hloR : ((lo810 δ p i : ℕ) : ℝ)
                  = (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) + 1 := by
                unfold lo810
                push_cast
                ring
              rw [hloR]
              linarith
            have hcast : ((lo810 δ p i : ℕ) : ℝ)
                ≤ (((x - a) i : ℤ) : ℝ) := by
              have h1' : ((lo810 δ p i : ℕ) : ℝ) ≤ ((x i - a i : ℤ) : ℝ) := by
                exact_mod_cast h1
              simpa only [Pi.sub_apply] using h1'
            rw [← hδdef]
            linarith [h2, hcast]
          · show density261 ((Apr ∩ upperSubBox810 δ a p).image
                  (fun x => x - a)) (box261 p) / 2
                ≤ ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ∑ b ∈ cubeBox263 (m810 δ p),
                      ∑ b' ∈ cubeBox263 (m810 δ p),
                        (if v810 δ p + b - b'
                          ∈ (Apr ∩ upperSubBox810 δ a p).image
                            (fun x => x - a) then (1 : ℝ) else 0)
            have hsum_eq : (∑ b ∈ cubeBox263 (m810 δ p),
                  ∑ b' ∈ cubeBox263 (m810 δ p),
                    (if v810 δ p + b - b'
                      ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)
                      then (1 : ℝ) else 0))
                = ∑ b ∈ cubeBox263 (m810 δ p),
                    ∑ b' ∈ cubeBox263 (m810 δ p),
                      (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro b' hb'
              have hiff : (v810 δ p + b - b'
                    ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                  ↔ (a + v810 δ p + b - b' ∈ Apr) := by
                constructor
                · intro hw
                  obtain ⟨x, hx, hxx⟩ := Finset.mem_image.mp hw
                  have hxeq : x = a + v810 δ p + b - b' := by
                    linear_combination hxx
                  rw [hxeq] at hx
                  exact (Finset.mem_inter.mp hx).1
                · intro hw
                  refine Finset.mem_image.mpr ⟨a + v810 δ p + b - b',
                    Finset.mem_inter.mpr ⟨hw, halign p a b b' hb hb'⟩, ?_⟩
                  abel
              by_cases hmem : v810 δ p + b - b'
                  ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)
              · rw [if_pos hmem, if_pos (hiff.mp hmem)]
              · rw [if_neg hmem, if_neg (fun h => hmem (hiff.mpr h))]
            have hmu2form : mu2_810 δ Apr a p
                = ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ∑ b ∈ cubeBox263 (m810 δ p),
                      ∑ b' ∈ cubeBox263 (m810 δ p),
                        (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) :=
              rfl
            rw [hdens_image, hsum_eq, ← hmu2form]
            have hd1 : dens_810 δ Apr a p ≤ (1 + ε) * μ' :=
              le_trans hdens_le hmu1le
            have hd2 : ((1 + ε) / 2) * μ' ≤ (1 - 2 * ε) * μ' :=
              mul_le_mul_of_nonneg_right (by linarith [hε1]) hμ'nn
            linarith [hd1, hd2, hmu2ge]
        unfold Prop810Outcome810
        refine Or.inr ⟨r, p, Apr ∩ upperSubBox810 δ a p, fun x => x - a,
          ?_, ?_, ?_, le_refl r, hsize_out, Or.inl ⟨?_, hnice⟩⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
          have hxP := upper_subset_subBox810 hlo_le a hxU
          unfold subBox810 at hxP
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxP
          have hxy : x - a = y := by linear_combination -hyx
          show x - a ∈ box261 p
          rw [hxy]
          exact hy
        · exact freiman2_sub_const810 _
        · rw [← hμdef]
          have hdens_out : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
                / ((box261 p).card : ℝ) = dens_810 δ Apr a p := by
            unfold dens_810 density261
            rw [card_box261, card_subBox810]
          rw [hdens_out]
          exact hμdens_ge
      · -- many progressions: niceness (4) fails
        push_neg at hnice4
        obtain ⟨w, hw, hlt⟩ := hnice4
        obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
        have hzApr : z ∈ Apr := (Finset.mem_inter.mp hz).1
        have hRimg : rPlus262 ((Apr ∩ upperSubBox810 δ a p).image
              (fun x => x - a)) (w + w)
            = rPlus262 (Apr ∩ upperSubBox810 δ a p) (z + z) := by
          have hφeq : (fun x : Fin r → ℤ => x - a) = (fun x => x + (-a)) := by
            funext x i
            simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
          have hz2 : z - a = z + (-a) := by
            funext i
            simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
          rw [← hzw, hφeq, hz2]
          exact rPlus_image_add_const810 (Apr ∩ upperSubBox810 δ a p) (-a) z
        have hRle : (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image
              (fun x => x - a)) (w + w) : ℝ) ≤ (4 / ε) * avgR810 A := by
          calc (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                (w + w) : ℝ)
              = (rPlus262 (Apr ∩ upperSubBox810 δ a p) (z + z) : ℝ) := by
                rw [hRimg]
            _ ≤ (rPlus262 Apr (z + z) : ℝ) := by
                exact_mod_cast rPlus_mono810 Finset.inter_subset_left _
            _ ≤ (rPlus262 A (z + z) : ℝ) := by
                exact_mod_cast rPlus_mono810 (prune810_subset810 A ε) _
            _ ≤ (4 / ε) * avgR810 A := prune_spec810 hzApr
        have hlt' : (dens_810 δ Apr a p / 4)
              * (((Apr ∩ upperSubBox810 δ a p).card : ℝ))
            < (4 / ε) * avgR810 A := by
          have h1 := lt_of_lt_of_le hlt hRle
          rwa [hdens_image, himage_card] at h1
        have hSumge : (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
              * (((Apr ∩ upperSubBox810 δ a p).card : ℝ))
            ≤ ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := by
          have hAposR : (0 : ℝ) < (A.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hAne
          have h1 := mul_lt_mul_of_pos_right hlt' hAposR
          have h2 := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < ε / 4 by linarith)
          have hRHS : ((4 / ε) * avgR810 A) * (A.card : ℝ) * (ε / 4)
              = ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := by
            rw [sum_rPlus_eq_avg810 hAne]
            field_simp
          have hLHS : ((dens_810 δ Apr a p / 4)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)))
                * (A.card : ℝ) * (ε / 4)
              = (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by ring
          rw [hRHS, hLHS] at h2
          exact le_of_lt h2
        have hSumge2 : (r : ℝ) ^ (-(Cp * (r : ℝ))) * μ * (A.card : ℝ) ^ 2
            ≤ (midCount261 A : ℝ) := by
          rw [midCount_eq_sum_rPlus810, rpow_neg_mul_eq_pow810]
          have hd1 : μ / 2 ≤ dens_810 δ Apr a p := by
            have h := mul_le_mul_of_nonneg_right
              (show (1 / 2 : ℝ) ≤ 1 - 5 * ε by linarith) hμnn
            have h2 : (1 / 2) * μ ≤ dens_810 δ Apr a p :=
              le_trans h hμdens_ge
            linarith
          have hstep1 : ((r : ℝ) ^ (-Cp)) ^ r
              ≤ (ε / 64) * (ε / (4 * (r : ℝ))) ^ r := by
            calc ((r : ℝ) ^ (-Cp)) ^ r
                ≤ ((ε / 64) * (ε / (4 * (r : ℝ)))) ^ r :=
                  pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrprog r
              _ = (ε / 64) ^ r * (ε / (4 * (r : ℝ))) ^ r := mul_pow _ _ _
              _ ≤ (ε / 64) * (ε / (4 * (r : ℝ))) ^ r :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_self810 (by linarith) (by linarith [hε1]) (by omega))
                    (by positivity)
          have hdn : (0 : ℝ) ≤ dens_810 δ Apr a p :=
            le_trans (mul_nonneg (by linarith) hmu1nn) hdens_ge
          have hstep2 : (ε / 64) * (ε / (4 * (r : ℝ))) ^ r * μ
                * (A.card : ℝ) ^ 2
              ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by
            have hprod : (ε / 16) * (μ / 2) * (A.card : ℝ)
                  * ((1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ))
                ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                  * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by
              apply mul_le_mul _ hApre_size _ _
              · have h := mul_le_mul_of_nonneg_left hd1
                  (show (0 : ℝ) ≤ ε / 16 by linarith)
                exact mul_le_mul_of_nonneg_right h hAcardnn
              · positivity
              · exact mul_nonneg (mul_nonneg (by linarith) hdn) hAcardnn
            have heq : (ε / 16) * (μ / 2) * (A.card : ℝ)
                  * ((1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ))
                = (ε / 64) * (ε / (4 * (r : ℝ))) ^ r * μ
                  * (A.card : ℝ) ^ 2 := by ring
            rwa [heq] at hprod
          calc ((r : ℝ) ^ (-Cp)) ^ r * μ * (A.card : ℝ) ^ 2
              = (((r : ℝ) ^ (-Cp)) ^ r) * (μ * (A.card : ℝ) ^ 2) := by ring
            _ ≤ ((ε / 64) * (ε / (4 * (r : ℝ))) ^ r) * (μ * (A.card : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hstep1
                  (mul_nonneg hμnn (by positivity))
            _ = (ε / 64) * (ε / (4 * (r : ℝ))) ^ r * μ * (A.card : ℝ) ^ 2 := by
                ring
            _ ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                  * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := hstep2
            _ ≤ ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := hSumge
        unfold Prop810Outcome810
        refine Or.inl ?_
        rw [← hμdef]
        exact hSumge2

/-- **Prop 8.10, explicit constants at `ε = 1/512`**: outcome with
`Cprog = Cp810 (1/512) = 28` and `Csize = Cs810 (1/512) = 33 + logb 2 24`
(`Cp810_512`, `Cs810_512`), for every instance `r, Ns, A` under the same
hypotheses as `prop810810_explicit271`. -/
theorem prop810810_explicit271_at512 {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr : 2 ≤ r) (hA : A ⊆ box261 Ns)
    (hprime : PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns)
    (hsmooth : ∀ p : Fin r → ℕ,
      (∀ i, (1 / 512) / (2 * (r : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ (1 / 512) / (2 * (r : ℝ)) * (Ns i : ℝ)) →
      SmoothingInput810 ((1 / 512) / (2 * (r : ℝ))) (1 / 512) Ns A p)
    (halign : ∀ p : Fin r → ℕ,
      AlignmentInput810 ((1 / 512) / (2 * (r : ℝ))) p) :
    Prop810Outcome810 Ns A (1 / 512) 28 (33 + Real.logb 2 24) := by
  have h := prop810810_explicit271 hr hA (ε := (1 / 512 : ℝ))
    (by norm_num) (by norm_num) hprime hsmooth halign
  rwa [Cp810_512, Cs810_512] at h

end Erdos787Analytic.Sub328Prop810Exp

#print axioms Erdos787Analytic.Sub328Prop810Exp.prop810810_explicit271
#print axioms Erdos787Analytic.Sub328Prop810Exp.prop810810_explicit271_at512
#print axioms Erdos787Analytic.Sub328Prop810Exp.Cp810_512
#print axioms Erdos787Analytic.Sub328Prop810Exp.Cs810_512
#print axioms Erdos787Analytic.Sub328Prop810Exp.prune_card_ge810
#print axioms Erdos787Analytic.Sub328Prop810Exp.dichotomy810
#print axioms Erdos787Analytic.Sub328Prop810Exp.midCount_eq_sum_rPlus810

