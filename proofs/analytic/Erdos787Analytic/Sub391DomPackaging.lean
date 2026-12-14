import Erdos787Analytic.Sub381DomConv
import Erdos787Analytic.Sub380Packaging

/-!
# Sub285: `DomPackaging283` discharge (scratch only)

Scratch: `C:\Temp\opencode\sub285_dompack.lean`, report
`C:\Temp\opencode\sub285_dompack.md`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub285_dompack.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub391DomPackaging`.

## Verbatim targets read

`DomPackaging283` (Sub381DomConv.lean lines 248-260):

```
def DomPackaging283 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        DissociatedSet D' →
        (∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) →
        ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        Erdos787Analytic.Sub376RothDichotomy.Packaging281
          (A := A) D' ρ' x
```

`Packaging281` (Sub376RothDichotomy.lean lines 244-252): `∃ tt A',
A' ⊆ box261 tt ∧ |A'| = |translateBack272 (A.image (castP276 p))
(bohrSet D' ρ') x| ∧ |box261 tt| = |bohrSet D' ρ'| ∧
midCount261 A' ≤ midCount261 A` (sharp, factor `1`).

`StepProps270` midCount clause (Sub361Capstone6.lean lines 228-235,
identical copy Sub385Capstone10.lean lines 285-292): the fifth and
last conjunct is exactly

```
((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)
```

— sharp `≤`, **no loss factor**, no density/size hypothesis.  In
Sub385 `seqCfg277` (line 4393) / `hcount` (lines 5207-5219) this
conjunct is consumed as `(nextCfg277_step h d0 _ hcond).2.2.2.2`
against `initA0265_midCount T` to get
`∀ i, ((midCount261 (seq i).2.2 : ℕ) : ℝ) ≤ midRepInt T`, feeding
`hm279` (lines 5297-5321) into `final_arith279` (line 4678).

## Verdict

* The compression representative of Sub380 `packaging282_of_any`
  (`A' = box261 (fun _ => m)`, the full initial segment) does **not**
  satisfy the sharp clause in general:
  `compression_sharp_false285` below (m = 4: `{1,2,4,8}` has
  `midCount261 = 4`, `box261 (fun _ => 4) = {1,2,3,4}` has
  `midCount261 = 8`).  This refutes the *construction*, not the
  existential `Packaging281` in that instance (Sub380 §4: there
  `A' = A` at `|B'| = p` works).
* The original-box representative `piece281` satisfies the sharp
  clause for free (`piece_originalBox285`: subset monotonicity) but
  its density in the original box is `dens127·|B'|/N`
  (`piece_density281`), and at tight gain the factor `|B'|/N < 1`
  loses the target (`originalBox_density_factor_lt285`).  Sanders
  `Bsize281` gives only `2^{-loss}N ≤ |B'|`.
* **Amended clause proved.**  For *every* piece (Sanders hypotheses
  included), the Sub380 compressed representative satisfies
  `midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A` with the
  explicit loss `lossMid285 p = 2·log₂(p+1)`: universal bounds
  `card_le_midCount285` (diagonal triples) and
  `midCount_le_card_sq285` (pair `(a,z)` determines `b = 2z-a`)
  give `midCount A' ≤ |A'|² ≤ (p+1)² = 2^{lossMid285 p} ≤
  2^{lossMid285 p}·midCount A` (using `midCount A ≥ |A| ≥ 1`).
  `domPackaging283_discharge285` is `DomPackaging283` verbatim
  with `Packaging281` replaced by the amended `Packaging285`
  (same cardinalities/box/density, growth clause instead of sharp).
* `StepProps285` (NoMid fields + growth clause) and
  `dom_conversion285` (high-regime successor, unconditional modulo
  the usual `1000 ≤ C10` etc.) are proved; at loss `0` they recover
  genuine `StepProps270` (`step270_of_step285_zero285`).
* `seqCfg285` consumption: `seq_midCount_le_rpow285` +
  `many_terminal_transfer285` replace the `hcount` induction
  (terminal `midCount ≤ 2^{n·L}·midRepInt T`), and
  `exp_absorb_growth285` is the `final_arith279` patch arithmetic:
  if the total growth exponent satisfies
  `S·log 2 ≤ (Cbig - C)·ℓ^12`, the conclusion survives at the
  enlarged constant `Cbig`.  Absorbability of the crude
  `2·log₂(p+1)` loss is conditional — see the report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub345Rank1Realize
open Erdos787Analytic.Sub357RothInput
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub364Roth277
open Erdos787Analytic.Sub369Rank2Red
open Erdos787Analytic.Sub376RothDichotomy
open Erdos787Analytic.Sub377DomInput
open Erdos787Analytic.Sub380Packaging
open Erdos787Analytic.Sub381DomConv

namespace Erdos787Analytic.Sub391DomPackaging

/-! ## §1. Universal `midCount261` bounds -/

/-- **Diagonal lower bound:** `|A| ≤ midCount261 A`, via the
injective diagonal `a ↦ (a,a,a)` into the midpoint-triple set. -/
theorem card_le_midCount285 {r : ℕ} (A : Finset (Fin r → ℤ)) :
    A.card ≤ midCount261 A := by
  have hinj : Set.InjOn (fun a : Fin r → ℤ => (a, a, a)) A := by
    intro x _ y _ hxy
    exact congrArg Prod.fst hxy
  have himg : (A.image (fun a : Fin r → ℤ => (a, a, a))).card = A.card :=
    Finset.card_image_of_injOn hinj
  rw [← himg]
  unfold midCount261
  apply Finset.card_le_card
  intro t ht
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
  unfold midTripleSet261
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  exact ⟨⟨ha, ha, ha⟩, rfl⟩

/-- **Quadratic upper bound:** `midCount261 A ≤ |A|²`, via the
injection `(a,b,z) ↦ (a,z)` on midpoint triples (the equation
`a + b = z + z` then determines `b = 2z - a`). -/
theorem midCount_le_card_sq285 {r : ℕ} (A : Finset (Fin r → ℤ)) :
    midCount261 A ≤ A.card ^ 2 := by
  classical
  have hinj : Set.InjOn
      (fun t : (Fin r → ℤ) × (Fin r → ℤ) × (Fin r → ℤ) => (t.1, t.2.2))
      (midTripleSet261 A) := by
    intro t ht t' ht' h
    unfold midTripleSet261 at ht ht'
    obtain ⟨a, b, z⟩ := t
    obtain ⟨a', b', z'⟩ := t'
    have hsum : a + b = z + z := (Finset.mem_filter.mp ht).2
    have hsum' : a' + b' = z' + z' := (Finset.mem_filter.mp ht').2
    have h' : (a, z) = (a', z') := h
    have h1 : a = a' := congrArg Prod.fst h'
    have h2 : z = z' := congrArg Prod.snd h'
    subst h1
    subst h2
    have hbb : b = b' := by
      have heq : a + b = a + b' := by rw [hsum, hsum']
      exact add_left_cancel heq
    rw [hbb]
  have himg : ((midTripleSet261 A).image
        (fun t : (Fin r → ℤ) × (Fin r → ℤ) × (Fin r → ℤ)
          => (t.1, t.2.2))).card
      = (midTripleSet261 A).card :=
    Finset.card_image_of_injOn hinj
  unfold midCount261
  rw [← himg]
  calc ((midTripleSet261 A).image
        (fun t : (Fin r → ℤ) × (Fin r → ℤ) × (Fin r → ℤ)
          => (t.1, t.2.2))).card
      ≤ (A ×ˢ A).card := by
        apply Finset.card_le_card
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨a, b, z⟩ := t
        unfold midTripleSet261 at ht
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
        rw [Finset.mem_product]
        exact ⟨ht.1.1, ht.1.2.2⟩
    _ = A.card ^ 2 := by rw [Finset.card_product, pow_two]

/-! ## §2. The explicit midCount loss and the growth clause -/

/-- **Explicit loss:** `lossMid285 p = 2·log₂(p+1)`, so
`2^{lossMid285 p} = (p+1)²`. -/
noncomputable def lossMid285 (p : ℕ) : ℝ :=
  2 * Real.logb 2 ((p : ℝ) + 1)

theorem two_rpow_lossMid285 (p : ℕ) :
    (2 : ℝ) ^ (lossMid285 p) = ((p : ℝ) + 1) ^ 2 := by
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hlog : (2 : ℝ) ^ (Real.logb 2 ((p : ℝ) + 1)) = (p : ℝ) + 1 :=
    Real.rpow_logb (by norm_num) (by norm_num) hp1
  unfold lossMid285
  calc (2 : ℝ) ^ (2 * Real.logb 2 ((p : ℝ) + 1))
      = (2 : ℝ) ^ (Real.logb 2 ((p : ℝ) + 1) * 2) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ (Real.logb 2 ((p : ℝ) + 1))) ^ (2 : ℝ) :=
        Real.rpow_mul (by norm_num) _ _
    _ = ((p : ℝ) + 1) ^ (2 : ℝ) := by rw [hlog]
    _ = ((p : ℝ) + 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Growth clause for any representative of size `≤ p`:** if
`A` is nonempty and `|A'| ≤ p`, then
`midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A` (real form).
Proof: `midCount A' ≤ |A'|² ≤ (p+1)² = 2^{lossMid285 p} ≤
2^{lossMid285 p}·midCount A`, using `midCount A ≥ |A| ≥ 1`. -/
theorem midCount_growth285 {r p : ℕ} {A A' : Finset (Fin r → ℤ)}
    (hAne : A.Nonempty) (hcard : A'.card ≤ p) :
    ((midCount261 A' : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (lossMid285 p) * ((midCount261 A : ℕ) : ℝ) := by
  have hnat : midCount261 A' ≤ (p + 1) ^ 2 :=
    le_trans (midCount_le_card_sq285 A')
      (pow_le_pow_left₀ (Nat.zero_le _) (le_trans hcard (Nat.le_succ p)) 2)
  have hcast : ((midCount261 A' : ℕ) : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by
    have hh : ((midCount261 A' : ℕ) : ℝ) ≤ (((p + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hh
    exact hh
  have hA1 : (1 : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
    have h1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have h2 : A.card ≤ midCount261 A := card_le_midCount285 A
    have hh : ((1 : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
      exact_mod_cast le_trans h1 h2
    simpa using hh
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (lossMid285 p) := by positivity
  calc ((midCount261 A' : ℕ) : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := hcast
    _ = (2 : ℝ) ^ (lossMid285 p) := (two_rpow_lossMid285 p).symm
    _ = (2 : ℝ) ^ (lossMid285 p) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (lossMid285 p) * ((midCount261 A : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hA1 hpos

/-! ## §3. Audit of the two naive representatives -/

/-- The sparse set `{1,2,4,8}` has only the 4 diagonal midpoint
triples. -/
theorem sparse1248_midCount285 :
    midCount261 ({fun _ : Fin 1 => (1 : ℤ), fun _ : Fin 1 => (2 : ℤ),
        fun _ : Fin 1 => (4 : ℤ), fun _ : Fin 1 => (8 : ℤ)} :
      Finset (Fin 1 → ℤ)) = 4 := by decide

/-- The Sub380 compression representative at `m = 4` is the full
initial segment `box261 (fun _ => 4) = {1,2,3,4}`, with
`midCount261 = 8`. -/
theorem boxFour_midCount285 :
    midCount261 (box261 (fun _ : Fin 1 => 4)) = 8 := by decide

/-- **Compression increases `midCount261`:** `4 < 8`.  Hence the
sharp clause of `Packaging281`/`StepProps270` cannot be proved
via the order-compression representative (Sub380
`packaging282_of_any` takes `A' = box261 (fun _ => m)`). -/
theorem compression_midCount_increase285 :
    midCount261 ({fun _ : Fin 1 => (1 : ℤ), fun _ : Fin 1 => (2 : ℤ),
        fun _ : Fin 1 => (4 : ℤ), fun _ : Fin 1 => (8 : ℤ)} :
      Finset (Fin 1 → ℤ))
      < midCount261 (box261 (fun _ : Fin 1 => 4)) := by
  rw [sparse1248_midCount285, boxFour_midCount285]
  norm_num

/-- **Sharp clause fails for the compressed representative** at
this instance, in the exact real-cast form of `StepProps270`
fifth conjunct. -/
theorem compression_sharp_false285 :
    ¬ (((midCount261 (box261 (fun _ : Fin 1 => 4)) : ℕ) : ℝ)
      ≤ ((midCount261 ({fun _ : Fin 1 => (1 : ℤ),
            fun _ : Fin 1 => (2 : ℤ), fun _ : Fin 1 => (4 : ℤ),
            fun _ : Fin 1 => (8 : ℤ)} : Finset (Fin 1 → ℤ)) : ℕ) : ℝ)) := by
  rw [boxFour_midCount285, sparse1248_midCount285]
  norm_num

/-- **Original-box piece audit:** `piece281 A D' ρ' x ⊆ A` has
sharp midpoint monotonicity (subset) and density
`dens127·|B'|/N` in the original box (Sub376
`piece_density281`).  The density clause at the
`(1+1/1024)μ` target is therefore *not* inherited from a
`dens127` gain unless `|B'| ≥ N` (Sub381
`dom_conversion283_originalBox`). -/
theorem piece_originalBox285 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0)
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p)
    (hB : ((bohrSet D' ρ').card : ℝ) ≠ 0) :
    piece281 A D' ρ' x ⊆ A ∧
    ((midCount261 (piece281 A D' ρ' x) : ℕ) : ℝ)
      ≤ ((midCount261 A : ℕ) : ℝ) ∧
    density261 (piece281 A D' ρ' x) (box261 Ns)
      = dens127 (A.image (castP276 p)) (bohrSet D' ρ') x
        * ((bohrSet D' ρ').card : ℝ) / (Ns 0 : ℝ) :=
  ⟨piece281_subset281 A D' ρ' x,
   by exact_mod_cast midCount261_mono (piece281_subset281 A D' ρ' x),
   piece_density281 hsub hN hpgt D' ρ' x hB⟩

/-- **Original-box density factor loss (tight-gain form):** at
`dens = (1+1/1024)μ` exactly and `|B'| < N`, the original-box
density `dens·|B'|/N` is strictly below the target.  Sanders
`Bsize281` (`2^{-loss}N ≤ |B'|`, `loss ≥ 1`) supplies no
`|B'| ≥ N`. -/
theorem originalBox_density_factor_lt285 {μ dens B N : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hB0 : 0 < B) (hBN : B < N)
    (hdens : dens = (1 + 1 / 1024) * μ) :
    dens * B / N < (1 + 1 / 1024) * μ := by
  have hlt : B / N < 1 := (div_lt_one hN).mpr hBN
  have hpos : (0 : ℝ) < (1 + 1 / 1024) * μ := mul_pos (by norm_num) hμ
  calc dens * B / N = ((1 + 1 / 1024) * μ) * (B / N) := by rw [hdens]; ring
    _ < ((1 + 1 / 1024) * μ) * 1 := mul_lt_mul_of_pos_left hlt hpos
    _ = (1 + 1 / 1024) * μ := mul_one _

/-! ## §4. Amended packaging `Packaging285` and the discharge -/

/-- **Amended packaging `Packaging285`:** Sub376 `Packaging281`
with the sharp midpoint clause replaced by the growth clause
`midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A` (real form),
and the density clause recorded (as in Sub380 `Packaging282`). -/
def Packaging285 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) : Prop :=
  ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
    A' ⊆ box261 tt ∧
    (A'.card : ℝ)
      = ((translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
          : ℝ) ∧
    ((box261 tt).card : ℝ) = ((bohrSet D' ρ').card : ℝ) ∧
    density261 A' (box261 tt)
      = dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
    ((midCount261 A' : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (lossMid285 p) * ((midCount261 A : ℕ) : ℝ)

/-- **`domPackaging283_discharge285`:** `DomPackaging283`
(Sub381, §4 verbatim hypotheses: rank-1 config with
`2^{-d0} ≤ μ`, prime `p ∈ (2N, (5/2)N]`, Sanders piece `D'`
dissociated in the `1/4`-large spectrum of `castP276(A)`,
`ρ' = 1/(4(|D'|+1))`) with conclusion `Packaging285` — the
Sub380 compressed representative, whose growth clause follows
from `midCount_growth285` since `|A'| = |translateBack| ≤ |B'| ≤ p`
and `A` is nonempty.  The Sanders hypotheses are not needed for
the growth clause itself; they are what makes `Bsize281`
available downstream (`bsize282_sanders`). -/
theorem domPackaging283_discharge285 {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p)
    (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖)
    (hρeq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) :
    Packaging285 (A := A) D' ρ' x := by
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hdensA'⟩ :=
    Erdos787Analytic.Sub380Packaging.packaging282_of_any (A := A) D' ρ' x
  have hAne : A.Nonempty := (config_pos274 hdens).2
  have hA'cardNat : A'.card
      = (translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card := by
    exact_mod_cast hAcard
  have hmlep : A'.card ≤ p := by
    rw [hA'cardNat]
    refine le_trans (Finset.card_le_card (translateBack272_subset272 _ _ _)) ?_
    have hh := Finset.card_le_univ (bohrSet D' ρ')
    rwa [ZMod.card p] at hh
  exact ⟨tt, A', hAsub, hAcard, hboxcard, hdensA',
    midCount_growth285 hAne hmlep⟩

/-! ## §5. Amended successor `StepProps285` -/

/-- **Amended step predicate `StepProps285`:** Sub361
`StepProps270` (identical to Sub385 `StepProps270`) with the
fifth conjunct replaced by the growth clause
`midCount261 c' ≤ 2^L · midCount261 c`.  At `L = 0` this is the
genuine predicate (`step270_of_step285_zero285`). -/
def StepProps285 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (L d0 : ℝ)
    (c c' : Cfg265) : Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
      Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ)
    ≤ (2 : ℝ) ^ L * ((midCount261 c.2.2 : ℕ) : ℝ)

/-- **Packaging285 ⇒ successor.**  Given the `(1+1/1024)` gain at
`dens127` level, `Packaging285` data and `Bsize281`, the
compressed representative `⟨1, tt, A'⟩` satisfies every
`StepProps270` field with the sharp midpoint field replaced by
the growth clause at `L = lossMid285 p`.  Proof as in Sub376
`step270_of_packaging281` (density from `Packaging285`, size via
Sub333 `size_retention_of_density_gain272`). -/
theorem step285_of_packaging285 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] {D' : Finset (AddChar (ZMod p) ℂ)} {ρ' : ℝ}
    {x : ZMod p}
    (hg : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x)
    (hpack : Packaging285 (A := A) D' ρ' x)
    (hBsize : Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ')) :
    ∃ c', StepProps285 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) (lossMid285 p) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, -⟩ := config_pos274 hdens
  have hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
    rw [card_box261_one274]
    exact_mod_cast hNpos
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hdensA'eq, hmid⟩ := hpack
  have hB : Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') := hBsize
  unfold Bsize281 at hB
  rw [loss361_eq_loss269281] at hB
  have hBpos : (0 : ℝ) < ((bohrSet D' ρ').card : ℝ) := by
    have hpos : (0 : ℝ)
        < (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hboxNs
    exact lt_of_lt_of_le hpos hB
  have hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hBpos
  have hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt) := by
    rw [hdensA'eq]; exact hg
  have hboxratio : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ)
      ≤ ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hB
  have hsize269 := size_retention_of_density_gain272
    (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) (d0 := d0)
    hboxNs hboxTt hgain hboxratio
  refine ⟨⟨1, tt, A'⟩, hAsub, ?_, ?_, ?_, ?_⟩
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt)
    exact hgain
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · show (2 : ℝ)
        ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
            Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ)
    rw [loss361_eq_loss269281]
    exact hsize269
  · show ((midCount261 A' : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (lossMid285 p) * ((midCount261 A : ℕ) : ℝ)
    exact hmid

/-- **High-regime dom conversion, amended form.**  At
`sf ≥ 3589/512`, `p ∈ (2N, (5/2)N]`, `1000 ≤ C10`, `0 ≤ Cd2, Cr`:
a successor `⟨1, tt, A'⟩` with all `StepProps270` fields except
that midpoint monotonicity is replaced by the proved growth
clause at `L = lossMid285 p`.  This discharges the
`hpack283 : DomPackaging283` hypothesis of Sub381
`dom_conversion283_genuine` at the cost of the loss factor:
density/size are exactly as there (Sub381 `dom_dens_gain283` +
Sub380 `bsize282_sanders` + `packaging282_of_any`). -/
theorem dom_conversion285 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', StepProps285 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) (lossMid285 p) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hg, -⟩ :=
    dom_dens_gain283 hsub hdens hpgt hp25 hspec
  have hpack := domPackaging283_discharge285 hd0 hsub hdens hpgt hp25
    D' ρ' x hDdis hDspec hρeq
  have hBsize := Erdos787Analytic.Sub380Packaging.bsize282_sanders
    (Csize := Csize) hC10 hCd2 hCr hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq
  exact step285_of_packaging285 hd0 hsub hdens hg hpack hBsize

/-- At loss `L = 0` the amended predicate is the genuine Sub361
`StepProps270` (sharp clause `2^0 = 1`): the Sub381 field audit
`step270361_iff_noMid_and_mid283` in growth form. -/
theorem step270_of_step285_zero285 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {c c' : Cfg265}
    (h : StepProps285 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) 0 d0 c c') :
    Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [Real.rpow_zero, one_mul] at h5
  exact h5

/-! ## §6. `seqCfg285` consumption: terminal transfer with growth -/

/-- **Sequence transfer, constant factor form** (replacement for
the `hcount` induction in Sub385 `seqCfg277`, lines 5207-5219):
if every step grows `midCount261` by at most the factor `G`, then
`midCount261 (seq n) ≤ G^n · midCount261 (seq 0)`. -/
theorem seq_midCount_le_pow285 {seq : ℕ → Cfg265} {G : ℝ} (hG : 0 ≤ G)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ G * ((midCount261 (seq i).2.2 : ℕ) : ℝ)) (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ)
      ≤ G ^ n * ((midCount261 (seq 0).2.2 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ((midCount261 (seq (n + 1)).2.2 : ℕ) : ℝ)
        ≤ G * ((midCount261 (seq n).2.2 : ℕ) : ℝ) := hstep n
      _ ≤ G * (G ^ n * ((midCount261 (seq 0).2.2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hG
      _ = G ^ (n + 1) * ((midCount261 (seq 0).2.2 : ℕ) : ℝ) := by
          rw [pow_succ']; ring

/-- **Sequence transfer, rpow-loss form:** if step `i` grows
`midCount261` by at most `2^{L i}` and `L i ≤ Lbound` for all `i`,
then `midCount261 (seq n) ≤ 2^{n·Lbound} · midCount261 (seq 0)`.
With `seq := seqCfg277` and `initA0265_midCount`, the right side
is `2^{n·Lbound}·midRepInt T` — the `hcount285` replacement. -/
theorem seq_midCount_le_rpow285 {seq : ℕ → Cfg265} {L : ℕ → ℝ}
    {Lbound : ℝ}
    (hL : ∀ i, L i ≤ Lbound)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ)) (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((n : ℝ) * Lbound)
        * ((midCount261 (seq 0).2.2 : ℕ) : ℝ) := by
  have hstep' : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ Lbound * ((midCount261 (seq i).2.2 : ℕ) : ℝ) := by
    intro i
    refine le_trans (hstep i) ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hL i))
      (Nat.cast_nonneg _)
  have hpow := seq_midCount_le_pow285
    (Real.rpow_nonneg (by norm_num) Lbound) hstep' n
  have hconv : ((2 : ℝ) ^ Lbound) ^ n = (2 : ℝ) ^ ((n : ℝ) * Lbound) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ Lbound) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rwa [hconv] at hpow

/-- **Terminal transfer:** a terminal many-progressions lower
bound `X ≤ midCount261 (seq n)` (Sub385 `ManyProps277` at
`seq n`, feeding `hm279`) transfers to
`X ≤ 2^{n·Lbound} · midCount261 (seq 0)`. -/
theorem many_terminal_transfer285 {seq : ℕ → Cfg265} {L : ℕ → ℝ}
    {Lbound X : ℝ}
    (hL : ∀ i, L i ≤ Lbound)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ))
    {n : ℕ}
    (hmany : X ≤ ((midCount261 (seq n).2.2 : ℕ) : ℝ)) :
    X ≤ (2 : ℝ) ^ ((n : ℝ) * Lbound)
      * ((midCount261 (seq 0).2.2 : ℕ) : ℝ) :=
  le_trans hmany (seq_midCount_le_rpow285 hL hstep n)

/-- **Final-arithmetic absorption (patch form):** if the
`final_arith279`-shaped conclusion at constant `C` holds against
the grown bound `2^S·M`, and the total growth exponent satisfies
`S·log 2 ≤ (Cbig - C)·ℓ^12`, then the conclusion holds against
`M` itself at the enlarged constant `Cbig`:
`cardT²·exp(-(Cbig·ℓ^12)) ≤ M`.  This is the exact arithmetic
by which a `Σ lossMid` budget is absorbed into the
`(d0+2)^12`-scale exponent of `final_arith279` (Sub385 lines
4678-4694, where `D^12·log 2` is already dominated by
`Cexpl278·ℓ^12`). -/
theorem exp_absorb_growth285 {cardT C Cbig ℓ S M : ℝ}
    (h : cardT ^ 2 * Real.exp (-(C * ℓ ^ 12)) ≤ (2 : ℝ) ^ S * M)
    (hS : S * Real.log 2 ≤ (Cbig - C) * ℓ ^ 12) :
    cardT ^ 2 * Real.exp (-(Cbig * ℓ ^ 12)) ≤ M := by
  have h2S : (0 : ℝ) < (2 : ℝ) ^ S := Real.rpow_pos_of_pos (by norm_num) _
  have hcard2 : (0 : ℝ) ≤ cardT ^ 2 := by positivity
  have hexpand : (Cbig - C) * ℓ ^ 12 = Cbig * ℓ ^ 12 - C * ℓ ^ 12 := by ring
  rw [hexpand] at hS
  have hexp : Real.exp (-(Cbig * ℓ ^ 12))
      ≤ Real.exp (-(C * ℓ ^ 12)) * (2 : ℝ) ^ (-S) := by
    have hrw : Real.exp (-(C * ℓ ^ 12)) * (2 : ℝ) ^ (-S)
        = Real.exp (-(C * ℓ ^ 12) + (-(S * Real.log 2))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      congr 1
      ring
    rw [hrw]
    apply Real.exp_le_exp.mpr
    linarith [hS]
  calc cardT ^ 2 * Real.exp (-(Cbig * ℓ ^ 12))
      ≤ cardT ^ 2 * (Real.exp (-(C * ℓ ^ 12)) * (2 : ℝ) ^ (-S)) :=
        mul_le_mul_of_nonneg_left hexp hcard2
    _ = (cardT ^ 2 * Real.exp (-(C * ℓ ^ 12))) * (2 : ℝ) ^ (-S) := by ring
    _ ≤ ((2 : ℝ) ^ S * M) * (2 : ℝ) ^ (-S) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)
    _ = M := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm ((2 : ℝ) ^ S * M) (((2 : ℝ) ^ S)⁻¹), ← mul_assoc,
          inv_mul_cancel₀ h2S.ne', one_mul]

end Erdos787Analytic.Sub391DomPackaging

#print axioms Erdos787Analytic.Sub391DomPackaging.card_le_midCount285
#print axioms Erdos787Analytic.Sub391DomPackaging.midCount_le_card_sq285
#print axioms Erdos787Analytic.Sub391DomPackaging.two_rpow_lossMid285
#print axioms Erdos787Analytic.Sub391DomPackaging.midCount_growth285
#print axioms Erdos787Analytic.Sub391DomPackaging.compression_sharp_false285
#print axioms Erdos787Analytic.Sub391DomPackaging.piece_originalBox285
#print axioms Erdos787Analytic.Sub391DomPackaging.domPackaging283_discharge285
#print axioms Erdos787Analytic.Sub391DomPackaging.step285_of_packaging285
#print axioms Erdos787Analytic.Sub391DomPackaging.dom_conversion285
#print axioms Erdos787Analytic.Sub391DomPackaging.step270_of_step285_zero285
#print axioms Erdos787Analytic.Sub391DomPackaging.seq_midCount_le_rpow285
#print axioms Erdos787Analytic.Sub391DomPackaging.many_terminal_transfer285
#print axioms Erdos787Analytic.Sub391DomPackaging.exp_absorb_growth285
