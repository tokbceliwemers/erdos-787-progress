import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub334IiivFix
import Erdos787Analytic.Sub345Rank1Realize
import Erdos787Analytic.Sub293SandersIter
import Erdos787Analytic.Sub351Rank1Form

/-!
# Sub276: RothInput271 discharge attempt — embedding/dichotomy proved,
domination⇒Many(1/4) REFUTED, ¬dom⇒Step275 successor proved

Scratch only: `C:\Temp\opencode\sub276_rothinput.lean` (+ report
`C:\Temp\opencode\sub276_rothinput.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub276_rothinput.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub357RothInput`.

## Verbatim target (`Sub329Rank1Fix.RothInput271`, lines 230-238)

```lean
def RothInput271 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
```

## What is proved here

* §A: prime embedding `A ⊆ [1,N]` into `ZMod p`, `p ∈ (2N,4N]`
  (Sub345 Bertrand), injectivity, order-2 Freiman property, exact
  transfer `midCount261 A = #{(x,y,z) ∈ S³ : x+y = z+z}` in `ZMod p`,
  and the Sub293 fourth-mass dichotomy / off-spec gain instantiated
  at `S = cast(A)`.
* §D: **¬dom ⇒ gain + Step275 successor**: off-spec gain
  `3α ≤ dens127 S B' x'` (Sub293 `sanders_step_offspec263`) and a
  genuine `StepProps275` successor (Sub351
  `exists_step275_of_config275`, sign hypotheses `0 ≤ C10,Cd2,Cr`).
  Note: the Sub293 general Bohr gain does **not** by itself package
  to a `StepProps269/275` successor (successor density would be
  `dens·|B'|/p`, size retention `|B'|/p`; both can fail — see
  report); the successor here is Sub351's sign-character route,
  which needs no (iii-W270) input because Sub332's
  `iiiW270_proved` is already proved in-tree.
* §B+§C: **the dom case cannot be closed by `ManyPropsWeak (1/4)`.**
  Concrete counterexample at `m=5`: `A276` = base-3 digit-{0,1}
  numbers (shifted into `[1,243]`), `p=487` prime in `(486,972]`,
  `S276 = cast(A276)` in `ZMod 487`.  Proved:
  `μ = 32/243 ≤ 1/2`, `μ|A| = 1024/243 > 2`, `midCount261 A276 = 32`
  (only diagonal triples; AP-free), hence
  `¬ManyPropsWeak (1/4) ⟨1,Ns276,A276⟩`
  (`(1/4)·μ·|A|² = 8192/243 > 32`), yet fourth-mass domination
  holds at `η=1/4`: `specFourth ≥ 1+2·0.84⁴ > 2·compFourth`,
  `compFourth ≤ 487/512` (Parseval, Sub293
  `sixteen_mul_compFourth_le263`).
  So dom⇒Many(κ) with κ=1/4 is false; in fact the ratio
  `midCount/(μ|A|²) = (3/4)^m → 0` along this family with dom
  persisting numerically, so no fixed κ>0 works under dom alone.

## Amended deliverable

`hRank1Needed276`: the `Rank1Needed271` shape with the successor
amended to `StepProps275` (Sub351, density `(1/4)μ`), proved modulo
the record sign hypotheses only (the successor branch is always
available, so the Many branch is vacuous — stated plainly).
`Rank1Needed271` (StepProps269) remains open modulo exactly the
named input `Step269Input276` (§D): a genuine StepProps269
successor in the non-diagonal `μ ≤ 1/2` regime.  The dom⇒Many route
to it is refuted above; the Sub293 general-Bohr route does not
package (report §3).  Final-arith shift: Many(1/4) costs `D+2`
(Sub329 `D_add_two_le271`); Step275 successor costs the density
shift `d0+2` (`kmExponent12_shift276` below).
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
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub340Rank1High
open Erdos787Analytic.Sub342Capstone2
open Erdos787Analytic.Sub345Rank1Realize
open Erdos787Analytic.Sub351Rank1Form

namespace Erdos787Analytic.Sub357RothInput

/-! ## §A. Prime embedding into `ZMod p`, Freiman transfer, dichotomy -/

/-- Cast of a rank-1 integer point into `ZMod p` (first coordinate). -/
def castP276 (p : ℕ) (a : Fin 1 → ℤ) : ZMod p := ((a 0 : ℤ) : ZMod p)

theorem castP276_inj276 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} (hpgt : 2 * Ns 0 < p) :
    ∀ a ∈ A, ∀ b ∈ A, castP276 p a = castP276 p b → a = b := by
  intro a ha b hb h
  have ha0 := (mem_box261 Ns a).mp (hsub ha) 0
  have hb0 := (mem_box261 Ns b).mp (hsub hb) 0
  have hcast : ((a 0 : ℤ) : ZMod p) = ((b 0 : ℤ) : ZMod p) := h
  have hpR : (Ns 0 : ℤ) < (p : ℤ) := by
    have hh : ((2 * Ns 0 : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
    push_cast at hh
    linarith
  have habs : |a 0 - b 0| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [ha0.1, ha0.2, hb0.1, hb0.2, hpR]
  have hab : a 0 = b 0 :=
    int_eq_of_intCast_eq_of_abs_lt274 hcast habs
  funext i
  rw [fin1_eq_zero274 i]
  exact hab

theorem card_castP276 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} (hpgt : 2 * Ns 0 < p) :
    (A.image (castP276 p)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  exact castP276_inj276 hsub hpgt a (Finset.mem_coe.mp ha) b
    (Finset.mem_coe.mp hb) h

/-- Order-2 Freiman property of the cast into `ZMod p`: pairwise sums
in `ℤ` and in `ZMod p` agree (`p > 2N`, no wrap). -/
theorem castP276_add_eq_iff276 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} (hpgt : 2 * Ns 0 < p)
    {a b c d : Fin 1 → ℤ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) :
    castP276 p a + castP276 p b = castP276 p c + castP276 p d ↔ a + b = c + d := by
  have ha0 := (mem_box261 Ns a).mp (hsub ha) 0
  have hb0 := (mem_box261 Ns b).mp (hsub hb) 0
  have hc0 := (mem_box261 Ns c).mp (hsub hc) 0
  have hd0 := (mem_box261 Ns d).mp (hsub hd) 0
  have hpR : ((2 * Ns 0 : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
  push_cast at hpR
  constructor
  · intro h
    have h1 : ((a 0 : ℤ) : ZMod p) + ((b 0 : ℤ) : ZMod p)
        = ((c 0 : ℤ) : ZMod p) + ((d 0 : ℤ) : ZMod p) := h
    have hcast : (((a 0 + b 0 : ℤ)) : ZMod p)
        = (((c 0 + d 0 : ℤ)) : ZMod p) := by
      push_cast
      exact h1
    have habs : |(a 0 + b 0) - (c 0 + d 0)| < (p : ℤ) := by
      rw [abs_lt]
      constructor <;> linarith [ha0.1, ha0.2, hb0.1, hb0.2, hc0.1, hc0.2,
        hd0.1, hd0.2, hpR]
    have hsum : a 0 + b 0 = c 0 + d 0 :=
      int_eq_of_intCast_eq_of_abs_lt274 hcast habs
    funext i
    rw [fin1_eq_zero274 i]
    show (a + b) 0 = (c + d) 0
    simp only [Pi.add_apply]
    exact hsum
  · intro h
    have h0 : a 0 + b 0 = c 0 + d 0 := by
      have hh := congrFun h 0
      simpa only [Pi.add_apply] using hh
    show ((a 0 : ℤ) : ZMod p) + ((b 0 : ℤ) : ZMod p)
        = ((c 0 : ℤ) : ZMod p) + ((d 0 : ℤ) : ZMod p)
    rw [← Int.cast_add, ← Int.cast_add, h0]

/-- **Transfer**: `midCount261 A` equals the midpoint-triple count of
`S = cast(A)` in `ZMod p` (pair-set/midRep form). -/
theorem midCount_eq_zmod276 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} (hpgt : 2 * Ns 0 < p) :
    midCount261 A =
      (((A.image (castP276 p) ×ˢ A.image (castP276 p) ×ˢ A.image (castP276 p)).filter
        (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card) := by
  unfold midCount261 midTripleSet261
  apply Finset.card_bij
    (fun t _ => (castP276 p t.1, castP276 p t.2.1, castP276 p t.2.2))
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    obtain ⟨htA, htsum⟩ := ht
    rw [Finset.mem_product, Finset.mem_product] at htA
    refine ⟨?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨t.1, htA.1, rfl⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨t.2.1, htA.2.1, rfl⟩,
        Finset.mem_image.mpr ⟨t.2.2, htA.2.2, rfl⟩⟩
    · exact (castP276_add_eq_iff276 hsub hpgt htA.1 htA.2.1 htA.2.2
        htA.2.2).mpr htsum
  · intro t ht s hs heq
    rw [Finset.mem_filter] at ht hs
    rw [Finset.mem_product, Finset.mem_product] at ht hs
    simp only [Prod.mk.injEq] at heq
    refine Prod.ext (castP276_inj276 hsub hpgt t.1 ht.1.1 s.1 hs.1.1 heq.1) ?_
    refine Prod.ext (castP276_inj276 hsub hpgt t.2.1 ht.1.2.1 s.2.1 hs.1.2.1 heq.2.1) ?_
    exact castP276_inj276 hsub hpgt t.2.2 ht.1.2.2 s.2.2 hs.1.2.2 heq.2.2
  · intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hwA, hwsum⟩ := hw
    rw [Finset.mem_product, Finset.mem_product] at hwA
    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hwA.1
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hwA.2.1
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hwA.2.2
    refine ⟨(a, b, z), ?_, Prod.ext haeq (Prod.ext hbeq hzeq)⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    refine ⟨⟨ha, hb, hz⟩, ?_⟩
    exact (castP276_add_eq_iff276 hsub hpgt ha hb hz hz).mp (by rw [haeq, hbeq, hzeq]; exact hwsum)

/-- **Dichotomy instantiated**: for a rank-1 configuration and any
`p` with `[NeZero p]` (e.g. a Bertrand prime `p ∈ (2N,4N]`, Sub345
`exists_prime_gt_two_mul_le_four_mul274`), `S = cast(A) ⊆ ZMod p`
satisfies either fourth-mass domination at `η=1/4` or the Sub293
τ-step gain (`2α ≤ dens127` on a Bohr translate, rank bound). -/
theorem dichotomy_at_prime276 {p : ℕ} [NeZero p] {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ) ∨
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      DissociatedSet D' ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧ 0 < ρ' ∧
      (bohrSet D' ρ').Nonempty ∧
      (D'.card : ℝ) * (Real.sqrt (((A.image (castP276 p)).card : ℝ) /
        (Fintype.card (ZMod p) : ℝ)) / 2) ^ 2 ≤
        2 * Real.log (1 / (((A.image (castP276 p)).card : ℝ) /
          (Fintype.card (ZMod p) : ℝ))) ∧
      2 * (((A.image (castP276 p)).card : ℝ) / (Fintype.card (ZMod p) : ℝ))
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
      (((ρ' / 10) ^ D'.card) * (Fintype.card (ZMod p) : ℝ) ≤
        ((bohrSet D' ρ').card : ℝ)) := by
  obtain ⟨-, hAne⟩ := config_pos274 hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  exact sanders_dichotomy263 hSne

/-! ## §B. The base-3 AP-free family and failure of Many(1/4) -/

/-- Numbers `< 3^n` whose base-3 digits are all `0` or `1`, defined
recursively by the top digit. -/
def D276 : ℕ → Finset ℕ :=
  fun n => Nat.rec {0} (fun m s => s ∪ s.image (· + 3 ^ m)) n

theorem D276_zero : D276 0 = {0} := rfl

theorem D276_succ (n : ℕ) : D276 (n + 1) = D276 n ∪ (D276 n).image (· + 3 ^ n) := rfl

theorem D276_bound : ∀ (n : ℕ) {x : ℕ}, x ∈ D276 n → x < 3 ^ n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [D276_zero, Finset.mem_singleton] at hx
    subst hx
    norm_num
  | succ n ih =>
    intro x hx
    rw [D276_succ, Finset.mem_union] at hx
    rcases hx with hx | hx
    · have h := ih hx
      calc x < 3 ^ n := h
        _ ≤ 3 ^ (n + 1) := by
          apply Nat.pow_le_pow_right (by norm_num) (by omega)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have h := ih hy
      have h3 : (0 : ℕ) < 3 ^ n := by positivity
      calc y + 3 ^ n < 3 ^ n + 3 ^ n := by omega
        _ ≤ 3 ^ (n + 1) := by
          rw [pow_succ]
          omega

theorem D276_disjoint_succ (n : ℕ) :
    Disjoint (D276 n) ((D276 n).image (· + 3 ^ n)) := by
  rw [Finset.disjoint_left]
  intro x hx hximg
  obtain ⟨y, -, hyx⟩ := Finset.mem_image.mp hximg
  have hbound := D276_bound n hx
  have hyx' : y + 3 ^ n = x := hyx
  omega

theorem D276_card : ∀ n : ℕ, (D276 n).card = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [D276_zero]
  | succ n ih =>
    rw [D276_succ, Finset.card_union_of_disjoint (D276_disjoint_succ n),
      Finset.card_image_of_injOn (s := D276 n) (f := (· + 3 ^ n))]
    · rw [ih, pow_succ]
      ring
    · intro a _ b _ hab
      have hab2 : a + 3 ^ n = b + 3 ^ n := hab
      omega

theorem D276_decomp_succ {n x : ℕ} (hx : x ∈ D276 (n + 1)) :
    ∃ x' ∈ D276 n, ∃ a : ℕ, (a = 0 ∨ a = 1) ∧ x = x' + a * 3 ^ n := by
  rw [D276_succ, Finset.mem_union] at hx
  rcases hx with hx | hx
  · exact ⟨x, hx, 0, Or.inl rfl, by simp⟩
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    exact ⟨x', hx', 1, Or.inr rfl, by simp [add_comm]⟩

/-- AP-freeness and the two carry cases, by simultaneous induction.
The carry cases are exactly what block a naive induction: at each
digit the equation may borrow `±3^n`, and the borrow propagates
down to a contradiction at `n=0`. -/
theorem D276_ap_and_carry : ∀ n : ℕ,
    (∀ x ∈ D276 n, ∀ y ∈ D276 n, ∀ w ∈ D276 n,
      (x : ℤ) + (y : ℤ) = 2 * (w : ℤ) → x = y ∧ y = w) ∧
    (∀ x ∈ D276 n, ∀ y ∈ D276 n, ∀ w ∈ D276 n,
      (x : ℤ) + (y : ℤ) = 2 * (w : ℤ) + (3 : ℤ) ^ n → False) ∧
    (∀ x ∈ D276 n, ∀ y ∈ D276 n, ∀ w ∈ D276 n,
      2 * (w : ℤ) = (x : ℤ) + (y : ℤ) + (3 : ℤ) ^ n → False) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy w hw _
      simp only [D276_zero, Finset.mem_singleton] at hx hy hw
      subst hx; subst hy; subst hw
      exact ⟨rfl, rfl⟩
    · intro x hx y hy w hw h
      simp only [D276_zero, Finset.mem_singleton] at hx hy hw
      subst hx; subst hy; subst hw
      norm_num at h
    · intro x hx y hy w hw h
      simp only [D276_zero, Finset.mem_singleton] at hx hy hw
      subst hx; subst hy; subst hw
      norm_num at h
  | succ n ih =>
    obtain ⟨ihAP, ihC1, ihC2⟩ := ih
    have hT : (0 : ℤ) < (3 : ℤ) ^ n := by positivity
    -- decomposition and bounds, packaged for reuse in all three parts
    have decomp : ∀ x ∈ D276 (n + 1), ∃ x' ∈ D276 n, ∃ a : ℤ,
        (0 ≤ a ∧ a ≤ 1) ∧ (x : ℤ) = (x' : ℤ) + a * (3 : ℤ) ^ n ∧
        ∃ aN : ℕ, (aN = 0 ∨ aN = 1) ∧ (aN : ℤ) = a ∧ x = x' + aN * 3 ^ n := by
      intro x hx
      obtain ⟨x', hx', aN, haN, hxeq⟩ := D276_decomp_succ hx
      have hxbound := D276_bound n hx'
      refine ⟨x', hx', (aN : ℤ), ⟨?_, ?_⟩, ?_, aN, haN, rfl, hxeq⟩
      · exact Nat.cast_nonneg aN
      · rcases haN with rfl | rfl <;> norm_num
      · rw [hxeq]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · -- AP case
      intro x hx y hy w hw hxy
      obtain ⟨x', hx', a, ha, hxeq, aN, haN, haeqN, hxeqN⟩ := decomp x hx
      obtain ⟨y', hy', b, hb, hyeq, bN, hbN, hbeqN, hyeqN⟩ := decomp y hy
      obtain ⟨w', hw', c, hc, hweq, cN, hcN, hceqN, hweqN⟩ := decomp w hw
      have hx'b : (x' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hx'
      have hy'b : (y' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hy'
      have hw'b : (w' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hw'
      have hx'nn : (0 : ℤ) ≤ (x' : ℤ) := Nat.cast_nonneg x'
      have hy'nn : (0 : ℤ) ≤ (y' : ℤ) := Nat.cast_nonneg y'
      have hw'nn : (0 : ℤ) ≤ (w' : ℤ) := Nat.cast_nonneg w'
      have heq : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ)
          = (-((a + b - 2 * c))) * (3 : ℤ) ^ n := by
        rw [hxeq] at hxy; rw [hyeq] at hxy; rw [hweq] at hxy
        linarith [hxy]
      have hlow : -2 * (3 : ℤ) ^ n < (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) := by
        linarith [hx'nn, hy'nn, hw'b, hT]
      have hhigh : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) < 2 * (3 : ℤ) ^ n := by
        linarith [hx'b, hy'b, hw'nn, hT]
      have hcases : a + b - 2 * c = -2 ∨ a + b - 2 * c = -1 ∨ a + b - 2 * c = 0 ∨
          a + b - 2 * c = 1 ∨ a + b - 2 * c = 2 := by
        have h1 := ha.1; have h2 := ha.2; have h3 := hb.1; have h4 := hb.2
        have h5 := hc.1; have h6 := hc.2
        omega
      rcases hcases with hs | hs | hs | hs | hs
      · rw [hs] at heq
        simp at heq
        linarith [heq, hhigh, hT]
      · rw [hs] at heq
        simp at heq
        exact False.elim (ihC1 x' hx' y' hy' w' hw' (by linarith [heq]))
      · rw [hs] at heq
        simp at heq
        have hAP' := ihAP x' hx' y' hy' w' hw' (by linarith [heq])
        have hacZ : a = c := by
          have h1 := ha.1; have h2 := ha.2
          have h3 := hb.1; have h4 := hb.2
          have h5 := hc.1; have h6 := hc.2
          omega
        have hbcZ : b = c := by
          have h1 := ha.1; have h2 := ha.2
          have h3 := hb.1; have h4 := hb.2
          have h5 := hc.1; have h6 := hc.2
          omega
        have hacZ' : (aN : ℤ) = (cN : ℤ) := by rw [haeqN, hceqN]; exact hacZ
        have hbcZ' : (bN : ℤ) = (cN : ℤ) := by rw [hbeqN, hceqN]; exact hbcZ
        have hac : aN = cN := by exact_mod_cast hacZ'
        have hbc : bN = cN := by exact_mod_cast hbcZ'
        obtain ⟨hx'w', hy'w'⟩ := hAP'
        constructor
        · rw [hxeqN, hyeqN, hx'w', hy'w', hac, hbc]
        · rw [hyeqN, hweqN, hy'w', hbc]
      · rw [hs] at heq
        simp at heq
        exact False.elim (ihC2 x' hx' y' hy' w' hw' (by linarith [heq]))
      · rw [hs] at heq
        simp at heq
        linarith [heq, hlow, hT]
    · -- carry + case
      intro x hx y hy w hw hxy
      obtain ⟨x', hx', a, ha, hxeq, -, -, -, -⟩ := decomp x hx
      obtain ⟨y', hy', b, hb, hyeq, -, -, -, -⟩ := decomp y hy
      obtain ⟨w', hw', c, hc, hweq, -, -, -, -⟩ := decomp w hw
      have hx'b : (x' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hx'
      have hy'b : (y' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hy'
      have hw'b : (w' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hw'
      have hx'nn : (0 : ℤ) ≤ (x' : ℤ) := Nat.cast_nonneg x'
      have hy'nn : (0 : ℤ) ≤ (y' : ℤ) := Nat.cast_nonneg y'
      have hw'nn : (0 : ℤ) ≤ (w' : ℤ) := Nat.cast_nonneg w'
      have hpow : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by rw [pow_succ]; ring
      rw [hpow] at hxy
      have heq : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ)
          = (3 - (a + b - 2 * c)) * (3 : ℤ) ^ n := by
        rw [hxeq] at hxy; rw [hyeq] at hxy; rw [hweq] at hxy
        linarith [hxy]
      have hlow : -2 * (3 : ℤ) ^ n < (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) := by
        linarith [hx'nn, hy'nn, hw'b, hT]
      have hhigh : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) < 2 * (3 : ℤ) ^ n := by
        linarith [hx'b, hy'b, hw'nn, hT]
      have hcases : a + b - 2 * c = -2 ∨ a + b - 2 * c = -1 ∨ a + b - 2 * c = 0 ∨
          a + b - 2 * c = 1 ∨ a + b - 2 * c = 2 := by
        have h1 := ha.1; have h2 := ha.2; have h3 := hb.1; have h4 := hb.2
        have h5 := hc.1; have h6 := hc.2
        omega
      rcases hcases with hs | hs | hs | hs | hs
      · rw [hs] at heq
        have heq5 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = 5 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq5, hhigh, hT]
      · rw [hs] at heq
        have heq4 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = 4 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq4, hhigh, hT]
      · rw [hs] at heq
        have heq3 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = 3 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq3, hhigh, hT]
      · rw [hs] at heq
        have heq2 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = 2 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq2, hhigh]
      · rw [hs] at heq
        have heq1 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = (3 : ℤ) ^ n := by
          linarith [heq]
        exact ihC1 x' hx' y' hy' w' hw' (by linarith [heq1])
    · -- carry − case
      intro x hx y hy w hw hxy
      obtain ⟨x', hx', a, ha, hxeq, -, -, -, -⟩ := decomp x hx
      obtain ⟨y', hy', b, hb, hyeq, -, -, -, -⟩ := decomp y hy
      obtain ⟨w', hw', c, hc, hweq, -, -, -, -⟩ := decomp w hw
      have hx'b : (x' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hx'
      have hy'b : (y' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hy'
      have hw'b : (w' : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast D276_bound n hw'
      have hx'nn : (0 : ℤ) ≤ (x' : ℤ) := Nat.cast_nonneg x'
      have hy'nn : (0 : ℤ) ≤ (y' : ℤ) := Nat.cast_nonneg y'
      have hw'nn : (0 : ℤ) ≤ (w' : ℤ) := Nat.cast_nonneg w'
      have hpow : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by rw [pow_succ]; ring
      rw [hpow] at hxy
      have heq : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ)
          = (-(3 + (a + b - 2 * c))) * (3 : ℤ) ^ n := by
        rw [hxeq] at hxy; rw [hyeq] at hxy; rw [hweq] at hxy
        linarith [hxy]
      have hlow : -2 * (3 : ℤ) ^ n < (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) := by
        linarith [hx'nn, hy'nn, hw'b, hT]
      have hhigh : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) < 2 * (3 : ℤ) ^ n := by
        linarith [hx'b, hy'b, hw'nn, hT]
      have hcases : a + b - 2 * c = -2 ∨ a + b - 2 * c = -1 ∨ a + b - 2 * c = 0 ∨
          a + b - 2 * c = 1 ∨ a + b - 2 * c = 2 := by
        have h1 := ha.1; have h2 := ha.2; have h3 := hb.1; have h4 := hb.2
        have h5 := hc.1; have h6 := hc.2
        omega
      rcases hcases with hs | hs | hs | hs | hs
      · rw [hs] at heq
        have heq1 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = -((3 : ℤ) ^ n) := by
          linarith [heq]
        exact ihC2 x' hx' y' hy' w' hw' (by linarith [heq1])
      · rw [hs] at heq
        have heq2 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = -2 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq2, hlow]
      · rw [hs] at heq
        have heq3 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = -3 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq3, hlow, hT]
      · rw [hs] at heq
        have heq4 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = -4 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq4, hlow, hT]
      · rw [hs] at heq
        have heq5 : (x' : ℤ) + (y' : ℤ) - 2 * (w' : ℤ) = -5 * (3 : ℤ) ^ n := by
          linarith [heq]
        linarith [heq5, hlow, hT]

/-- Embedding of `ℕ` into rank-1 integer points, shifted into `[1,∞)`. -/
def emb276 (n : ℕ) : Fin 1 → ℤ := fun _ => (n : ℤ) + 1

theorem emb276_inj276 {a b : ℕ} (h : emb276 a = emb276 b) : a = b := by
  have h0 := congrFun h 0
  simp only [emb276] at h0
  have : (a : ℤ) = (b : ℤ) := by linarith [h0]
  exact_mod_cast this

/-- The concrete counterexample set at `m = 5`. -/
def A276 : Finset (Fin 1 → ℤ) := (D276 5).image emb276

def Ns276 : Fin 1 → ℕ := fun _ => 243

instance : NeZero (487 : ℕ) := ⟨by norm_num⟩

theorem card_A276 : A276.card = 32 := by
  unfold A276
  rw [Finset.card_image_of_injOn]
  · rw [D276_card]; norm_num
  · intro a _ b _ hab
    exact emb276_inj276 hab

theorem A276_nonempty : A276.Nonempty := by
  rw [← Finset.card_pos, card_A276]
  norm_num

theorem A276_subset_box276 : A276 ⊆ box261 Ns276 := by
  unfold A276
  rw [Finset.image_subset_iff]
  intro n hn
  have hn243 : n < 243 := by
    have h := D276_bound 5 hn
    norm_num at h
    exact h
  rw [mem_box261]
  intro i
  have hnR : (n : ℤ) < ((243 : ℕ) : ℤ) := by exact_mod_cast hn243
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  simp only [emb276, Ns276]
  constructor <;> linarith [hnR, hnn]

theorem density_A276 : density261 A276 (box261 Ns276) = 32 / 243 := by
  unfold density261
  rw [card_A276, card_box261_one274]; norm_num [Ns276]

theorem density_A276_le_half276 : density261 A276 (box261 Ns276) ≤ 1 / 2 := by
  rw [density_A276]; norm_num

theorem density_mul_card_A276_gt_two276 :
    2 < density261 A276 (box261 Ns276) * (A276.card : ℝ) := by
  rw [density_A276, card_A276]; norm_num

/-- Only diagonal midpoint triples: `midCount261 A276 = 32`. -/
theorem midCount_A276 : midCount261 A276 = 32 := by
  have hcard : midCount261 A276 = A276.card := by
    unfold midCount261 midTripleSet261
    apply Finset.card_bij (fun t _ => t.2.2)
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨-, ht2⟩ := Finset.mem_product.mp ht.1
      exact (Finset.mem_product.mp ht2).2
    · intro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ hs heq
      rw [Finset.mem_filter] at ht hs
      rw [Finset.mem_product, Finset.mem_product] at ht hs
      have ha1 : a ∈ (D276 5).image emb276 := ht.1.1
      have hb1 : b ∈ (D276 5).image emb276 := ht.1.2.1
      have hc1 : c ∈ (D276 5).image emb276 := ht.1.2.2
      have ha1' : a' ∈ (D276 5).image emb276 := hs.1.1
      have hb1' : b' ∈ (D276 5).image emb276 := hs.1.2.1
      have hc1' : c' ∈ (D276 5).image emb276 := hs.1.2.2
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp ha1
      obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hb1
      obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hc1
      obtain ⟨x', hx', hxeq'⟩ := Finset.mem_image.mp ha1'
      obtain ⟨y', hy', hyeq'⟩ := Finset.mem_image.mp hb1'
      obtain ⟨z', hz', hzeq'⟩ := Finset.mem_image.mp hc1'
      have hsum0 : (x : ℤ) + (y : ℤ) = 2 * (z : ℤ) := by
        have h0 := congrFun ht.2 0
        simp only [Pi.add_apply] at h0
        rw [← hxeq, ← hyeq, ← hzeq] at h0
        simp only [emb276] at h0
        linarith [h0]
      have hsum0' : (x' : ℤ) + (y' : ℤ) = 2 * (z' : ℤ) := by
        have h0 := congrFun hs.2 0
        simp only [Pi.add_apply] at h0
        rw [← hxeq', ← hyeq', ← hzeq'] at h0
        simp only [emb276] at h0
        linarith [h0]
      obtain ⟨h1, h2⟩ := (D276_ap_and_carry 5).1 x hx y hy z hz hsum0
      obtain ⟨h1', h2'⟩ := (D276_ap_and_carry 5).1 x' hx' y' hy' z' hz' hsum0'
      have hccz : emb276 z = emb276 z' := by rw [hzeq, hzeq']; exact heq
      have hcc : z = z' := emb276_inj276 hccz
      rw [← hxeq, ← hyeq, ← hzeq, ← hxeq', ← hyeq', ← hzeq', h1, h2, h1', h2', hcc]
    · intro z hz
      have hz' : z ∈ (D276 5).image emb276 := hz
      obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp hz'
      refine ⟨(emb276 c, emb276 c, emb276 c), ?_, hceq⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨Finset.mem_image.mpr ⟨c, hc, rfl⟩,
        Finset.mem_image.mpr ⟨c, hc, rfl⟩,
        Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩, rfl⟩
  rw [hcard, card_A276]

theorem not_many_A276 :
    ¬ ManyPropsWeak (1 / 4) ⟨1, Ns276, A276⟩ := by
  intro h
  have hdens265 : density265 ⟨1, Ns276, A276⟩ = 32 / 243 := density_A276
  unfold ManyPropsWeak at h
  rw [hdens265, card_A276, midCount_A276] at h
  norm_num at h

/-! ## §C. Fourier domination for `A276` in `ZMod 487` -/

/-- `ζ = exp(2πi/487)`. -/
noncomputable def zeta276 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 487)

theorem zeta276_pow : zeta276 ^ 487 = 1 :=
  (Complex.isPrimitiveRoot_exp 487 (by norm_num)).pow_eq_one

/-- The standard character of `ZMod 487`. -/
noncomputable def psi276 : AddChar (ZMod 487) ℂ :=
  AddChar.zmodChar 487 zeta276_pow

theorem psi276_apply_nat {n : ℕ} (hn : n < 487) :
    psi276 ((n : ZMod 487)) = zeta276 ^ n := by
  have h := AddChar.zmodChar_apply' zeta276_pow n
  simpa [psi276] using h

theorem zeta276_pow_eq_exp276 (k : ℕ) :
    zeta276 ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / 487 : ℝ) : ℂ) * Complex.I) := by
  unfold zeta276
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem zeta276_im276 (k : ℕ) :
    (zeta276 ^ k).im = Real.sin (2 * Real.pi * (k : ℝ) / 487) := by
  rw [zeta276_pow_eq_exp276]
  simp only [Complex.exp_ofReal_mul_I_im]

theorem zeta276_im_pos276 {k : ℕ} (hk0 : k ≠ 0) (hk : 2 * Real.pi * (k : ℝ) / 487 < Real.pi) :
    0 < (zeta276 ^ k).im := by
  rw [zeta276_im276]
  apply Real.sin_pos_of_pos_of_lt_pi _ hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hkR) (by norm_num)

theorem arg_lt_pi276 {k : ℕ} (hk : k ≤ 243) (hk0 : k ≠ 0) :
    2 * Real.pi * (k : ℝ) / 487 < Real.pi := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 487)]
  have hkR : (k : ℝ) ≤ 243 := by exact_mod_cast hk
  have hπ := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hkR hπ.le
  linarith [hmul, hπ]

theorem zeta276_ne_one276 : zeta276 ≠ 1 := by
  intro h
  have hpos := zeta276_im_pos276 (k := 1) (by norm_num)
    (arg_lt_pi276 (k := 1) (by norm_num) (by norm_num))
  have h1 : (zeta276 ^ 1).im = 0 := by rw [h]; simp
  simp only [pow_one] at hpos h1
  linarith [hpos, h1]

theorem zeta276_sq_ne_one276 : zeta276 ^ 2 ≠ 1 := by
  intro h
  have hpos := zeta276_im_pos276 (k := 2) (by norm_num)
    (arg_lt_pi276 (k := 2) (by norm_num) (by norm_num))
  have h1 : (zeta276 ^ 2).im = 0 := by rw [h]; simp
  linarith [hpos, h1]

theorem zeta276_ne_zero276 : zeta276 ≠ 0 := by
  intro h
  have hpos := zeta276_im_pos276 (k := 1) (by norm_num)
    (arg_lt_pi276 (k := 1) (by norm_num) (by norm_num))
  have h1 : (zeta276 ^ 1).im = 0 := by rw [h]; simp
  simp only [pow_one] at hpos h1
  linarith [hpos, h1]

theorem norm_zeta276 : ‖zeta276‖ = 1 := by
  have hz : zeta276 = Complex.exp (((2 * Real.pi / 487 : ℝ) : ℂ) * Complex.I) := by
    have h := zeta276_pow_eq_exp276 1
    simpa using h
  rw [hz, Complex.norm_exp]
  simp

theorem psi276_one276 : psi276 1 = zeta276 := by
  have h := psi276_apply_nat (n := 1) (by norm_num)
  simpa using h

theorem psi276_ne_zero276 : psi276 ≠ 0 := by
  intro h
  have h1 : psi276 1 = zeta276 := psi276_one276
  have h0 : psi276 1 = 1 := by rw [h]; simp
  rw [h1] at h0
  exact zeta276_ne_one276 h0

theorem neg_psi276_ne_zero276 : -psi276 ≠ 0 := by
  intro h
  have h1 : (-psi276) 1 = (psi276 1)⁻¹ := AddChar.map_neg_eq_inv psi276 1
  have h0 : (-psi276) 1 = 1 := by rw [h]; simp
  rw [h1, psi276_one276] at h0
  exact zeta276_ne_one276 (inv_eq_one.mp h0)

theorem psi276_ne_neg_psi276276 : psi276 ≠ -psi276 := by
  intro h
  have h1 : psi276 1 = (-psi276) 1 := congrArg (fun ψ : AddChar (ZMod 487) ℂ => ψ 1) h
  rw [AddChar.neg_apply, AddChar.map_neg_eq_inv, psi276_one276] at h1
  have hmul : zeta276 * zeta276 = zeta276 * zeta276⁻¹ :=
    congrArg (fun z => zeta276 * z) h1
  rw [mul_inv_cancel₀ zeta276_ne_zero276] at hmul
  exact zeta276_sq_ne_one276 (by rw [pow_two]; exact hmul)

/-- Chord formula: `‖1 + exp(iθ)‖ = 2|cos(θ/2)|`. -/
theorem norm_one_add_exp276 (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * |Real.cos (θ / 2)| := by
  have hsq : ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2
      = (2 * |Real.cos (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2)
      rwa [show (2 : ℝ) * (θ / 2) = θ by ring] at h
    rw [mul_pow, sq_abs]
    linear_combination Real.cos_sq_add_sin_sq θ + 2 * h2
  calc ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖
      = Real.sqrt (‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((2 * |Real.cos (θ / 2)|) ^ 2) := by rw [hsq]
    _ = 2 * |Real.cos (θ / 2)| := Real.sqrt_sq (by positivity)

/-- Character sum factorisation over the recursive digit set. -/
theorem sum_D276_pow (η : ℂ) (m : ℕ) :
    ∑ n ∈ D276 m, η ^ n = ∏ j ∈ Finset.range m, (1 + η ^ (3 ^ j)) := by
  induction m with
  | zero => simp [D276_zero]
  | succ m ih =>
    rw [D276_succ, Finset.sum_union (D276_disjoint_succ m),
      Finset.sum_image (s := D276 m) (g := (· + 3 ^ m)) (f := fun n => η ^ n)
        (fun a _ b _ hab => by
          have hab2 : a + 3 ^ m = b + 3 ^ m := hab
          omega)]
    have hterm : ∀ n ∈ D276 m, η ^ (n + 3 ^ m) = η ^ n * η ^ (3 ^ m) :=
      fun n _ => pow_add η n (3 ^ m)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ih, Finset.prod_range_succ]
    ring

/-- Product lower bound: `Π_{j<5} cos(π·3^j/487) ≥ 0.84`. -/
theorem prod_one_sub_ge276 {m : ℕ} {ε : ℕ → ℝ}
    (hε : ∀ j ∈ Finset.range m, 0 ≤ ε j ∧ ε j ≤ 1) :
    1 - ∑ j ∈ Finset.range m, ε j ≤ ∏ j ∈ Finset.range m, (1 - ε j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun j hj => hε j (Finset.mem_range.mpr
      (lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self m))))
    have hεm := hε m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hSumnn : 0 ≤ ∑ j ∈ Finset.range m, ε j :=
      Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.mpr
        (lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self m)))).1
    have hprodnn : 0 ≤ ∏ j ∈ Finset.range m, (1 - ε j) :=
      Finset.prod_nonneg fun j hj => by
        have hj' := hε j (Finset.mem_range.mpr
          (lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self m)))
        linarith [hj'.2]
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    by_cases hsum_le : (∑ j ∈ Finset.range m, ε j) ≤ 1
    · have hfactor := mul_le_mul_of_nonneg_right ih' (show (0 : ℝ) ≤ 1 - ε m by linarith [hεm.2])
      have hexpand : (1 - ∑ j ∈ Finset.range m, ε j) * (1 - ε m)
          = 1 - (∑ j ∈ Finset.range m, ε j + ε m)
            + (∑ j ∈ Finset.range m, ε j) * ε m := by ring
      have hnn : 0 ≤ (∑ j ∈ Finset.range m, ε j) * ε m :=
        mul_nonneg hSumnn hεm.1
      linarith [hfactor, hexpand, hnn]
    · push Not at hsum_le
      have hnn : (0 : ℝ) ≤ (∏ j ∈ Finset.range m, (1 - ε j)) * (1 - ε m) :=
        mul_nonneg hprodnn (by linarith [hεm.2])
      linarith [hsum_le, hεm.1, hnn]

theorem prod_cos_lower276 :
    (21 / 25 : ℝ) ≤ ∏ j ∈ Finset.range 5, Real.cos (Real.pi * (3 : ℝ) ^ j / 487) := by
  have hε_le_one : ∀ j ∈ Finset.range 5,
      (Real.pi * (3 : ℝ) ^ j / 487) ^ 2 / 2 ≤ 1 := by
    intro j hj
    have hj4 : j ≤ 4 := by
      have := Finset.mem_range.mp hj; omega
    have h3j : (3 : ℝ) ^ j ≤ 81 := by
      calc (3 : ℝ) ^ j ≤ (3 : ℝ) ^ 4 :=
            pow_le_pow_right₀ (by norm_num) hj4
        _ = 81 := by norm_num
    have hle : Real.pi * (3 : ℝ) ^ j / 487 ≤ 1 := by
      rw [div_le_one (by norm_num : (0 : ℝ) < 487)]
      calc Real.pi * (3 : ℝ) ^ j ≤ (63 / 20) * 81 :=
            mul_le_mul (by linarith [Real.pi_lt_d2.le] : Real.pi ≤ 63 / 20) h3j
              (by positivity) (by norm_num)
        _ ≤ 487 := by norm_num
    have hnn : (0 : ℝ) ≤ Real.pi * (3 : ℝ) ^ j / 487 := by positivity
    have hsq1 : (Real.pi * (3 : ℝ) ^ j / 487) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hnn hle 2
    linarith [hsq1]
  have hprod1 : ∏ j ∈ Finset.range 5, (1 - (Real.pi * (3 : ℝ) ^ j / 487) ^ 2 / 2)
      ≤ ∏ j ∈ Finset.range 5, Real.cos (Real.pi * (3 : ℝ) ^ j / 487) :=
    Finset.prod_le_prod₀
      (fun j hj => by have h := hε_le_one j hj; linarith)
      (fun j _ => Real.one_sub_sq_div_two_le_cos)
  have hprod2 := prod_one_sub_ge276 (m := 5)
    (ε := fun j => (Real.pi * (3 : ℝ) ^ j / 487) ^ 2 / 2)
    (fun j hj => ⟨by positivity, hε_le_one j hj⟩)
  have hsumε : ∑ j ∈ Finset.range 5, (Real.pi * (3 : ℝ) ^ j / 487) ^ 2 / 2 ≤ 4 / 25 := by
    calc ∑ j ∈ Finset.range 5, (Real.pi * (3 : ℝ) ^ j / 487) ^ 2 / 2
        ≤ ∑ j ∈ Finset.range 5, ((63 / 20) * (3 : ℝ) ^ j / 487) ^ 2 / 2 := by
          apply Finset.sum_le_sum
          intro j _
          have hb : Real.pi * (3 : ℝ) ^ j / 487 ≤ (63 / 20) * (3 : ℝ) ^ j / 487 := by
            gcongr <;>
              nlinarith [Real.pi_lt_d2.le,
                pow_nonneg (show (0 : ℝ) ≤ (3 : ℝ) by norm_num) j]
          have hnn : (0 : ℝ) ≤ Real.pi * (3 : ℝ) ^ j / 487 := by positivity
          have hsq := pow_le_pow_left₀ hnn hb 2
          linarith [hsq]
      _ ≤ 4 / 25 := by norm_num [Finset.sum_range_succ]
  linarith [hprod1, hprod2, hsumε]

/-- The cast of `A276` in `ZMod 487`. -/
def S276 : Finset (ZMod 487) := A276.image (castP276 487)

theorem card_S276 : S276.card = 32 := by
  unfold S276
  rw [card_castP276 A276_subset_box276 (by norm_num [Ns276]), card_A276]

theorem S276_nonempty : S276.Nonempty := by
  rw [← Finset.card_pos, card_S276]
  norm_num

theorem S276_eq_D276_image :
    S276 = (D276 5).image (fun n => ((n + 1 : ℕ) : ZMod 487)) := by
  unfold S276 A276
  rw [Finset.image_image]
  congr 1

/-- Lower bound `0.84 ≤ ‖μ̂_{S276} (-ψ)‖` on the standard character. -/
theorem norm_fourier_neg_psi_ge276 :
    (21 / 25 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S276) (-psi276)‖ := by
  have hsum : ∑ x ∈ S276, (starRingEnd ℂ) ((-psi276) x)
      = ∑ x ∈ S276, psi276 x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
      Complex.conj_conj]
  have hsumS : ∑ x ∈ S276, psi276 x
      = zeta276 * ∏ j ∈ Finset.range 5, (1 + zeta276 ^ (3 ^ j)) := by
    have hinj : ∀ a ∈ D276 5, ∀ b ∈ D276 5,
        ((a + 1 : ℕ) : ZMod 487) = ((b + 1 : ℕ) : ZMod 487) → a = b := by
      intro a ha b hb hab
      have ha243 : a < 243 := by
        have h := D276_bound 5 ha
        norm_num at h
        exact h
      have hb243 : b < 243 := by
        have h := D276_bound 5 hb
        norm_num at h
        exact h
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (show a + 1 < 487 by omega),
        ZMod.val_natCast_of_lt (show b + 1 < 487 by omega)] at hval
      omega
    rw [S276_eq_D276_image, Finset.sum_image hinj, ← sum_D276_pow zeta276 5,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn243 : n < 243 := by
      have h := D276_bound 5 hn
      norm_num at h
      exact h
    rw [psi276_apply_nat (show n + 1 < 487 by omega), pow_succ']
  have hcoeff : fourierCoeff (densityOfSubset S276) (-psi276)
      = ((S276.card : ℂ))⁻¹ * (zeta276 * ∏ j ∈ Finset.range 5, (1 + zeta276 ^ (3 ^ j))) := by
    rw [fourierCoeff_densityOfSubset_apply S276_nonempty, hsum, hsumS]
  have hnormprod : ‖∏ j ∈ Finset.range 5, (1 + zeta276 ^ (3 ^ j))‖
      = 32 * ∏ j ∈ Finset.range 5, Real.cos (Real.pi * (3 : ℝ) ^ j / 487) := by
    rw [norm_prod]
    have hfactor : ∀ j ∈ Finset.range 5,
        ‖(1 : ℂ) + zeta276 ^ (3 ^ j)‖
          = 2 * Real.cos (Real.pi * (3 : ℝ) ^ j / 487) := by
      intro j hj
      have hj4 : j ≤ 4 := by
        have := Finset.mem_range.mp hj; omega
      have h3j : ((3 ^ j : ℕ) : ℝ) = (3 : ℝ) ^ j := by push_cast; ring
      have hexp : zeta276 ^ (3 ^ j)
          = Complex.exp (((2 * Real.pi * (3 : ℝ) ^ j / 487 : ℝ) : ℂ) * Complex.I) := by
        rw [zeta276_pow_eq_exp276 (3 ^ j), h3j]
      rw [hexp, norm_one_add_exp276]
      have hθ : (2 * Real.pi * (3 : ℝ) ^ j / 487) / 2
          = Real.pi * (3 : ℝ) ^ j / 487 := by ring
      rw [hθ]
      have hcosnn : 0 ≤ Real.cos (Real.pi * (3 : ℝ) ^ j / 487) := by
        have h3jle : (3 : ℝ) ^ j ≤ 81 := by
          calc (3 : ℝ) ^ j ≤ (3 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hj4
            _ = 81 := by norm_num
        have hπ := Real.pi_pos
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · have : (0 : ℝ) ≤ Real.pi * (3 : ℝ) ^ j / 487 := by positivity
          linarith [this, Real.pi_pos]
        · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 487)]
          have hmul := mul_le_mul_of_nonneg_left h3jle Real.pi_pos.le
          linarith [hmul, Real.pi_pos]
      rw [abs_of_nonneg hcosnn]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]; norm_num
  rw [hcoeff, card_S276]
  have h32 : ‖(((32 : ℕ) : ℂ))⁻¹‖ = (1 / 32 : ℝ) := by simp
  have hnorm : ‖(((32 : ℕ) : ℂ))⁻¹
      * (zeta276 * ∏ j ∈ Finset.range 5, (1 + zeta276 ^ (3 ^ j)))‖
      = ∏ j ∈ Finset.range 5, Real.cos (Real.pi * (3 : ℝ) ^ j / 487) := by
    rw [norm_mul, norm_mul, hnormprod, norm_zeta276, h32]
    ring
  rw [hnorm]
  exact prod_cos_lower276

/-- **Domination holds for the counterexample, yet Many(1/4) fails.** -/
theorem dom276 :
    compFourth S276 (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S276 (1 / 4 : ℝ) := by
  have hcomp16 := sixteen_mul_compFourth_le263 S276
  have hparseval : (∑ ψ : AddChar (ZMod 487) ℂ,
      ‖fourierCoeff (densityOfSubset S276) ψ‖ ^ 2) = 487 / 32 := by
    rw [sum_norm_fourierCoeff_density_sq127 S276_nonempty, card_S276]
    have hcard : (Fintype.card (ZMod 487) : ℝ) = 487 := by
      exact_mod_cast ZMod.card 487
    rw [hcard]; norm_num
  have hcomp_le : compFourth S276 (1 / 4 : ℝ) ≤ 487 / 512 := by
    have hsub_le : (∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod 487) ℂ =>
          ¬ (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S276) ψ‖),
        ‖fourierCoeff (densityOfSubset S276) ψ‖ ^ 2)
        ≤ ∑ ψ : AddChar (ZMod 487) ℂ,
          ‖fourierCoeff (densityOfSubset S276) ψ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun ψ _ _ => pow_nonneg (norm_nonneg _) 2)
    linarith [hcomp16, hsub_le, hparseval]
  have hnormψ : (21 / 25 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S276) psi276‖ := by
    have hneg := fourierCoeff_densityOfSubset_neg S276_nonempty psi276
    have hnormeq : ‖fourierCoeff (densityOfSubset S276) (-psi276)‖
        = ‖fourierCoeff (densityOfSubset S276) psi276‖ := by
      rw [hneg, Complex.norm_conj]
    rw [← hnormeq]
    exact norm_fourier_neg_psi_ge276
  have hspec_ge : 1 + 2 * (21 / 25 : ℝ) ^ 4 ≤ specFourth S276 (1 / 4 : ℝ) := by
    unfold specFourth
    have hsub3 : ({0, psi276, -psi276} : Finset (AddChar (ZMod 487) ℂ))
        ⊆ Finset.univ.filter
          (fun ψ : AddChar (ZMod 487) ℂ =>
            (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S276) ψ‖) := by
      intro ψ hψ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ ψ, ?_⟩
      rcases hψ with rfl | rfl | rfl
      · rw [fourierCoeff_densityOfSubset_zero S276_nonempty]
        norm_num
      · linarith [hnormψ]
      · linarith [norm_fourier_neg_psi_ge276]
    have hsum3 := Finset.sum_le_sum_of_subset_of_nonneg hsub3
      (s := {0, psi276, -psi276})
      (t := Finset.univ.filter
        (fun ψ : AddChar (ZMod 487) ℂ =>
          (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S276) ψ‖))
      (f := fun ψ => ‖fourierCoeff (densityOfSubset S276) ψ‖ ^ 4)
      (fun ψ _ _ => pow_nonneg (norm_nonneg _) 4)
    have h0not : (0 : AddChar (ZMod 487) ℂ) ∉ ({psi276, -psi276} :
        Finset (AddChar (ZMod 487) ℂ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => psi276_ne_zero276 h.symm,
        fun h => neg_psi276_ne_zero276 h.symm⟩
    have hψnot : psi276 ∉ ({-psi276} : Finset (AddChar (ZMod 487) ℂ)) := by
      simp only [Finset.mem_singleton]
      exact psi276_ne_neg_psi276276
    rw [Finset.sum_insert h0not, Finset.sum_insert hψnot, Finset.sum_singleton] at hsum3
    have ht0 : ‖fourierCoeff (densityOfSubset S276) (0 : AddChar (ZMod 487) ℂ)‖ ^ 4 = 1 := by
      rw [fourierCoeff_densityOfSubset_zero S276_nonempty]
      norm_num
    have htψ : (21 / 25 : ℝ) ^ 4
        ≤ ‖fourierCoeff (densityOfSubset S276) psi276‖ ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hnormψ 4
    have htneg : (21 / 25 : ℝ) ^ 4
        ≤ ‖fourierCoeff (densityOfSubset S276) (-psi276)‖ ^ 4 :=
      pow_le_pow_left₀ (by norm_num) norm_fourier_neg_psi_ge276 4
    linarith [hsum3, ht0, htψ, htneg]
  have hnum : (487 : ℝ) / 512 < (1 / 2) * (1 + 2 * (21 / 25 : ℝ) ^ 4) := by norm_num
  linarith [hcomp_le, hspec_ge, hnum]

/-- **Counterexample package**: domination at `η=1/4` for `S276`,
in the RothInput regime (`μ ≤ 1/2`, `μ|A| > 2`), but
`¬ManyPropsWeak (1/4)`.  Hence dom⇒Many(1/4) is false. -/
theorem dom_not_many276 :
    compFourth S276 (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S276 (1 / 4 : ℝ) ∧
    density261 A276 (box261 Ns276) ≤ 1 / 2 ∧
    2 < density261 A276 (box261 Ns276) * (A276.card : ℝ) ∧
    ¬ ManyPropsWeak (1 / 4) ⟨1, Ns276, A276⟩ :=
  ⟨dom276, density_A276_le_half276, density_mul_card_A276_gt_two276,
    not_many_A276⟩

/-! ## §D. ¬dom successor, amended field, remaining input -/

/-- **¬dom case**: Sub293 off-spec gain (`3α`) at `S = cast(A)` in
`ZMod p`, together with a genuine `StepProps275` successor (Sub351
sign-character route; modulo record signs).  The general Bohr gain
alone does not package — see report — so the successor is Sub351's. -/
theorem not_dom_gain_step275276 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    (∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      3 * (((A.image (castP276 p)).card : ℝ) / (Fintype.card (ZMod p) : ℝ))
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x) ∧
    (∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, -, -, -, -, -, -, hdens3, -⟩ :=
    sanders_step_offspec263 hSne hnd
  exact ⟨⟨D', ρ', x, hdens3⟩,
    exists_step275_of_config275 hC10 hCd2 hCr hd0 hsub hdens⟩

/-- **Amended rank-1 field `Rank1Needed276`**: `Rank1Needed271`
shape (μ ≤ 1/2, μ|A| > 2, Many at κ=1/4) with the successor amended
to `StepProps275` (density `(1/4)μ`, Sub351). -/
def Rank1Needed276 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **`hRank1Needed276`**: amended field, modulo only the record
sign hypotheses `0 ≤ C10, Cd2, Cr`.  Proof is the successor branch
(Sub351 `exists_step275_of_config275`, available in all regimes);
the Many branch is not needed and, by §B–§C, cannot in general be
proved from domination. -/
theorem hRank1Needed276 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    Rank1Needed276 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens _ _
  exact Or.inr (exists_step275_of_config275 hC10 hCd2 hCr hd0 hsub hdens)

/-- **Exactly-listed remaining input for `Rank1Needed271`**:
a genuine `StepProps269` successor (density `(1+1/1024)μ`) in the
non-diagonal `μ ≤ 1/2` regime.  Neither dom⇒Many(1/4) (false, §C)
nor the Sub293 general Bohr gain (packaging gap, report §3)
supplies it. -/
def Step269Input276 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- `Rank1Needed271` (hence `RothInput271`) modulo exactly
`Step269Input276`. -/
theorem hRank1Needed271_of_step269input276 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    (hstep : Step269Input276 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)) :
    Rank1Needed271 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens hμle
  by_cases hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
  · exact Or.inl (many14_of_small271 hsmall)
  · exact Or.inr (hstep hd0 hsub hdens hμle (not_le.mp hsmall))

/-- Final-arith shift for the amended successor (Sub351). -/
theorem kmExponent12_shift276 {K63 : ℕ} :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      Erdos787Analytic.Sub335Exponent.totalLossS272 K63 40 (d0 + 2)
        ≤ C * ((d0 + 2) + 2) ^ 12 :=
  Erdos787Analytic.Sub351Rank1Form.kmExponent12_shift275

/-- Final-arith shift for Many at κ = 1/4 (Sub329). -/
theorem D_add_two276 {D : ℝ} (hD : 2 ≤ D) : D + 2 ≤ 2 * D ^ 12 :=
  Erdos787Analytic.Sub329Rank1Fix.D_add_two_le271 hD

end Erdos787Analytic.Sub357RothInput

#print axioms Erdos787Analytic.Sub357RothInput.midCount_eq_zmod276
#print axioms Erdos787Analytic.Sub357RothInput.dichotomy_at_prime276
#print axioms Erdos787Analytic.Sub357RothInput.midCount_A276
#print axioms Erdos787Analytic.Sub357RothInput.not_many_A276
#print axioms Erdos787Analytic.Sub357RothInput.norm_fourier_neg_psi_ge276
#print axioms Erdos787Analytic.Sub357RothInput.dom276
#print axioms Erdos787Analytic.Sub357RothInput.dom_not_many276
#print axioms Erdos787Analytic.Sub357RothInput.not_dom_gain_step275276
#print axioms Erdos787Analytic.Sub357RothInput.hRank1Needed276
#print axioms Erdos787Analytic.Sub357RothInput.hRank1Needed271_of_step269input276
