import Erdos787Analytic.Sub252MainTerm
import Erdos787Analytic.Sub254SummedIntMid
import Erdos787Analytic.Sub537Km492

/-!
# Sub498 (dyadic support for the WeightedAt KM proof) — dyadic equidistribution
`⇒` an `intPairCount` lower bound, with the exact stall input isolated

Scratch only: `C:\Temp\opencode\sub498_dyadic.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub567Dyadic`.  Verify from
`C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub498_dyadic.lean` (retry once). No `sorry`.
No file in `proofs/` is edited.

## Exact in-tree interfaces read (and what they actually say)

* **`intPairCount`** (`Sub252MainTerm`, def at :78-79):
  `intPairCount X A = #{(a,b) ∈ A² : a+b ∈ X.image (·+·)}` (real cast),
  i.e. ordered pairs `(a,b) ∈ A²` whose midpoint `(a+b)/2` lies in `X`;
  diagonal pairs `(a,a)` are included.  For `X = A` this is the integer
  midpoint-triple count of `A` (the ℤ form of `P40`/`PInt`).
* **Sub254SummedIntMid**: its headline statement `SummedIntMid251` is a
  `ZMod p` class-summed statement (Sub251 def), *not* a dyadic-interval
  equidistribution theorem.  The usable ℤ interval input proved there is
  `interval_midpoint_ge254`:
  `|A|²/2 − (|I|−|A|)·|I| ≤ PInt170 A` for `A ⊆ I = [l,r]`, and its
  corollary `interval_midpoint_density_ge_3q254`: density `≥ 3/4` in `I`
  gives `|A|²/18 ≤ PInt170 A`.  (Positive only for density `> √3−1`.)
  This is the "interval-host" dense regime; it is used in §3 below for
  the concentrated (success) branch, not for stall.
* **Sub251SummedEquid**: defines `intMid251`/`SummedIntMid251` and proves
  the exact reduction `P40(Tr_C) = IntMid_{γ₁}(Tr_C)` and the conditional
  summed bound with `c = 1/256`; it contains no dyadic interval density
  hypothesis.
* **Sub148DyadicChain**: the dyadic *characters* `ψⱼ = γ/2ʲ` in `ZMod p`
  and the traced Bohr chain `Bᵢ`; it contains no dyadic interval in `ℤ`
  and no equidistribution-of-intervals statement.  (Its role here is
  only to *not* be mistaken for an interval dyadic chain.)
* **Sub537Km492** (`dyadic_descent492`, `dyadic_density492`,
  `dyadic_bad_interval492`, `countIn492`): halving repeatedly, keeping
  the denser half, density is *preserved* (not doubled): for
  `A ⊆ [0,2^m)` some dyadic `[b,b+2^{m−t})` has
  `|A| ≤ 2^t · |A ∩ [b,b+2^{m−t})|`.  §4 below re-exports this as
  `exists_dyadic_block_density_ge498`: at *every* scale `s ≤ t` there is
  a dyadic block of density `≥ γz` (mass `≥ |A|/2^{t−s}`).
* **Sub201FinalG**: contains no use of Sub254 at all; it is the
  `hostMaxOfHost200` final bound via `Sub200Close`.  The interval-host
  dense input in that lineage is the Sub170/Sub254 interval lemma above
  (density `≥ 9/10` resp. `≥ 3/4`), used in §3.

## What is proved here

Let `A ⊆ [0,2^t)` (so `γz := |A|/2^t`, `M+1 = 2^t` points; this is the
prompt's `[0,M]`, `M = 2^t`, after padding by one point) and
`r(z) = #{a ∈ A : 2z−a ∈ A}`.

1. **Exact identities** (`sum_r498_eq_intPair498`,
   `sum_r498_Ico_eq_evenPairs498`): `intPairCount A A = Σ_{z∈A} r(z)`,
   and `Σ_{z∈[0,2^t)} r(z) = #{(a,b) ∈ A² : a+b even}`.
   The same-parity Cauchy bound (`evenPairs_ge498`, unconditional, no
   parity equidistribution needed) gives
   `Σ_z r(z) = |A_even|² + |A_odd|² ≥ |A|²/2`.
2. **Main conditional theorem** (`dyadic_intPair498`): under the
   per-dyadic-fiber *midpoint equidistribution* stall input
   `MidEquid498 A t s γz` — for every dyadic fiber
   `J = {z ∈ [0,2^t) : z.toNat / 2^s = k}` (the dyadic block
   `[k·2^s,(k+1)·2^s)`),
   `Σ_{z∈A∩J} r(z) ≥ (γz/4)·Σ_{z∈J} r(z)` —
   one gets `γz·|A|²/8 ≤ intPairCount A A`, with the explicit constant
   `1/8 = (1/4)·(1/2)`: the `1/4` is the fraction in `MidEquid498`
   (random expectation is `γz/2` after the parity factor, so this has
   factor-2 slack), the `1/2` is the unconditional same-parity mass.
3. **Concentrated branch** (`intPair_ge_of_dense_dyadic_block498`):
   a dyadic block `J` (any `b`, size `2^s`) with density `≥ 3/4` gives
   `|A∩J|²/18 ≤ intPairCount A A` (Sub254 interval lemma +
   `PInt170(A∩J) ≤ intPairCount A A`); corollary
   `intPair_ge_of_dense_dyadic_block_mass498`: if moreover
   `γz·|A|² ≤ |A∩J|²` then `γz·|A|²/18 ≤ intPairCount A A`.
4. **Descent lemma** (`exists_dyadic_block_density_ge498`, §4): the
   Sub537 descent, in density form `dens ≥ γz` at every scale.

## Honest flag (the exact gap between density stall and `MidEquid498`)

`MidEquid498` is *not* proved here from the density bounds
`γz ≤ dens_J ≤ 1/2` on dyadic `J` with `|J| ≥ J0`: those bounds control
`Σ_{z∈J} r(z)` at large scale (via arbitrary-interval containment) and
the within-`J0`-block *masses* of `A`, but the fraction
`Σ_{z∈A∩J} r(z) / Σ_{z∈J} r(z)` is a fine-scale correlation between
`r` and `A∩J` inside `J0`-blocks, which block averaging at scales
`≥ J0` does not control (the `L²`/Cauchy transfer loses a factor
`γz^{−1/2}` per block; see the `.md`).  Descent-path information alone
(Sub537, §4) gives one dense-enough block per scale, not all fibers.
So the sibling WeightedAt proof must supply `MidEquid498` from its
stall/Fourier equidistribution input (or in the concentrated branch
use §3); §2 isolates precisely the statement needed, with no hidden
density hypothesis.  In particular the frequently-quoted form
"`∀ dyadic J, |J| ≥ J0 ⇒ dens_J ≥ γz/2` (false for empty intervals
unless restricted to mass-carrying `J`)" is *not* assumed here.
-/

namespace Erdos787Analytic.Sub567Dyadic

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-! ## §1. The midpoint representation function and exact identities -/

/-- `r498 A z = #{a ∈ A : 2z−a ∈ A}` (ordered pairs with midpoint `z`). -/
def r498 (A : Finset ℤ) (z : ℤ) : ℕ :=
  (A.filter (fun a => 2 * z - a ∈ A)).card

/-- **`intPairCount A A = Σ_{z∈A} r498 A z`** (`sum_r498_eq_intPair498`):
grouping integer midpoint triples by their midpoint. -/
theorem sum_r498_eq_intPair498 (A : Finset ℤ) :
    (∑ z ∈ A, (r498 A z : ℝ)) = Sub252MainTerm.intPairCount A A := by
  classical
  have hcard : (A.sigma (fun z => A.filter (fun a => 2 * z - a ∈ A))).card
      = ((A ×ˢ A).filter
          (fun p => p.1 + p.2 ∈ A.image (fun z => z + z))).card := by
    refine Finset.card_bij (fun x _ => (x.2, 2 * x.1 - x.2)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨z, a⟩ := x
      rw [Finset.mem_sigma] at hx
      obtain ⟨hz, ha⟩ := hx
      rw [Finset.mem_filter] at ha
      obtain ⟨haA, hm⟩ := ha
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨haA, hm⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
      show z + z = a + (2 * z - a)
      omega
    · intro x _ y _ hxy
      obtain ⟨z, a⟩ := x
      obtain ⟨z', a'⟩ := y
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hzz : z = z' := by omega
      subst hzz
      subst h1
      rfl
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨ha, hb⟩, hsum⟩ := hp
      obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hsum
      refine ⟨⟨z, p.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        refine ⟨hz, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨ha, ?_⟩
        have h2 : 2 * z - p.1 = p.2 := by omega
        rw [h2]
        exact hb
      · show (p.1, 2 * z - p.1) = p
        exact Prod.ext rfl (by omega)
  rw [Finset.card_sigma] at hcard
  unfold Sub252MainTerm.intPairCount r498
  exact_mod_cast hcard

/-- **Total midpoint mass = even-sum pairs**
(`sum_r498_Ico_eq_evenPairs498`): for `A ⊆ [0,2^t)`,
`Σ_{z∈[0,2^t)} r498 A z = #{(a,b) ∈ A² : Even (a+b)}` in `ℕ`. -/
theorem sum_r498_Ico_eq_evenPairs498 {t : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ)) :
    (∑ z ∈ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ), r498 A z)
      = ((A ×ˢ A).filter (fun p => Even (p.1 + p.2))).card := by
  classical
  have hcard : ((Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ)).sigma
        (fun z => A.filter (fun a => 2 * z - a ∈ A))).card
      = ((A ×ˢ A).filter (fun p => Even (p.1 + p.2))).card := by
    refine Finset.card_bij (fun x _ => (x.2, 2 * x.1 - x.2)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨z, a⟩ := x
      rw [Finset.mem_sigma] at hx
      obtain ⟨-, ha⟩ := hx
      rw [Finset.mem_filter] at ha
      obtain ⟨haA, hm⟩ := ha
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨haA, hm⟩, ?_⟩
      show Even (a + (2 * z - a))
      have he : a + (2 * z - a) = z + z := by omega
      rw [he]
      exact ⟨z, rfl⟩
    · intro x _ y _ hxy
      obtain ⟨z, a⟩ := x
      obtain ⟨z', a'⟩ := y
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hzz : z = z' := by omega
      subst hzz
      subst h1
      rfl
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨ha, hb⟩, heven⟩ := hp
      obtain ⟨k, hk⟩ := heven
      have haI := hA ha
      have hbI := hA hb
      rw [Finset.mem_Ico] at haI hbI
      have hkI : k ∈ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ) := by
        rw [Finset.mem_Ico]
        constructor <;> omega
      refine ⟨⟨k, p.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        refine ⟨hkI, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨ha, ?_⟩
        have h2 : 2 * k - p.1 = p.2 := by omega
        rw [h2]
        exact hb
      · show (p.1, 2 * k - p.1) = p
        exact Prod.ext rfl (by omega)
  rw [Finset.card_sigma] at hcard
  exact hcard

/-- **Same-parity mass** (`evenPairs_ge498`): unconditionally,
`|A|²/2 ≤ #{(a,b) ∈ A² : a+b even}` (Cauchy on the two parity classes). -/
theorem evenPairs_ge498 (A : Finset ℤ) :
    (A.card : ℝ) ^ 2 / 2
      ≤ (((A ×ˢ A).filter (fun p => Even (p.1 + p.2))).card : ℝ) := by
  classical
  set E := A.filter (fun x => Even x) with hEdef
  set O := A.filter (fun x => ¬ Even x) with hOdef
  have hE : ∀ a : ℤ, a ∈ E ↔ a ∈ A ∧ Even a := by
    intro a
    simp [hEdef]
  have hO : ∀ a : ℤ, a ∈ O ↔ a ∈ A ∧ ¬ Even a := by
    intro a
    simp [hOdef]
  have hEq : (A ×ˢ A).filter (fun p => Even (p.1 + p.2))
      = (E ×ˢ E) ∪ (O ×ˢ O) := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hev⟩
      rw [Int.even_add] at hev
      by_cases hea : Even a
      · exact Or.inl ⟨(hE a).mpr ⟨ha, hea⟩, (hE b).mpr ⟨hb, hev.mp hea⟩⟩
      · have hob : ¬ Even b := fun hb2 => hea (hev.mpr hb2)
        exact Or.inr ⟨(hO a).mpr ⟨ha, hea⟩, (hO b).mpr ⟨hb, hob⟩⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · obtain ⟨haA, hea⟩ := (hE a).mp ha
        obtain ⟨hbA, heb⟩ := (hE b).mp hb
        exact ⟨⟨haA, hbA⟩, hea.add heb⟩
      · obtain ⟨haA, hea⟩ := (hO a).mp ha
        obtain ⟨hbA, heb⟩ := (hO b).mp hb
        refine ⟨⟨haA, hbA⟩, ?_⟩
        rw [Int.even_add]
        exact iff_of_false hea heb
  have hdisj : Disjoint (E ×ˢ E) (O ×ˢ O) := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    rw [Finset.mem_product] at hp1 hp2
    have h1 : Even p.1 := ((hE p.1).mp hp1.1).2
    have h2 : ¬ Even p.1 := ((hO p.1).mp hp2.1).2
    exact h2 h1
  have hcard : ((A ×ˢ A).filter (fun p => Even (p.1 + p.2))).card
      = E.card ^ 2 + O.card ^ 2 := by
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_product,
      Finset.card_product]
    ring
  have hEO : E.card + O.card = A.card :=
    Finset.card_filter_add_card_filter_not (fun x => Even x)
  have hEOR : (E.card : ℝ) + (O.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast hEO
  rw [hcard]
  push_cast
  nlinarith [sq_nonneg ((E.card : ℝ) - (O.card : ℝ)), hEOR]

/-! ## §2. Dyadic fibers, midpoint equidistribution, main theorem -/

/-- The dyadic fiber (= block `[k·2^s,(k+1)·2^s)`) at scale `s` in `[0,2^t)`:
`{z ∈ [0,2^t) : z.toNat / 2^s = k}`. -/
def dyadicFiber498 (t s k : ℕ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ)).filter (fun z => z.toNat / 2 ^ s = k)

/-- **Midpoint equidistribution stall input** (`MidEquid498`): on every
dyadic fiber `J` at scale `s`, at least a `γ/4` fraction of the midpoint
mass `Σ_{z∈J} r(z)` lies on `A ∩ J`.  (Random expectation: `γ/2`.) -/
def MidEquid498 (A : Finset ℤ) (t s : ℕ) (γ : ℝ) : Prop :=
  ∀ k : ℕ, (γ / 4) * (∑ z ∈ dyadicFiber498 t s k, (r498 A z : ℝ))
    ≤ ∑ z ∈ A.filter (fun z => z.toNat / 2 ^ s = k), (r498 A z : ℝ)

/-- Fiberwise summation over dyadic fibers (`sum_fiber498`). -/
theorem sum_fiber498 {t s : ℕ} (hs : s ≤ t) {S : Finset ℤ}
    (hS : S ⊆ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ)) (f : ℤ → ℝ) :
    (∑ z ∈ S, f z)
      = ∑ k ∈ Finset.range (2 ^ (t - s)),
          ∑ z ∈ S.filter (fun z => z.toNat / 2 ^ s = k), f z := by
  classical
  have hmaps : ∀ z ∈ S, z.toNat / 2 ^ s ∈ Finset.range (2 ^ (t - s)) := by
    intro z hz
    have hzI := hS hz
    rw [Finset.mem_Ico] at hzI
    obtain ⟨hz0, hzlt⟩ := hzI
    have hcast : (z.toNat : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hz0]
      exact hzlt
    have hnat : z.toNat < 2 ^ t := by exact_mod_cast hcast
    rw [Finset.mem_range]
    rw [Nat.div_lt_iff_lt_mul (by positivity : (0 : ℕ) < 2 ^ s)]
    have hpow : 2 ^ (t - s) * 2 ^ s = 2 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [hpow]
    exact hnat
  exact (Finset.sum_fiberwise_of_maps_to (g := fun z : ℤ => z.toNat / 2 ^ s)
    hmaps f).symm

/-- **Main theorem** (`dyadic_intPair498`): `A ⊆ [0,2^t)`,
`γz = |A|/2^t`, and the midpoint-equidistribution stall input
`MidEquid498 A t s γz` at some scale `s ≤ t` imply
`γz·|A|²/8 ≤ intPairCount A A`.  Constant `1/8 = (1/4)·(1/2)`. -/
theorem dyadic_intPair498 {t s : ℕ} (hs : s ≤ t) {A : Finset ℤ}
    (hA : A ⊆ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ))
    (hMid : MidEquid498 A t s ((A.card : ℝ) / ((2 ^ t : ℕ) : ℝ))) :
    ((A.card : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (A.card : ℝ) ^ 2 / 8
      ≤ Sub252MainTerm.intPairCount A A := by
  classical
  set γ : ℝ := (A.card : ℝ) / ((2 ^ t : ℕ) : ℝ) with hγdef
  have hγnn : (0 : ℝ) ≤ γ :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  -- Total midpoint mass over `[0,2^t)`: `≥ |A|²/2`.
  have hmassNat := sum_r498_Ico_eq_evenPairs498 hA
  have hmass : (A.card : ℝ) ^ 2 / 2
      ≤ ∑ z ∈ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ), (r498 A z : ℝ) := by
    have h1 : (∑ z ∈ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ), (r498 A z : ℝ))
        = (((A ×ˢ A).filter (fun p => Even (p.1 + p.2))).card : ℝ) := by
      exact_mod_cast hmassNat
    rw [h1]
    exact evenPairs_ge498 A
  have hpartI : (∑ z ∈ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ), (r498 A z : ℝ))
      = ∑ k ∈ Finset.range (2 ^ (t - s)),
          ∑ z ∈ dyadicFiber498 t s k, (r498 A z : ℝ) :=
    sum_fiber498 hs (Finset.Subset.refl _) _
  have hpartA : (∑ z ∈ A, (r498 A z : ℝ))
      = ∑ k ∈ Finset.range (2 ^ (t - s)),
          ∑ z ∈ A.filter (fun z => z.toNat / 2 ^ s = k), (r498 A z : ℝ) :=
    sum_fiber498 hs hA _
  calc γ * (A.card : ℝ) ^ 2 / 8
      = (γ / 4) * ((A.card : ℝ) ^ 2 / 2) := by ring
    _ ≤ (γ / 4) * (∑ z ∈ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ),
          (r498 A z : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass (by linarith)
    _ = ∑ k ∈ Finset.range (2 ^ (t - s)),
          (γ / 4) * (∑ z ∈ dyadicFiber498 t s k, (r498 A z : ℝ)) := by
        rw [hpartI, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (2 ^ (t - s)),
          ∑ z ∈ A.filter (fun z => z.toNat / 2 ^ s = k), (r498 A z : ℝ) :=
        Finset.sum_le_sum fun k _ => hMid k
    _ = ∑ z ∈ A, (r498 A z : ℝ) := hpartA.symm
    _ = Sub252MainTerm.intPairCount A A := sum_r498_eq_intPair498 A

/-! ## §3. Concentrated branch: a `≥ 3/4`-density dyadic block (Sub254) -/

/-- `repInt170 B (z+z) = r498 B z`: pairs with midpoint `z` biject with
their first coordinate. -/
theorem repInt170_eq_r498 (B : Finset ℤ) (z : ℤ) :
    Sub170Midpoint.repInt170 B (z + z) = r498 B z := by
  classical
  unfold Sub170Midpoint.repInt170 r498
  refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, hsum⟩ := hq
    rw [Finset.mem_filter]
    refine ⟨hq1, ?_⟩
    have h2 : 2 * z - q.1 = q.2 := by omega
    rw [h2]
    exact hq2
  · intro q hq q' hq' hqq
    simp only [Finset.mem_filter, Finset.mem_product] at hq hq'
    obtain ⟨⟨-, -⟩, hsum⟩ := hq
    obtain ⟨⟨-, -⟩, hsum'⟩ := hq'
    have h1 : q.1 = q'.1 := hqq
    exact Prod.ext h1 (by omega)
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haB, hm⟩ := ha
    refine ⟨(a, 2 * z - a), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨haB, hm⟩, by show a + (2 * z - a) = z + z; omega⟩

/-- **`PInt170 B ≤ intPairCount A A`** for `B ⊆ A`
(`PInt170_le_intPair498`): within-`B` midpoint triples are global
`intPairCount`-pairs (monotonicity in both the pair set and the
midpoint set). -/
theorem PInt170_le_intPair498 {A B : Finset ℤ} (hBA : B ⊆ A) :
    ((Sub170Midpoint.PInt170 B : ℕ) : ℝ) ≤ Sub252MainTerm.intPairCount A A := by
  classical
  have h1 : ((Sub170Midpoint.PInt170 B : ℕ) : ℝ)
      = ∑ z ∈ B, (r498 B z : ℝ) := by
    unfold Sub170Midpoint.PInt170
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact_mod_cast repInt170_eq_r498 B z
  have h2 : (∑ z ∈ B, (r498 B z : ℝ)) ≤ ∑ z ∈ B, (r498 A z : ℝ) := by
    refine Finset.sum_le_sum fun z _ => ?_
    unfold r498
    exact_mod_cast Finset.card_le_card (s := B.filter (fun a => 2 * z - a ∈ B))
      (t := A.filter (fun a => 2 * z - a ∈ A)) (by
        intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨hBA ha.1, hBA ha.2⟩)
  have h3 : (∑ z ∈ B, (r498 A z : ℝ)) ≤ ∑ z ∈ A, (r498 A z : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hBA
      (fun z _ _ => Nat.cast_nonneg _)
  rw [h1]
  refine le_trans h2 ?_
  rw [← sum_r498_eq_intPair498]
  exact h3

/-- **Dense dyadic block** (`intPair_ge_of_dense_dyadic_block498`):
if `B = A ∩ [b, b+2^s)` has density `≥ 3/4` in its block, then
`|B|²/18 ≤ intPairCount A A` (Sub254
`interval_midpoint_density_ge_3q254` + `PInt170_le_intPair498`). -/
theorem intPair_ge_of_dense_dyadic_block498 {A : Finset ℤ} {b : ℤ} {s : ℕ}
    (hdense : (3 / 4 : ℝ)
      ≤ ((A.filter (fun x => b ≤ x ∧ x < b + ((2 ^ s : ℕ) : ℤ))).card : ℝ)
        / ((2 ^ s : ℕ) : ℝ)) :
    ((A.filter (fun x => b ≤ x ∧ x < b + ((2 ^ s : ℕ) : ℤ))).card : ℝ) ^ 2 / 18
      ≤ Sub252MainTerm.intPairCount A A := by
  classical
  set B := A.filter (fun x => b ≤ x ∧ x < b + ((2 ^ s : ℕ) : ℤ)) with hBdef
  have hBsub : B ⊆ Finset.Icc b (b + ((2 ^ s : ℕ) : ℤ) - 1) := by
    intro x hx
    rw [hBdef, Finset.mem_filter] at hx
    rw [Finset.mem_Icc]
    obtain ⟨-, h1, h2⟩ := hx
    constructor
    · exact h1
    · omega
  have hIcc : (Finset.Icc b (b + ((2 ^ s : ℕ) : ℤ) - 1)).card = 2 ^ s := by
    rw [Int.card_Icc]
    have e : b + ((2 ^ s : ℕ) : ℤ) - 1 + 1 - b = ((2 ^ s : ℕ) : ℤ) := by ring
    rw [e, Int.toNat_natCast]
  have hN : 0 < (Finset.Icc b (b + ((2 ^ s : ℕ) : ℤ) - 1)).card := by
    rw [hIcc]
    positivity
  have hdense' : (3 / 4 : ℝ) ≤ (B.card : ℝ)
      / ((Finset.Icc b (b + ((2 ^ s : ℕ) : ℤ) - 1)).card : ℝ) := by
    rw [hIcc]
    exact hdense
  have hbound := Sub254SummedIntMid.interval_midpoint_density_ge_3q254
    hBsub hN hdense'
  refine le_trans hbound ?_
  exact PInt170_le_intPair498 (Finset.filter_subset _ _)

/-- **Dense-block corollary in `γz` form**
(`intPair_ge_of_dense_dyadic_block_mass498`): a `≥ 3/4`-density dyadic
block whose mass satisfies `γz·|A|² ≤ |A∩J|²` gives
`γz·|A|²/18 ≤ intPairCount A A`, for `γz = |A|/2^t`. -/
theorem intPair_ge_of_dense_dyadic_block_mass498 {t : ℕ} {A : Finset ℤ}
    {b : ℤ} {s : ℕ}
    (hdense : (3 / 4 : ℝ)
      ≤ ((A.filter (fun x => b ≤ x ∧ x < b + ((2 ^ s : ℕ) : ℤ))).card : ℝ)
        / ((2 ^ s : ℕ) : ℝ))
    (hmass : ((A.card : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (A.card : ℝ) ^ 2
      ≤ ((A.filter (fun x => b ≤ x ∧ x < b + ((2 ^ s : ℕ) : ℤ))).card : ℝ) ^ 2) :
    ((A.card : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (A.card : ℝ) ^ 2 / 18
      ≤ Sub252MainTerm.intPairCount A A := by
  have h := intPair_ge_of_dense_dyadic_block498 hdense
  linarith [h, hmass]

/-! ## §4. Dyadic descent (Sub537): a block of density `≥ γz` at every scale -/

/-- `countIn492` at a dyadic length is the block filter count
(`countIn492_eq_filter498`). -/
theorem countIn492_eq_filter498 (A : Finset ℤ) (b : ℤ) (s : ℕ) :
    Sub537Km492.countIn492 A b ((2 ^ s : ℕ) : ℤ)
      = (A.filter (fun x => b ≤ x ∧ x < b + ((2 ^ s : ℕ) : ℤ))).card :=
  rfl

/-- **Descent-path block** (`exists_dyadic_block_density_ge498`):
for `A ⊆ [0,2^t)` and every scale `s ≤ t`, some dyadic block
`[b, b+2^s) ⊆ [0,2^t]` satisfies `γz·2^s ≤ |A ∩ [b,b+2^s)|`, i.e.
block density `≥ γz` with `γz = |A|/2^t` (Sub537
`dyadic_bad_interval492`, density-preserved descent). -/
theorem exists_dyadic_block_density_ge498 {t s : ℕ} (hs : s ≤ t)
    {A : Finset ℤ} (hA : A ⊆ Finset.Ico (0 : ℤ) ((2 ^ t : ℕ) : ℤ)) :
    ∃ b : ℤ, 0 ≤ b ∧ b + ((2 ^ s : ℕ) : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) ∧
      ((A.card : ℝ) / ((2 ^ t : ℕ) : ℝ)) * ((2 ^ s : ℕ) : ℝ)
        ≤ ((Sub537Km492.countIn492 A b ((2 ^ s : ℕ) : ℤ) : ℕ) : ℝ) := by
  classical
  obtain ⟨b, hb1, hb2, hb3⟩ :=
    Sub537Km492.dyadic_bad_interval492 (A := A) (m := t) (t := t - s)
      (Nat.sub_le t s) hA
  have hts : t - (t - s) = s := by omega
  rw [hts] at hb2 hb3
  refine ⟨b, hb1, hb2, ?_⟩
  have hcast2s : (((2 ^ s : ℕ)) : ℝ) = (2 : ℝ) ^ s := by simp
  have hcast2t : (((2 ^ t : ℕ)) : ℝ) = (2 : ℝ) ^ t := by simp
  have hpow : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - s) * (2 : ℝ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (t - s) := by positivity
  have hgoal : ((A.card : ℝ) / ((2 ^ t : ℕ) : ℝ)) * ((2 ^ s : ℕ) : ℝ)
      = (A.card : ℝ) / (2 : ℝ) ^ (t - s) := by
    rw [hcast2s, hcast2t, hpow]
    field_simp
  rw [hgoal, div_le_iff₀ hpos]
  have hb3' : (A.card : ℝ)
      ≤ (2 : ℝ) ^ (t - s)
        * ((Sub537Km492.countIn492 A b ((2 ^ s : ℕ) : ℤ) : ℕ) : ℝ) :=
    hb3
  calc (A.card : ℝ)
      ≤ (2 : ℝ) ^ (t - s)
          * ((Sub537Km492.countIn492 A b ((2 ^ s : ℕ) : ℤ) : ℕ) : ℝ) := hb3'
    _ = ((Sub537Km492.countIn492 A b ((2 ^ s : ℕ) : ℤ) : ℕ) : ℝ)
          * (2 : ℝ) ^ (t - s) := by ring

end Erdos787Analytic.Sub567Dyadic

#print axioms Erdos787Analytic.Sub567Dyadic.sum_r498_eq_intPair498
#print axioms Erdos787Analytic.Sub567Dyadic.sum_r498_Ico_eq_evenPairs498
#print axioms Erdos787Analytic.Sub567Dyadic.evenPairs_ge498
#print axioms Erdos787Analytic.Sub567Dyadic.sum_fiber498
#print axioms Erdos787Analytic.Sub567Dyadic.dyadic_intPair498
#print axioms Erdos787Analytic.Sub567Dyadic.PInt170_le_intPair498
#print axioms Erdos787Analytic.Sub567Dyadic.intPair_ge_of_dense_dyadic_block498
#print axioms Erdos787Analytic.Sub567Dyadic.intPair_ge_of_dense_dyadic_block_mass498
#print axioms Erdos787Analytic.Sub567Dyadic.exists_dyadic_block_density_ge498
