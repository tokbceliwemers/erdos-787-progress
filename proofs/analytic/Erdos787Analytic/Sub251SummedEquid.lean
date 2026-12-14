import Erdos787Analytic.Sub249ReachDense

/-!
# Sub251: summed equidistribution at dense reachable traces — exact
val-coordinate reduction, conditional summed bound with `c = 1/256`,
dense weak corollary, and `s = 0` Reach realizability

Scratch only: `C:\Temp\opencode\sub251_summequid.lean`
(+ `sub251_numeric.py`, output `sub251_numeric_out2.txt`).  Built against
in-tree oleans (Sub249ReachDense, Sub245Dense, Sub242InitFirst,
Sub161HstepDischarge, Sub196InitCases); no in-tree file edited.  Verify with
`lake env lean C:\Temp\opencode\sub251_summequid.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Verdict: deliverable (i)-conditional, with one new unconditional reduction

No numeric counterexample was found (see below), so deliverable (ii) does
not arise at the tested scales.  What is proved unconditionally here:

1. **Exact val-coordinate reduction** (`P40_class_eq_intMid251`,
   `summed_P40_eq_summed_intMid251`): for every `γ₁ ∈ Γ` and every
   corrected Sub249 class `C`,
   `P40(Tr_C) = IntMid_{γ₁}(Tr_C)`, where `IntMid` counts triples
   `(a,b,m) ∈ Tr_C³` with
   `(a−zcγ₁).val + (b−zcγ₁).val = 2(m−zcγ₁).val` in `ℕ`.
   Proof: Sub249's `val_add_eq_two_mul249` (same-class ⇒ equal
   `val_{γ₁}` parity, and `m+m=a+b` in `ZMod p` ⇒ the integer equality).
   Hence `Σ_C P40(Tr_C)` is *exactly* a summed integer-AP count in
   `val_{γ₁}` coordinates — no loss, no `θ`-sign/carry equidistribution
   is needed for this step.  (Per-class `θ`-sign balance
   `#{a∈B_C: θγ(a)≥0}/|B_C| ∈ [1/3,2/3]` is in fact **false**: at
   `d=1, k=1` the fractions are `1,1,0,0` exactly, since the class
   `(qγ mod 2)` determines the sign of `θγ` there; numerics §below.
   So the LP/carry route with per-class balance cannot be used as
   stated, and is not used here.)

2. **Conditional summed bound** (`summed_P40_ge251`): under the named
   remaining input `SummedIntMid251` (below; a summed Roth-on-interval
   statement in `val_{γ₁}` coordinates),
   `Σ_C P40(Tr_C) ≥ (1/256)·β_Tr·|Tr|²·8^{−|Γ|}`.
   By (1) this hypothesis is *equivalent* to the summed conclusion, so
   this isolates — but does not prove — the exact remaining content:
   a Roth-type lower bound for integer AP triples of the dense sets
   `Tr_C` inside their `val_{γ₁}`-component intervals.  The tree's
   Roth statements (Sub92 `roth_zmod_of_localized_step*`) are
   conditional on `LocalizedStep`, and their explicit constants
   (`exp(−2432α⁻²log²(2/α))`) are far too small to yield `c=1/256`;
   a proof of `SummedIntMid251` would need a Roth-on-interval argument
   for densities `β_c ≥ 1/2` on components (plus diagonal/cross-component
   terms), which is not in-tree.  This is stated honestly as the
   remaining input, per the task's allowance for a named input.

3. **Dense weak corollary** (`weak_dense_of_reach_summed251'`):
   Reach249 + `β_Tr > 1/2` + `SummedIntMid251` (for every `γ₁∈Γ`) ⇒
   `(|Tr|²β_Tr)/Dalt196(|Γ|) ≤ P40(Tr)`, via
   `P40(Tr) ≥ Σ_C P40(Tr_C)` (Sub249) and
   `Dalt196(d) ≥ 256·8^d` for `d ≥ 1`
   (`Dalt196_ge_256_mul_pow_eight251`; note `c=1/256` works for all
   `d≥1`, the binding case being `d=1`: `256·8=2048 ≤ Dalt196(1)≈2500.5`,
   whereas `c=2⁻¹⁰` already fails at `d=1`, and every `c ≤ 43/256`
   fails at `d=0` — `not_Dalt_ge_256_zero251`).  The `d=0` dense case
   is vacuous under Reach249 (Sub249 `beta_le_half_of_card_eq_zero249`:
   `Γ=∅ ⇒ B=univ, β≤α₀≤1/2`), handled by cases in the corollary.
   First-form corollary at dense terminals
   (`first_form_of_dense_terminal251`, via Sub245 `first_of_trace245`)
   is included, replacing Sub249's `Equidist249` by `SummedIntMid251`.

4. **Unconditional diagonal regime** (`weak_of_diag251`):
   Reach-free: if `|Tr|·β_Tr ≤ Dalt196(|Γ|)` then the weak form holds
   from `P40 ≥ |Tr|` alone.  This covers all traces with
   `|Tr| ≤ Dalt196(|Γ|)/β_Tr` (in particular every trace at the small
   scales of Sub249 numerics); the genuinely remaining regime is
   `|Tr| ≫ Dalt196(|Γ|)` with `β_Tr > 1/2`.

5. **`s=0` Reach249 realizability** (`reach249_s0_of_subset251`):
   for `Γ₀={γ}`, `γ≠0`, any centre `z₀`, and any nonempty `Tr` with
   `Tr ⊆ Binit := (bohrSet {γ} (rho0160 {γ})).image (z₀+·)` and
   `|Tr|/p ≤ 1/2`, the `s=0` Reach249 base state with `T0=Tr`,
   `Tinit=Tr` holds (dissociated singleton, `Inv161` via
   `align159_init169` at deviation `1/42 = devBound161 {γ} {γ}`).
   **But init maximality (3) fails at `s=0` for every such `Tr`**:
   numerics give `‖μ̂_Tr(2γ)‖ ≈ 1.0000 > 1/2` with
   `2γ ∉ signedSpan108 {γ} = {0,±γ}` (and
   `max_{χ∉{0,±γ}}‖μ̂_Tr χ‖ ≈ 0.9999`), while spec (2)
   `‖μ̂_Tr(γ)‖ ≈ 1.0000 > 1/2` holds automatically.  Indeed for any
   `Tr ⊆ Binit`, `(2γ)(y)` has phase `≤ 4πδ` (`δ≈0.00189` at
   `ρ₀=1/84`), so `‖μ̂_Tr(2γ)‖ ≥ cos(4πδ) > 0.999 > 1/2` always.
   Hence a hypothetical Reach249 counterexample at `s=0, Γ₀={γ}`
   would **not** by itself be an init160/TraceAlt242 counterexample;
   the gap is exactly maximality (3) (an enlarged `Γ₀` containing the
   large spectrum is not dissociated/singleton and changes `Binit`).
   No such counterexample was found in any case (see numerics).

## Numerics (`sub251_numeric.py`, exact Bohr condition
## `‖ζ^{ky}−1‖≤ρ ⟺ |sin(π·|sval|/p)|≤ρ/2`, `sval` signed rep;
## `P40` by cyclic FFT, max rounding error `≤4·10⁻¹¹`, cross-checked
## against brute force and exact pair counting at `p=10007`)

Scale: `d=1`, `p=10000019` (prime, verified), `Γ={ζ^k}`,
`k∈{1,7,1429,3336}`, `ρ₀=1/84`, `|B|=37895` (boundary margin
`5.2·10⁻⁸` in `sin` units, `≫` float error), `β∈{0.51,0.75}`
(`|Tr|=19326, 28421`; diagonal threshold `Dalt196(1)/β≈4903`, so the
diagonal does **not** dominate: `diagR≈0.25` resp. `0.12`).
Adversaries: (i) `θ`-slab, (ii) val-window `B∩[0,t]`,
(iii) nested `2γ`-arc level sets, (vi) `θ`-ends, (vii) even-first,
(viii) class-concentrated, (ix) `θ`-middle segment, (v) random ×2.

* `R = P40·Dalt196(1)/(|Tr|²β) ≥ 926.09` over all of the above
  (minimum at `θ`-ends, `β=0.75`; `P40` for `θ`-defined sets is
  `k`-independent, as `y↦ky mod p` maps `B` to an interval and
  preserves midpoints).  No `R<1`.
* Summed ratio `Σ_C P40(Tr_C)/(β|Tr|²/8) ≥ 0.3704` (minimum:
  `θ`-ends `β=0.75`, `k∈{1429,3336}`; random general-`k` `≈0.50`,
  random `k=1` `≈1.00`).  And `Σ_C IntMid(Tr_C) = Σ_C P40(Tr_C)`
  exactly in every test (theorem (1) above).  So `SummedIntMid251`
  with `c=1/256` holds with margin `≥95×` on all tested adversaries.
* Greedy (iv) at `p=10007` (steepest swaps from (i), minimizing
  `Σ_C P40(Tr_C)`): local minimum `Σ_C=19=|Tr|` (diagonal only),
  summed ratio `0.826`, `R≈1605` (`k=1`).  Hill-climbing at
  `p=1000003`, `β=0.51` (4000 random-swap proposals from random):
  summed ratio `1.001→0.839` (`k=1`), `0.518→0.399` (`k=7`) — pushing
  toward, but nowhere near, `1/256`.
* Per-class ratios `P40(Tr_C)/|Tr_C|²`: solid/structured classes
  exactly `0.5000` (`k=1`) resp. `0.2500` (general `k`);
  random `≈0.25` (`k=1, β=0.51`), `≈0.127` (general `k, β=0.51`),
  `≈0.37` (`k=1,β=0.75`), `≈0.188` (general `k, β=0.75`).
  `β_C`-normalized `P40(Tr_C)/(β_C|Tr_C|²)` minima `≈0.25`.
  `d=2` spot (`p=100003`, `Γ={ζ,ζ²}`, `ρ₀=1/126`, `|B|=127`):
  diagonal-dominated (`Dalt196(2)≈2.36·10⁶`), per-class ratios
  `0.25–0.50`, summed ratio (vs `β|Tr|²/64`) `≥8.3` — no decay
  trend in `d` at these scales, but `d=2` here is not in the
  large-`|Tr|` regime.
* `f^B_{C,γ} = #{a∈B_C: θγ(a)≥0}/|B_C|`: `k=1`: `(1,1,0,0)`;
  `k=7`: `(0.571,0.572,0.428,0.429)`; `k=3336`: `≈0.500` each.
  Per-class `θ`-sign balance in `[1/3,2/3]` is false at `k=1`
  (see (1)); at `B` level `#{θγ≥0}/|B|≈1/2` in all cases.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open Erdos787Analytic.Sub160AlignedIteration
open Erdos787Analytic.Sub161HstepDischarge
open Erdos787Analytic.Sub249ReachDense

namespace Erdos787Analytic.Sub251SummEquid

set_option maxHeartbeats 1600000

/-! ## §1. Integer midpoint count in `val_{γ₁}` coordinates and the
exact reduction `P40(Tr_C) = IntMid_{γ₁}(Tr_C)` -/

/-- Integer midpoint count in `val` coordinates at centre `z`:
`IntMid_z(S) = #{(a,b,m)∈S³ : (a−z).val+(b−z).val = 2(m−z).val}`. -/
def intMid251 {p : ℕ} (z : ZMod p) (S : Finset (ZMod p)) : ℕ :=
  ∑ m ∈ S, ((S ×ˢ S).filter
    (fun q => (q.1 - z).val + (q.2 - z).val = 2 * (m - z).val)).card

/-- **Per-class reduction** (`P40_class_eq_intMid251`): for `γ₁∈Γ`,
`P40(Tr_C) = IntMid_{zc γ₁}(Tr_C)`.  Uses Sub249
`val_add_eq_two_mul249` with `z = zc γ₁`. -/
theorem P40_class_eq_intMid251 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ)
    (Tr : Finset (ZMod p)) (C : Γ → ZMod 2 × ZMod 2) :
    P40 (Tr.filter (fun a => classKey249 Γ zc a = C))
      = intMid251 (zc γ₁) (Tr.filter (fun a => classKey249 Γ zc a = C)) := by
  set S := Tr.filter (fun a => classKey249 Γ zc a = C) with hSdef
  have hsame : ∀ a ∈ S, ∀ b ∈ S, SameClass249 Γ zc a b := by
    intro a ha b hb
    have hka : classKey249 Γ zc a = C := (Finset.mem_filter.mp ha).2
    have hkb : classKey249 Γ zc b = C := (Finset.mem_filter.mp hb).2
    exact (classKey_eq_iff249 Γ zc a b).mp (hka.trans hkb.symm)
  unfold P40 intMid251
  refine Finset.sum_congr rfl fun m hm => ?_
  unfold rep40
  congr 1
  refine Finset.filter_congr fun q hq => ?_
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
  have hpar : (q.1 - zc γ₁).val % 2 = (q.2 - zc γ₁).val % 2 :=
    ((hsame q.1 hq1 q.2 hq2) γ₁ hγ₁).1
  constructor
  · intro hsum
    exact val_add_eq_two_mul249 hpodd (z := zc γ₁) hsum.symm hpar
  · intro hval
    have e1 : ((q.1 - zc γ₁).val : ZMod p) = q.1 - zc γ₁ :=
      ZMod.natCast_zmod_val _
    have e2 : ((q.2 - zc γ₁).val : ZMod p) = q.2 - zc γ₁ :=
      ZMod.natCast_zmod_val _
    have e3 : ((m - zc γ₁).val : ZMod p) = m - zc γ₁ :=
      ZMod.natCast_zmod_val _
    have hcast : (((q.1 - zc γ₁).val + (q.2 - zc γ₁).val : ℕ) : ZMod p)
        = (((2 * (m - zc γ₁).val : ℕ)) : ZMod p) := by rw [hval]
    push_cast at hcast
    rw [e1, e2, e3] at hcast
    linear_combination hcast

/-- **Summed reduction** (`summed_P40_eq_summed_intMid251`):
`Σ_C P40(Tr_C) = Σ_C IntMid_{γ₁}(Tr_C)` in `ℕ`. -/
theorem summed_P40_eq_summed_intMid251 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ) (Tr : Finset (ZMod p)) :
    (∑ C : Γ → ZMod 2 × ZMod 2,
        P40 (Tr.filter (fun a => classKey249 Γ zc a = C)))
      = ∑ C : Γ → ZMod 2 × ZMod 2,
          intMid251 (zc γ₁) (Tr.filter (fun a => classKey249 Γ zc a = C)) :=
  Finset.sum_congr rfl fun C _ => P40_class_eq_intMid251 hpodd hγ₁ Tr C

/-! ## §2. The summed bound under the named remaining input -/

/-- **Summed integer-Roth input** (`SummedIntMid251`): the summed
integer-AP lower bound in `val_{γ₁}` coordinates,
`Σ_C IntMid_{γ₁}(Tr_C) ≥ (1/256)·β_Tr·|Tr|²·8^{−|Γ|}`.
By §1 this is equivalent to the summed `P40` bound; it is the exact
remaining Roth-on-interval content (see header). -/
def SummedIntMid251 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (γ₁ : AddChar (ZMod p) ℂ) (B Tr : Finset (ZMod p)) : Prop :=
  (1 / 256 : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2
      / (8 : ℝ) ^ Γ.card
    ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
        ((intMid251 (zc γ₁)
          (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ)

/-- **Summed equidistribution** (`summed_P40_ge251`):
`Σ_C P40(Tr_C) ≥ (1/256)·β_Tr·|Tr|²·8^{−|Γ|}` under `SummedIntMid251`. -/
theorem summed_P40_ge251 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ) {B Tr : Finset (ZMod p)}
    (hInt : SummedIntMid251 Γ zc γ₁ B Tr) :
    (1 / 256 : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2
        / (8 : ℝ) ^ Γ.card
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
  have heq : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
      = ∑ C : Γ → ZMod 2 × ZMod 2,
          ((intMid251 (zc γ₁)
            (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [P40_class_eq_intMid251 hpodd hγ₁ Tr C]
  rw [heq]
  exact hInt

/-! ## §3. Denominator comparison: `256·8^d ≤ Dalt196(d)` for `d ≥ 1` -/

/-- `256·8^d ≤ Dalt196(d)` for `d≥1` (binding case `d=1`:
`2048 ≤ 2500.46…`).  Hence `c=1/256` in the summed bound gives the
dense weak form for every `d≥1`. -/
theorem Dalt196_ge_256_mul_pow_eight251 {d : ℕ} (hd : 1 ≤ d) :
    (256 : ℝ) * (8 : ℝ) ^ d ≤ Dalt196 d := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase : (420 : ℝ) ≤ 210 * ((d : ℝ) + 1) := by linarith
  have h1 : (420 : ℝ) ^ d ≤ (210 * ((d : ℝ) + 1)) ^ d :=
    pow_le_pow_left₀ (by norm_num) hbase d
  have h2 : (420 : ℝ) ^ d = (8 : ℝ) ^ d * (105 / 2 : ℝ) ^ d := by
    rw [show (420 : ℝ) = 8 * (105 / 2) by norm_num, mul_pow]
  have h43 : (43 : ℝ) ≤ (105 / 2 : ℝ) ^ d := by
    calc (43 : ℝ) ≤ 105 / 2 := by norm_num
      _ = (105 / 2 : ℝ) ^ 1 := by norm_num
      _ ≤ (105 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hpos8 : (0 : ℝ) ≤ (8 : ℝ) ^ d := by positivity
  calc (256 : ℝ) * (8 : ℝ) ^ d
      ≤ (256 / 43 : ℝ) * (420 : ℝ) ^ d := by
        rw [h2]
        calc (256 : ℝ) * (8 : ℝ) ^ d
            = (8 : ℝ) ^ d * ((256 / 43 : ℝ) * 43) := by ring
          _ ≤ (8 : ℝ) ^ d * ((256 / 43 : ℝ) * (105 / 2 : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h43 (by norm_num)) hpos8
          _ = (256 / 43 : ℝ) * ((8 : ℝ) ^ d * (105 / 2 : ℝ) ^ d) := by ring
    _ ≤ (256 / 43 : ℝ) * (210 * ((d : ℝ) + 1)) ^ d :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = Dalt196 d := rfl

/-- At `d=0` the comparison fails (`256 > 256/43 = Dalt196(0)`):
the `c=1/256` summed bound does not by itself give dense weak at
`d=0` — that case is vacuous under Reach249 (see §4). -/
theorem not_Dalt_ge_256_zero251 :
    ¬ ((256 : ℝ) * (8 : ℝ) ^ 0 ≤ Dalt196 0) := by
  unfold Dalt196
  norm_num

/-! ## §4. Dense weak from the summed bound -/

/-- **Weak form from summed input** (`weak_of_summed251`): given
`γ₁∈Γ` and `SummedIntMid251 Γ zc γ₁ B Tr` (no Reach needed),
`(|Tr|²β_Tr)/Dalt196(|Γ|) ≤ P40(Tr)`. -/
theorem weak_of_summed251 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ) {B Tr : Finset (ZMod p)}
    (hBne : B.Nonempty) (hTrne : Tr.Nonempty)
    (hInt : SummedIntMid251 Γ zc γ₁ B Tr) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) := by
  have hBposR : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hTrposR : (0 : ℝ) < (Tr.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hTrne
  have hβnn : (0 : ℝ) ≤ (Tr.card : ℝ) / (B.card : ℝ) :=
    div_nonneg hTrposR.le hBposR.le
  have hdpos : 1 ≤ Γ.card := Finset.card_pos.mpr ⟨γ₁, hγ₁⟩
  have hDalt : (256 : ℝ) * (8 : ℝ) ^ Γ.card ≤ Dalt196 Γ.card :=
    Dalt196_ge_256_mul_pow_eight251 hdpos
  have hP40ge : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
      ≤ ((P40 Tr : ℕ) : ℝ) := by
    have hNat := P40_ge_sum_class249 Γ zc Tr
    have hcast : (((∑ C : Γ → ZMod 2 × ZMod 2,
          P40 (Tr.filter (fun a => classKey249 Γ zc a = C))) : ℕ) : ℝ)
        ≤ ((P40 Tr : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast at hcast
    exact hcast
  have hsummed := summed_P40_ge251 hpodd hγ₁ hInt
  have hnn : (0 : ℝ) ≤ ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2 * (1 / 256) := by
    positivity
  have hfrac : ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        / Dalt196 Γ.card
      ≤ (1 / 256 : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2
        / (8 : ℝ) ^ Γ.card := by
    have heq1 : ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
          / Dalt196 Γ.card
        = (((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2) / Dalt196 Γ.card := by
      ring_nf
    have heq2 : (1 / 256 : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2
          / (8 : ℝ) ^ Γ.card
        = (((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2 * (1 / 256))
          / (8 : ℝ) ^ Γ.card := by ring
    rw [heq1, heq2]
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ Γ.card := by positivity
    rw [div_le_div_iff₀ (Dalt196_pos _) h8pos]
    calc (((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2) * (8 : ℝ) ^ Γ.card
        = (((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2 * (1 / 256))
          * ((256 : ℝ) * (8 : ℝ) ^ Γ.card) := by ring
      _ ≤ (((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2 * (1 / 256))
          * Dalt196 Γ.card :=
          mul_le_mul_of_nonneg_left hDalt hnn
  exact le_trans hfrac (le_trans hsummed hP40ge)

/-- **Dense weak at reachable traces** (`weak_dense_of_reach_summed251'`):
Reach249 + `β_Tr>1/2` + `SummedIntMid251` for every `γ₁∈Γ` ⇒ genuine
weak form.  `|Γ|=0` is vacuous by Sub249
`beta_le_half_of_card_eq_zero249`. -/
theorem weak_dense_of_reach_summed251' {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hβdense : (1 / 2 : ℝ) < (Tr.card : ℝ) / (B.card : ℝ))
    (hInt : ∀ γ₁ ∈ Γ, SummedIntMid251 Γ zc γ₁ B Tr) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos Γ.card with hd0 | hdpos
  · have hle := beta_le_half_of_card_eq_zero249 hR hd0
    linarith [hle, hβdense]
  · obtain ⟨γ₁, hγ₁⟩ := Finset.card_pos.mp hdpos
    obtain ⟨-, -, -, -, -, -, -, -, hTrB, -, hTrNe, -, -, -⟩ :=
      reach_characterization249 hR
    exact weak_of_summed251 hpodd hγ₁ (hTrNe.mono hTrB) hTrNe (hInt γ₁ hγ₁)

/-- **Unconditional diagonal regime** (`weak_of_diag251`): if
`|Tr|·β_Tr ≤ Dalt196(|Γ|)` then the weak form follows from
`P40 ≥ |Tr|` alone (no Reach, no Roth input). -/
theorem weak_of_diag251 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hTrne : Tr.Nonempty)
    (hcard : (Tr.card : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ))
      ≤ Dalt196 Γ.card) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) := by
  have hTrposR : (0 : ℝ) < (Tr.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hTrne
  have hdiag : (Tr.card : ℝ) ≤ ((P40 Tr : ℕ) : ℝ) := by
    exact_mod_cast card_le_P40 Tr
  refine le_trans ?_ hdiag
  rw [div_le_iff₀ (Dalt196_pos Γ.card)]
  calc (Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))
      = (Tr.card : ℝ) * ((Tr.card : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ))) := by ring
    _ ≤ (Tr.card : ℝ) * Dalt196 Γ.card :=
        mul_le_mul_of_nonneg_left hcard hTrposR.le

/-! ## §5. First-form corollary at dense reachable terminals -/

/-- **First form from a dense reachable terminal under summed input**
(`first_form_of_dense_terminal251`): Sub249's
`first_form_of_dense_terminal249` with `Equidist249` replaced by
`SummedIntMid251` for every `γ₁∈Γ`. -/
theorem first_form_of_dense_terminal251 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p) (T0 : Finset (ZMod p))
    (hT0ne : T0.Nonempty)
    (hαle : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ)
      ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0
      ((bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b))
      (T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b))
      zc rc wc dv sg H Γ B Tr)
    (hβdense : (1 / 2 : ℝ) < (Tr.card : ℝ) / (B.card : ℝ))
    (hInt : ∀ γ₁ ∈ Γ, SummedIntMid251 Γ zc γ₁ B Tr)
    (s : ℕ) (D : ℝ)
    (hΓcard : Γ.card = Γ0.card + s)
    (hs : (s : ℝ)
      ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2)
    (hfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ))
    (hDle : D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
    (hβfloor : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
        + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) / (B.card : ℝ)) :
    (T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hTrT0, -, -, -, -⟩ :=
    reach_characterization249 hR
  exact Erdos787Analytic.Sub245Dense.first_of_trace245 hT0ne hαle
    hΓ0le hΓcard hs hfloor hDle hβfloor hTrT0
    (weak_dense_of_reach_summed251' hpodd hR hβdense hInt)

/-! ## §6. `s = 0` Reach249 realizability (and its maximality gap) -/

/-- **`s=0` Reach249 base from a subset of the init Bohr translate**
(`reach249_s0_of_subset251`): for `Γ₀={γ}`, `γ≠0`, any `Tr ⊆ Binit`
nonempty with `|Tr|/p ≤ 1/2` gives the Reach249 base state with
`T0 = Tinit = Tr`.  Note this does **not** give init maximality (3):
for `Tr ⊆ Binit`, `‖μ̂_Tr(2γ)‖ > 1/2` always (phase bound), while
`2γ ∉ signedSpan108 {γ}` — see header. -/
theorem reach249_s0_of_subset251 {p : ℕ} [Fact p.Prime]
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) (z0 : ZMod p)
    {Tr : Finset (ZMod p)}
    (hsub : Tr ⊆ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
      (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
    (hα : ((Tr.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hne : Tr.Nonempty) :
    Reach249 ({γ} : Finset (AddChar (ZMod p) ℂ)) Tr
      ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
      Tr (fun _ => z0)
      (fun _ => rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))
      (fun _ => 1) (fun _ => 0) (fun _ => true) ∅
      ({γ} : Finset (AddChar (ZMod p) ℂ))
      ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
      Tr := by
  refine Reach249.base z0 rfl ?_
    (Erdos787Analytic.Sub183HMcardHunif.dissociatedSet_singleton183 hγ) ?_ hα hne
  · exact (Finset.inter_eq_left.mpr hsub).symm
  · refine ⟨Erdos787Analytic.Sub183HMcardHunif.dissociatedSet_singleton183 hγ,
      Finset.Subset.refl _, 1 / 42, by norm_num, ?_, ?_⟩
    · rw [Erdos787Analytic.Sub161HstepDischarge.devBound161_self]
    · exact Erdos787Analytic.Sub169Hp1Midpoint.align159_init169

end Erdos787Analytic.Sub251SummEquid

#print axioms Erdos787Analytic.Sub251SummEquid.P40_class_eq_intMid251
#print axioms Erdos787Analytic.Sub251SummEquid.summed_P40_eq_summed_intMid251
#print axioms Erdos787Analytic.Sub251SummEquid.summed_P40_ge251
#print axioms Erdos787Analytic.Sub251SummEquid.Dalt196_ge_256_mul_pow_eight251
#print axioms Erdos787Analytic.Sub251SummEquid.weak_of_summed251
#print axioms Erdos787Analytic.Sub251SummEquid.weak_dense_of_reach_summed251'
#print axioms Erdos787Analytic.Sub251SummEquid.weak_of_diag251
#print axioms Erdos787Analytic.Sub251SummEquid.first_form_of_dense_terminal251
#print axioms Erdos787Analytic.Sub251SummEquid.reach249_s0_of_subset251
