import Erdos787Analytic.Sub251SummedEquid
import Erdos787Analytic.MidpointCount

/-!
# Sub254: `SummedIntMid251` under Reach249 — proved regimes, elementary
high-density interval bound, and exact crossover obstruction for the
in-tree Roth constants

Scratch only: `C:\Temp\opencode\sub254_summedintmid.lean`
(+ `sub254_numeric.py`).  Built against in-tree oleans
(Sub251SummedEquid, Sub249ReachDense, Sub170Midpoint in MidpointCount,
Sub161HstepDischarge, Sub168Iteration162); no in-tree file edited.
Verify with `lake env lean C:\Temp\opencode\sub254_summedintmid.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict

`SummedIntMid251` (Sub251 def, verbatim in-tree,
`Erdos787Analytic.Sub251SummEquid.SummedIntMid251`:
`Σ_C IntMid_{γ₁}(Tr_C) ≥ (1/256)·β_Tr·|Tr|²·8^{−|Γ|}`) is **not proved
in full** under Reach249 + `β_Tr > 1/2`.  What is proved
unconditionally, and the exact remaining regime:

1. **Diagonal regime** (`summedIntMid_of_diag254`,
   `weak_dense_of_diag254`): if `|Tr|·β_Tr ≤ 256·8^{|Γ|}` then
   `SummedIntMid251` holds (diagonal triples `a=b=m` alone), and hence
   weak dense at reachable traces.  The genuinely remaining regime is
   `|Tr|·β_Tr > 256·8^{|Γ|}` (in particular `|Tr| ≫ 256·8^d`).
   At `d=0` the dense case is vacuous under Reach249
   (`beta_le_half_of_card_eq_zero249`): for `γ₁∈Γ` one has `d≥1`
   anyway.  No separate `d=0` Roth is needed or used.

2. **Elementary high-density interval Roth** (`interval_midpoint_ge254`,
   `interval_midpoint_density_ge_3q254`): for `A ⊆ [l,r] ⊆ ℤ`,
   `PInt(A) ≥ |A|²/2 − (|I|−|A|)·|I|` (generalising in-tree Sub170
   `interval_midpoint170`, whose `|C|·10 ≤ |I|` hypothesis is
   `β ≥ 9/10`; the even-pairs-in-`A` counting here improves the
   threshold to `β > √3−1`).  In particular density `β ≥ 3/4` in its
   interval gives `PInt(A) ≥ |A|²/18` (explicit `c = 1/18`).
   Transferred to `val_{γ₁}`-coordinates on the parity sublattice
   (`intMid_ge_of_val_mem_Icc254`: class vals `≡ π (mod 2)`,
   `u=(val−π)/2 ∈ [l,r]`, density `≥3/4` in `[l,r]` ⇒
   `IntMid ≥ |S|²/18`), and a partition engine
   (`sum_intMid_le_intMid_partition254`: `Σ` over pieces `≤` whole).
   This proves the per-class input with `c=1/18` in the
   single-interval high-density regime
   (`summedIntMid_of_single_interval254`).  It does **not** close the
   general case: components of a general `B_C` in `val_{γ₁}`
   coordinates have densities `β_c` with no `≥3/4` guarantee, and
   within-component triples alone are insufficient when components
   are short (cross-component principal pairs are then essential;
   numerics §below measure the within/total fraction).

3. **Sharp conditional crossover** (`summedIntMid_of_classC254`,
   `weak_dense_of_classC254`): per-class `P40(Tr_C) ≥ c·|Tr_C|²`
   for all `C` plus `β_Tr ≤ 256·c·2^{|Γ|}` implies
   `SummedIntMid251` (via Sub251 `P40_class_eq_intMid251` +
   Sub249 `sum_sq_class_ge249`), hence weak dense.  So `c=1/8`
   (Sub249 `Equidist249`) is more than enough, and the binding
   requirement is `c ≥ β/(256·2^d)` (at `d=1`: `c ≥ β/512`).

4. **In-tree Roth constants cannot supply (3)** (`sub92_insufficient254`,
   `E162_insufficient254`, `iteration162_second_trivial254`):
   * Sub92 (`roth_zmod_of_localized_step`, MidpointCount) is
     conditional on `LocalizedStep p` (not available: no in-tree
     proof; per task context false in general — not used here).
     Even granting it, at embedding density `α∈[1/4,1/2]` its
     constant `exp(−2432α⁻²log²(2/α))/16 ≤ exp(−18000)` (proved:
     exponent `≥ 2432·4·(log 4)² ≥ 18000`), so
     `c·256·2^d ≥ β > 1/2` is impossible for `d ≤ 17000`.
     Under the remaining-shape fuel bound
     `d ≤ 8ℓ+1000(ℓ+1)²`, `d ≤ 17000` is forced whenever
     `ℓ₀ = ℓ160(T0) ≤ 3` (proved arithmetic).  Crossover needs
     `d ≳ 18000`, i.e. `ℓ₀ ≥ 4` and `d` near the fuel maximum.
   * iteration162's conclusion is a disjunction whose second
     disjunct `|T0|exp(−E162ℓ) ≤ P40 T0` is **trivial** (proved:
     `E162 ≥ 0` and `P40 ≥ |T0|`), so the statement alone yields no
     quadratic Roth bound on any set (the Alt1a/dense case
     information is lost in the statement).  Even the first-form
     constant `exp(−E162ℓ)/8` (with `E162ℓ ≥ 134400000` for
     `ℓ ≥ 1`, proved; numerically `E162(log 4) ≈ 2.7·10⁸`)
     would need `d ≳ 1.3·10⁸` by the proved bound alone.
   * Hence the exact failing regime for both in-tree routes is
     `1 ≤ d ≤ 17000` (Sub92 constants; a fortiori the proved
     `ℓ₀ ≤ 3` subregime `d ≤ 16024`), resp. `d ≤ 33·10⁶`
     (E162 constants, `ℓ₀ ≤ 182`): there a Roth-on-interval input
     with `c ≥ β/(256·2^d)` at densities down to `β_c ≈ 1/2` is
     necessary and is not in-tree.  No numeric counterexample to
     `SummedIntMid251` itself was found (below): the statement is
     expected true with large margin, but a Lean proof needs a
     genuine density-`≥1/2` interval Roth with
     `c(β) ≥ β/(256·2^d)`, which neither Sub92 (conditional +
     constants) nor iteration162 (disjunction) provides.

## Numerics (`sub254_numeric.py`, output
`sub254_numeric_out.txt`; `P40` by exact chunked pair counting,
cross-checked against cyclic FFT convolution at `p=10007`: match)

`d=1`, `p=1000003` (prime), `Γ={ζ^k}`,
`k∈{1,7,1429,3336}`, `ρ₀=1/84`, `|B|=3789`,
`|B_C|=(948,947,947,947)` at every `k`; `β∈{0.51,0.75}`;
adversaries θ-slab/ends/middle, val-window, even-first,
class-concentrated, random×2, digit-first:

* Summed ratio `Σ_C P40(Tr_C)/((1/256)β|Tr|²/8) ≥ 94.77` over all
  tests (minimum at θ-ends, `β=0.75`, `k=3336`): margin `×94.8`
  over the `SummedIntMid251` requirement `≥1`.  No counterexample.
  At `β=0.51` the diagonal regime of §1 already applies
  (`|Tr|β≈987 ≤ 2048`); at `β=0.75` it is genuine
  (`|Tr|β≈2131 > 2048`).
* Per-class `P40(Tr_C)/|Tr_C|²` minima: `0.500` at `k=1`
  (structured classes), `0.125` θ-ends `β=0.51` general `k`,
  `0.123` random `β=0.51, k=7` — slightly below `1/8`, so
  Sub249's `Equidist249` constant `1/8` should not be taken
  literally at this scale; the sharp crossover of §4 needs only
  `c ≥ β/512 ≈ 0.001`.
* `f^B_{C,γ}`: `k=1`: `(1,1,0,0)`; `k=7`: `(0.572,0.570,0.430,0.429)`;
  `k=1429,3336`: `≈0.500`.  `B`-level `#{θ≥0}/|B| = 0.500` at
  every `k` (per-class balance in `[1/3,2/3]` is false at `k=1`,
  as Sub251 already noted).
* Components (maximal `u`-runs of `B_C`, parity sublattice):
  `k=1`: 1 run/class (length 947–948, within-run fraction of
  `IntMid(Tr_C)` `= 1.000`); `k=7`: 4 runs/class (length `≈237`,
  within fraction `0.52–0.54`); `k=1429`: 715 runs/class
  (length `≤2`, within fraction `0.007–0.010`); `k=3336`:
  singleton runs (within fraction `= |Tr|/ΣC = 0.007–0.010`,
  diagonal only).  So at large `k` within-component triples are
  negligible and cross-component principal pairs carry the bound —
  the component-Roth route of §2/§3 alone cannot close those cases.
* Interval-Roth worst-case search (`W ⊆ [0,400]`,
  `β∈{0.51,0.75,0.9}`, hill-climbing with exact swap deltas from
  random/prefix/ends/even-first/digit-parity starts, 4000 swaps
  each): minimum `IntMid(W)/|W|² = 0.144 / 0.278 / 0.401`
  respectively (all starts converge to `≈` the same local
  minimum), versus the `c ≥ β/512 = 0.0010/0.0015/0.0018` needed
  at `d=1` — margin `×140–220`.  Digit-parity families in
  `[0,3^t]`, `t=7,9`: ratio `0.5000` exactly at both scales.
* `d=2` spot (`p=100003`, `Γ={ζ,ζ²}`, `ρ₀=1/126`, `|B|=127`,
  only 4 of 16 classes present): summed ratio `≥ 2104`
  (diagonal-dominated at this scale).
* Crossover arithmetic: Sub92 exponent
  `E(α)=2432α⁻²log²(2/α)` is `168259` at `α=1/4`
  (`d_req ≈ 242759`) and `18695` at `α=1/2` (`d_req ≈ 26985`),
  versus fuel bound `d ≤ 8ℓ+1000(ℓ+1)²` (`5705` at `ℓ=log 4`,
  `16024` at `ℓ=3`): the Sub92 route cannot reach crossover in
  the remaining shape at small `ℓ` (proved in Lean for
  `ℓ ≤ 3`; numerically `d_req` exceeds the fuel maximum at
  every tested `ℓ`).  E162: `d_req ≈ 3.9·10⁸` at `ℓ=log 4`
  vs fuel `5705`.  Diagonal regime vs remaining shape:
  `log|Tr| > E162ℓ+log8−Loss161ℓ` exceeds
  `log(512·8^{dmax})` by orders of magnitude at `ℓ∈{log4,3,10}`
  (script §D), so §1 does not cover the remaining shape either.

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
open Erdos787Analytic.Sub251SummEquid

namespace Erdos787Analytic.Sub254SummedIntMid

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-! ## §1. Diagonal regime (unconditional) -/

/-- Diagonal triples: `|S| ≤ IntMid_z(S)` for every `S`, `z`. -/
theorem card_le_intMid254 {p : ℕ} (z : ZMod p) (S : Finset (ZMod p)) :
    S.card ≤ intMid251 z S := by
  unfold intMid251
  calc S.card = ∑ _m ∈ S, 1 := by simp
    _ ≤ ∑ m ∈ S, ((S ×ˢ S).filter
          (fun q => (q.1 - z).val + (q.2 - z).val = 2 * (m - z).val)).card := by
        refine Finset.sum_le_sum fun m hm => ?_
        refine Finset.card_pos.mpr ⟨(m, m), ?_⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hm, hm⟩, by show (m - z).val + (m - z).val = 2 * (m - z).val; omega⟩

/-- **Diagonal regime** (`summedIntMid_of_diag254`): if
`|Tr|·β_Tr ≤ 256·8^{|Γ|}` then `SummedIntMid251 Γ zc γ₁ B Tr` holds
for every `γ₁` (no Reach needed). -/
theorem summedIntMid_of_diag254 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} {B Tr : Finset (ZMod p)}
    (hdiag : (Tr.card : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ))
      ≤ 256 * (8 : ℝ) ^ Γ.card) :
    SummedIntMid251 Γ zc γ₁ B Tr := by
  unfold SummedIntMid251
  have hsum : ((Tr.card : ℝ))
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((intMid251 (zc γ₁)
            (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
    have hnat : ∑ C : Γ → ZMod 2 × ZMod 2,
          (Tr.filter (fun a => classKey249 Γ zc a = C)).card
        ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          intMid251 (zc γ₁) (Tr.filter (fun a => classKey249 Γ zc a = C)) :=
      Finset.sum_le_sum fun C _ => card_le_intMid254 _ _
    have hcast : ((∑ C : Γ → ZMod 2 × ZMod 2,
          (Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℕ) : ℝ)
        ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((intMid251 (zc γ₁)
            (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [sum_card_class249] at hcast
    exact_mod_cast hcast
  refine le_trans ?_ hsum
  by_cases hTr0 : Tr.card = 0
  · rw [show ((Tr.card : ℝ)) = 0 by exact_mod_cast hTr0]
    simp
  · have hT : (0 : ℝ) < (Tr.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hTr0
    have h8 : (0 : ℝ) < (8 : ℝ) ^ Γ.card := by positivity
    rw [div_le_iff₀ h8]
    have hkey : (1 / 256 : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2
        ≤ (Tr.card : ℝ) * (8 : ℝ) ^ Γ.card := by
      have hmul := mul_le_mul_of_nonneg_right hdiag (show (0 : ℝ) ≤ (Tr.card : ℝ) / 256 by positivity)
      have e1 : (Tr.card : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * ((Tr.card : ℝ) / 256)
          = (1 / 256 : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2 := by ring
      rw [e1] at hmul
      refine le_trans hmul ?_
      exact le_of_eq (by ring)
    exact hkey

/-- **Weak dense in the diagonal regime at reachable traces**
(`weak_dense_of_diag254`): Reach249 + `β>1/2` + diagonal hypothesis
`|Tr|·β ≤ 256·8^d` ⇒ genuine weak form.  `Γ=∅` is vacuous by
Sub249 `beta_le_half_of_card_eq_zero249`. -/
theorem weak_dense_of_diag254 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hβdense : (1 / 2 : ℝ) < (Tr.card : ℝ) / (B.card : ℝ))
    (hdiag : (Tr.card : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ))
      ≤ 256 * (8 : ℝ) ^ Γ.card) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos Γ.card with hd0 | hdpos
  · have hle := beta_le_half_of_card_eq_zero249 hR hd0
    linarith [hle, hβdense]
  · obtain ⟨γ₁, hγ₁⟩ := Finset.card_pos.mp hdpos
    obtain ⟨-, -, -, -, -, -, -, -, hTrB, -, hTrNe, -, -, -⟩ :=
      reach_characterization249 hR
    exact weak_of_summed251 (zc := zc) hpodd hγ₁ (hTrNe.mono hTrB) hTrNe
      (summedIntMid_of_diag254 (zc := zc) hdiag)

/-! ## §2. Elementary interval Roth at high density (`β ≥ 3/4`)

Generalisation of in-tree Sub170 `interval_midpoint170`
(`A ⊆ [0,L]`, missing `≤(L+1)/10` points, `|A|²/5 ≤ PInt A`):
counting even-sum pairs *inside* `A` (instead of inside the whole
interval) gives `PInt(A) ≥ |A|²/2 − (|I|−|A|)·|I|`, positive iff
`β²/2 > 1−β`, i.e. `β > √3−1 ≈ 0.732`; at `β ≥ 3/4` the constant
is `1/18`. -/

theorem midpoint_mem_Icc254 {l r x y : ℤ}
    (hx : x ∈ Finset.Icc l r) (hy : y ∈ Finset.Icc l r)
    (hs : Even (x + y)) : (x + y) / 2 ∈ Finset.Icc l r := by
  obtain ⟨k, hk⟩ := hs
  have hkk : (x + y) / 2 = k := by omega
  rw [hkk]
  rw [Finset.mem_Icc] at hx hy ⊢
  constructor <;> omega

/-- **Interval midpoint, density form** (`interval_midpoint_ge254`):
for `A ⊆ [l,r] ⊆ ℤ`,
`|A|²/2 − (|I|−|A|)·|I| ≤ PInt170 A` where `I=[l,r]`. -/
theorem interval_midpoint_ge254 {l r : ℤ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc l r) :
    ((A.card : ℝ)) ^ 2 / 2
      - (((Finset.Icc l r).card : ℝ) - (A.card : ℝ))
        * ((Finset.Icc l r).card : ℝ)
      ≤ (Sub170Midpoint.PInt170 A : ℝ) := by
  classical
  set I := Finset.Icc l r with hIdef
  set C := I \ A with hCdef
  set EvenA := (A ×ˢ A).filter (fun q => Even (q.1 + q.2)) with hEvenAdef
  set Good := (A ×ˢ A).filter (fun q => Even (q.1 + q.2) ∧ (q.1 + q.2) / 2 ∈ A)
    with hGooddef
  set BadM := (A ×ˢ A).filter (fun q => Even (q.1 + q.2) ∧ (q.1 + q.2) / 2 ∈ C)
    with hBadMdef
  have hcover : EvenA ⊆ Good ∪ BadM := by
    intro q hq
    rw [hEvenAdef, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨hq1, hq2⟩ := hq.1
    by_cases hmidA : (q.1 + q.2) / 2 ∈ A
    · refine Finset.mem_union_left _ ?_
      rw [hGooddef, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hq1, hq2⟩, hq.2, hmidA⟩
    · refine Finset.mem_union_right _ ?_
      rw [hBadMdef, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hq1, hq2⟩, hq.2, ?_⟩
      rw [hCdef, Finset.mem_sdiff]
      exact ⟨midpoint_mem_Icc254 (hA hq1) (hA hq2) hq.2, hmidA⟩
  have hcardcover : EvenA.card ≤ Good.card + BadM.card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  have hBadM : BadM.card ≤ I.card * C.card := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun q : ℤ × ℤ => (q.1 + q.2) / 2) ?_ I.card ?_
    · intro q hq
      rw [hBadMdef, Finset.mem_filter] at hq
      exact hq.2.2
    · intro b _
      refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        rw [hBadMdef, Finset.mem_filter, Finset.mem_product] at hq
        exact hA hq.1.1.1
      · intro q hq r hr hqr
        rw [Finset.mem_coe, Finset.mem_filter] at hq hr
        obtain ⟨hq1, hq2⟩ := hq
        obtain ⟨hr1, hr2⟩ := hr
        rw [hBadMdef, Finset.mem_filter] at hq1 hr1
        have hqr1 : q.1 = r.1 := hqr
        have eq1 : q.1 + q.2 = 2 * b := by
          have h := Sub170Midpoint.eq_two_mul_ediv_two_of_even170 hq1.2.1
          rw [hq2] at h
          exact h
        have eq2 : r.1 + r.2 = 2 * b := by
          have h := Sub170Midpoint.eq_two_mul_ediv_two_of_even170 hr1.2.1
          rw [hr2] at h
          exact h
        exact Prod.ext hqr1 (by omega)
  have hGoodP : Good.card ≤ Sub170Midpoint.PInt170 A := by
    have hsig : (A.sigma (fun z => (A ×ˢ A).filter
        (fun q => q.1 + q.2 = z + z))).card = Sub170Midpoint.PInt170 A := by
      simp [Sub170Midpoint.PInt170, Sub170Midpoint.repInt170, Finset.card_sigma]
    rw [← hsig]
    refine Finset.card_le_card_of_injOn (fun q => ⟨(q.1 + q.2) / 2, q⟩) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, hGooddef, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hq1, hq2⟩, heven, hmid⟩ := hq
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨hmid, ?_⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hq1, hq2⟩, ?_⟩
      obtain ⟨k, hk⟩ := heven
      have hmidk : (q.1 + q.2) / 2 = k := by omega
      show q.1 + q.2 = (q.1 + q.2) / 2 + (q.1 + q.2) / 2
      rw [hmidk]
      omega
    · intro q _ r _ h
      have h2 := congrArg Sigma.snd h
      simpa using h2
  have hEvenAge : ((A.card : ℝ)) ^ 2 / 2 ≤ (EvenA.card : ℝ) := by
    set E := A.filter (fun x => Even x) with hEdef
    set O := A.filter (fun x => ¬ Even x) with hOdef
    have hEO : E.card + O.card = A.card :=
      Finset.card_filter_add_card_filter_not (fun x => Even x)
    have hsub : (E ×ˢ E) ∪ (O ×ˢ O) ⊆ EvenA := by
      intro q hq
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hq
      rw [hEvenAdef, Finset.mem_filter, Finset.mem_product]
      rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · rw [hEdef, Finset.mem_filter] at hq1 hq2
        exact ⟨⟨hq1.1, hq2.1⟩, hq1.2.add hq2.2⟩
      · rw [hOdef, Finset.mem_filter] at hq1 hq2
        refine ⟨⟨hq1.1, hq2.1⟩, ?_⟩
        rw [Int.even_add]
        exact iff_of_false hq1.2 hq2.2
    have hdisj : Disjoint (E ×ˢ E) (O ×ˢ O) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Finset.mem_product] at hq1 hq2
      rw [hEdef, Finset.mem_filter] at hq1
      rw [hOdef, Finset.mem_filter] at hq2
      exact hq2.1.2 hq1.1.2
    have hunion : ((E ×ˢ E) ∪ (O ×ˢ O)).card = E.card ^ 2 + O.card ^ 2 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product,
        Finset.card_product]
      ring
    have hleNat : E.card ^ 2 + O.card ^ 2 ≤ EvenA.card := by
      rw [← hunion]
      exact Finset.card_le_card hsub
    have hleR : ((E.card : ℝ)) ^ 2 + ((O.card : ℝ)) ^ 2 ≤ (EvenA.card : ℝ) := by
      exact_mod_cast hleNat
    have hsumR : ((E.card : ℝ)) + ((O.card : ℝ)) = ((A.card : ℕ) : ℝ) := by
      exact_mod_cast hEO
    nlinarith [hleR, hsumR, sq_nonneg ((E.card : ℝ) - (O.card : ℝ))]
  have hAcard : A.card ≤ I.card := Finset.card_le_card hA
  have hCcardR : (C.card : ℝ) = (I.card : ℝ) - (A.card : ℝ) := by
    have h1 : (I \ A).card = I.card - (A ∩ I).card := Finset.card_sdiff
    rw [Finset.inter_eq_left.mpr hA] at h1
    rw [hCdef, h1]
    exact Nat.cast_sub hAcard
  have hBadMR : (BadM.card : ℝ) ≤ (I.card : ℝ) * (C.card : ℝ) := by
    exact_mod_cast hBadM
  rw [hCcardR] at hBadMR
  have hcardcoverR : (EvenA.card : ℝ) ≤ (Good.card : ℝ) + (BadM.card : ℝ) := by
    exact_mod_cast hcardcover
  have hGoodR : (Good.card : ℝ) ≤ (Sub170Midpoint.PInt170 A : ℝ) := by
    exact_mod_cast hGoodP
  rw [hIdef] at hBadMR ⊢
  nlinarith [hEvenAge, hcardcoverR, hBadMR, hGoodR]

/-- **Density `≥3/4` interval bound** (`interval_midpoint_density_ge_3q254`):
`A ⊆ [l,r]`, `|A|/|I| ≥ 3/4` ⇒ `|A|²/18 ≤ PInt170 A`. -/
theorem interval_midpoint_density_ge_3q254 {l r : ℤ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc l r)
    (hN : 0 < (Finset.Icc l r).card)
    (hdense : (3 / 4 : ℝ) ≤ (A.card : ℝ) / ((Finset.Icc l r).card : ℝ)) :
    ((A.card : ℝ)) ^ 2 / 18 ≤ (Sub170Midpoint.PInt170 A : ℝ) := by
  set N : ℝ := ((Finset.Icc l r).card : ℝ) with hNdef
  set a : ℝ := (A.card : ℝ) with hadef
  have hNpos : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast hN
  have hadd : (3 / 4 : ℝ) * N ≤ a := (le_div_iff₀ hNpos).mp hdense
  have h1 : (N - a) * N ≤ (N / 4) * N :=
    mul_le_mul_of_nonneg_right (by linarith) hNpos.le
  have hNlea : N ≤ 4 * a / 3 := by linarith
  have h2 : N * N ≤ (4 * a / 3) * (4 * a / 3) :=
    mul_le_mul hNlea hNlea hNpos.le (by positivity)
  have hmain := interval_midpoint_ge254 hA
  rw [← hNdef, ← hadef] at hmain
  nlinarith [hmain, h1, h2]

/-! ## §3. Transfer to `val_{γ₁}`-coordinates on the parity sublattice

A corrected Sub249 class fixes `(a−zc γ₁).val % 2 = π`.  Write
`u(a) = ((a−zc γ₁).val − π)/2 ∈ ℕ` (the parity sublattice, where
integer APs in `val` correspond bijectively to integer APs in `u`).
On this sublattice §2 applies verbatim. -/

/-- `u`-coordinate of `a` at centre `z`, parity `π`. -/
def ucoord254 {p : ℕ} (z : ZMod p) (π : ℕ) (a : ZMod p) : ℤ :=
  ((((a - z).val - π) / 2 : ℕ) : ℤ)

/-- Inverse of `ucoord254` on the parity sublattice. -/
def prep254 {p : ℕ} (z : ZMod p) (π : ℕ) (t : ℤ) : ZMod p :=
  z + (((2 * t.toNat + π : ℕ)) : ZMod p)

theorem prep254_ucoord254 {p : ℕ} [NeZero p] {z a : ZMod p} {π : ℕ} (hπ : π ≤ 1)
    (hpar : (a - z).val % 2 = π) :
    prep254 z π (ucoord254 z π a) = a := by
  have hnat : 2 * (((a - z).val - π) / 2) + π = (a - z).val := by omega
  unfold prep254 ucoord254
  simp only [Int.toNat_natCast]
  rw [hnat, ZMod.natCast_zmod_val]
  abel

/-- `ucoord254` is injective on a parity-fixed set. -/
theorem ucoord254_injOn {p : ℕ} [NeZero p] {z : ZMod p} {π : ℕ} (hπ : π ≤ 1)
    {S : Finset (ZMod p)} (hpar : ∀ a ∈ S, (a - z).val % 2 = π) :
    Set.InjOn (ucoord254 z π) S := by
  intro a ha b hb hab
  have hpa := hpar a (Finset.mem_coe.mp ha)
  have hpb := hpar b (Finset.mem_coe.mp hb)
  have hdiv : ((a - z).val - π) / 2 = ((b - z).val - π) / 2 := by
    unfold ucoord254 at hab
    exact_mod_cast hab
  have hval : (a - z).val = (b - z).val := by omega
  have e1 : (((a - z).val : ℕ) : ZMod p) = a - z := ZMod.natCast_zmod_val _
  have e2 : (((b - z).val : ℕ) : ZMod p) = b - z := ZMod.natCast_zmod_val _
  have hsub : a - z = b - z := by rw [← e1, ← e2, hval]
  linear_combination hsub

/-- **Transfer** (`PInt_le_intMid_parity254`): `PInt` of the `u`-image
is `≤ IntMid_z(S)` (injection of ℤ-triples into `val`-triples). -/
theorem PInt_le_intMid_parity254 {p : ℕ} [Fact p.Prime] (hp : 0 < p)
    (z : ZMod p) (S : Finset (ZMod p)) (π : ℕ) (hπ : π ≤ 1)
    (hpar : ∀ a ∈ S, (a - z).val % 2 = π) :
    Sub170Midpoint.PInt170 (S.image (ucoord254 z π)) ≤ intMid251 z S := by
  haveI : NeZero p := ⟨hp.ne'⟩
  set A := S.image (ucoord254 z π) with hAdef
  have hLHS : (A.sigma (fun y => (A ×ˢ A).filter
        (fun q => q.1 + q.2 = y + y))).card
      = Sub170Midpoint.PInt170 A := by
    simp [Sub170Midpoint.PInt170, Sub170Midpoint.repInt170, Finset.card_sigma]
  have hRHS : (S.sigma (fun m => (S ×ˢ S).filter
        (fun q => (q.1 - z).val + (q.2 - z).val = 2 * (m - z).val))).card
      = intMid251 z S := by
    simp [intMid251, Finset.card_sigma]
  rw [← hLHS, ← hRHS]
  refine Finset.card_le_card_of_injOn
    (fun x => ⟨prep254 z π x.1, (prep254 z π x.2.1, prep254 z π x.2.2)⟩) ?_ ?_
  · intro x hx
    obtain ⟨y, q⟩ := x
    obtain ⟨q1, q2⟩ := q
    rw [Finset.mem_coe, Finset.mem_sigma] at hx ⊢
    obtain ⟨hy, hq⟩ := hx
    rw [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, hqeq⟩ := hq
    obtain ⟨my, hmy, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hq2
    have e1 := prep254_ucoord254 hπ (hpar a1 ha1)
    have e2 := prep254_ucoord254 hπ (hpar a2 ha2)
    have em := prep254_ucoord254 hπ (hpar my hmy)
    dsimp only at hqeq ⊢
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · rw [em]; exact hmy
    · rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ha1, ha2⟩, ?_⟩
      rw [em]
      have hpa1 := hpar a1 ha1
      have hpa2 := hpar a2 ha2
      have hpm := hpar my hmy
      have hnat : ((a1 - z).val - π) / 2 + ((a2 - z).val - π) / 2
          = 2 * (((my - z).val - π) / 2) := by
        have hcast := hqeq
        unfold ucoord254 at hcast
        have h2 : ((a1 - z).val - π) / 2 + ((a2 - z).val - π) / 2
            = ((my - z).val - π) / 2 + ((my - z).val - π) / 2 := by
          exact_mod_cast hcast
        omega
      show (a1 - z).val + (a2 - z).val = 2 * (my - z).val
      omega
  · intro x hx x' hx' hxx
    obtain ⟨y, q⟩ := x
    obtain ⟨q1, q2⟩ := q
    obtain ⟨y', q1', q2'⟩ := x'
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hx'
    obtain ⟨hy, hq⟩ := hx
    obtain ⟨hy', hq'⟩ := hx'
    rw [Finset.mem_filter, Finset.mem_product] at hq hq'
    obtain ⟨⟨hq1, hq2⟩, -⟩ := hq
    obtain ⟨⟨hq1', hq2'⟩, -⟩ := hq'
    obtain ⟨my, hmy, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨my', hmy', rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨a1', ha1', rfl⟩ := Finset.mem_image.mp hq1'
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hq2
    obtain ⟨a2', ha2', rfl⟩ := Finset.mem_image.mp hq2'
    have hprepy : prep254 z π (ucoord254 z π my)
        = prep254 z π (ucoord254 z π my') := congrArg Sigma.fst hxx
    have hprep1 : prep254 z π (ucoord254 z π a1)
        = prep254 z π (ucoord254 z π a1') := by
      have h := congrArg Sigma.snd hxx
      exact congrArg Prod.fst h
    have hprep2 : prep254 z π (ucoord254 z π a2)
        = prep254 z π (ucoord254 z π a2') := by
      have h := congrArg Sigma.snd hxx
      exact congrArg Prod.snd h
    rw [prep254_ucoord254 hπ (hpar my hmy),
      prep254_ucoord254 hπ (hpar my' hmy')] at hprepy
    rw [prep254_ucoord254 hπ (hpar a1 ha1),
      prep254_ucoord254 hπ (hpar a1' ha1')] at hprep1
    rw [prep254_ucoord254 hπ (hpar a2 ha2),
      prep254_ucoord254 hπ (hpar a2' ha2')] at hprep2
    rw [hprepy, hprep1, hprep2]

/-- **Single-interval high-density class bound**
(`intMid_ge_of_val_mem_Icc254`): if `S` has fixed `val` parity `π`,
`u`-coordinates in `[l,r]`, density `≥3/4` there, then
`|S|²/18 ≤ IntMid_z(S)`. -/
theorem intMid_ge_of_val_mem_Icc254 {p : ℕ} [Fact p.Prime]
    (z : ZMod p) (S : Finset (ZMod p)) (π l r : ℕ) (hπ : π ≤ 1) (hlr : l ≤ r)
    (hpar : ∀ a ∈ S, (a - z).val % 2 = π)
    (hmem : ∀ a ∈ S, l ≤ ((a - z).val - π) / 2 ∧ ((a - z).val - π) / 2 ≤ r)
    (hdense : (3 / 4 : ℝ) ≤ (S.card : ℝ) / (((r + 1 - l : ℕ)) : ℝ)) :
    (S.card : ℝ) ^ 2 / 18 ≤ ((intMid251 z S : ℕ) : ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  set A := S.image (ucoord254 z π) with hAdef
  have hAcard : A.card = S.card :=
    Finset.card_image_of_injOn (ucoord254_injOn hπ hpar)
  have hAsub : A ⊆ Finset.Icc (l : ℤ) (r : ℤ) := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_Icc]
    obtain ⟨h1, h2⟩ := hmem a ha
    unfold ucoord254
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hNcard : (Finset.Icc (l : ℤ) (r : ℤ)).card = r + 1 - l := by
    have e : ((r : ℤ) + 1 - (l : ℤ)) = (((r + 1 - l : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega : l ≤ r + 1)]
      push_cast
      ring
    rw [Int.card_Icc, e, Int.toNat_natCast]
  have hNpos : 0 < (Finset.Icc (l : ℤ) (r : ℤ)).card := by
    rw [hNcard]
    omega
  have hdense' : (3 / 4 : ℝ) ≤ (A.card : ℝ) / ((Finset.Icc (l : ℤ) (r : ℤ)).card : ℝ) := by
    rw [hAcard, hNcard]
    exact hdense
  have hbound := interval_midpoint_density_ge_3q254 hAsub hNpos hdense'
  rw [hAcard] at hbound
  refine le_trans hbound ?_
  exact_mod_cast PInt_le_intMid_parity254 hp z S π hπ hpar

/-- **Partition engine** (`sum_intMid_le_intMid_partition254`):
for a disjoint partition `S = ⨆ i, P i`,
`Σ i, IntMid_z(P i) ≤ IntMid_z(S)` (within-piece triples are
global triples). -/
theorem sum_intMid_le_intMid_partition254 {ι : Type*} {p : ℕ} (z : ZMod p)
    {S : Finset (ZMod p)} {s : Finset ι} {P : ι → Finset (ZMod p)}
    (hdisj : (s : Set ι).Pairwise (Function.onFun Disjoint P))
    (hunion : s.biUnion P = S) :
    (∑ i ∈ s, intMid251 z (P i)) ≤ intMid251 z S := by
  have hsub : ∀ i ∈ s, P i ⊆ S := by
    intro i hi y hy
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨i, hi, hy⟩
  unfold intMid251
  calc (∑ i ∈ s, ∑ m ∈ P i, ((P i ×ˢ P i).filter
          (fun q => (q.1 - z).val + (q.2 - z).val = 2 * (m - z).val)).card)
      ≤ ∑ i ∈ s, ∑ m ∈ P i, ((S ×ˢ S).filter
          (fun q => (q.1 - z).val + (q.2 - z).val = 2 * (m - z).val)).card := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m _ => ?_
        refine Finset.card_le_card fun q hq => ?_
        rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hsub i hi hq.1.1, hsub i hi hq.1.2⟩, hq.2⟩
    _ = ∑ m ∈ s.biUnion P, ((S ×ˢ S).filter
          (fun q => (q.1 - z).val + (q.2 - z).val = 2 * (m - z).val)).card :=
        (Finset.sum_biUnion hdisj).symm
    _ = ∑ m ∈ S, ((S ×ˢ S).filter
          (fun q => (q.1 - z).val + (q.2 - z).val = 2 * (m - z).val)).card := by
        rw [hunion]

/-! ## §4. Sharp conditional crossover from a per-class Roth input -/

/-- **Class-Roth crossover** (`summedIntMid_of_classC254`): per-class
`P40(Tr_C) ≥ c·|Tr_C|²` plus `β_Tr ≤ 256·c·2^{|Γ|}` implies
`SummedIntMid251`.  Binding requirement: `c ≥ β/(256·2^d)`. -/
theorem summedIntMid_of_classC254 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ) {B Tr : Finset (ZMod p)}
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ C : Γ → ZMod 2 × ZMod 2,
      c * ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2
        ≤ ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
    (hcβ : ((Tr.card : ℝ) / (B.card : ℝ)) ≤ c * 256 * (2 : ℝ) ^ Γ.card) :
    SummedIntMid251 Γ zc γ₁ B Tr := by
  have heqsum : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((intMid251 (zc γ₁)
          (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
      = ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← P40_class_eq_intMid251 hpodd hγ₁ Tr C]
  have hge1 : (∑ C : Γ → ZMod 2 × ZMod 2,
        c * ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) :=
    Finset.sum_le_sum fun C _ => hc C
  rw [← Finset.mul_sum] at hge1
  have hCS := sum_sq_class_ge249 Γ zc Tr
  have hcle : c * ((Tr.card : ℝ) ^ 2 / (4 : ℝ) ^ Γ.card)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hCS hc0) hge1
  have h8d : (8 : ℝ) ^ Γ.card = (4 : ℝ) ^ Γ.card * (2 : ℝ) ^ Γ.card := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
  have hβ2 : ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2 / 256
      ≤ c * (2 : ℝ) ^ Γ.card * (Tr.card : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcβ
      (show (0 : ℝ) ≤ (Tr.card : ℝ) ^ 2 / 256 by positivity)
    refine le_trans (le_of_eq (by ring : ((Tr.card : ℝ) / (B.card : ℝ))
      * (Tr.card : ℝ) ^ 2 / 256
        = ((Tr.card : ℝ) / (B.card : ℝ)) * ((Tr.card : ℝ) ^ 2 / 256))) ?_
    refine le_trans hmul (le_of_eq (by ring))
  have hkey : (1 / 256 : ℝ) * ((Tr.card : ℝ) / (B.card : ℝ)) * (Tr.card : ℝ) ^ 2
        / (8 : ℝ) ^ Γ.card
      ≤ c * ((Tr.card : ℝ) ^ 2 / (4 : ℝ) ^ Γ.card) := by
    rw [h8d, div_le_iff₀ (by positivity : (0 : ℝ)
      < (4 : ℝ) ^ Γ.card * (2 : ℝ) ^ Γ.card)]
    have h4ne : ((4 : ℝ) ^ Γ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    have heq : c * ((Tr.card : ℝ) ^ 2 / (4 : ℝ) ^ Γ.card)
        * ((4 : ℝ) ^ Γ.card * (2 : ℝ) ^ Γ.card)
        = c * (2 : ℝ) ^ Γ.card * (Tr.card : ℝ) ^ 2 := by
      field_simp
    rw [heq]
    nlinarith [hβ2]
  unfold SummedIntMid251
  rw [heqsum]
  exact le_trans hkey hcle

/-- **Weak dense from per-class Roth** (`weak_dense_of_classC254`). -/
theorem weak_dense_of_classC254 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hβdense : (1 / 2 : ℝ) < (Tr.card : ℝ) / (B.card : ℝ))
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ C : Γ → ZMod 2 × ZMod 2,
      c * ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2
        ≤ ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
    (hcβ : ((Tr.card : ℝ) / (B.card : ℝ)) ≤ c * 256 * (2 : ℝ) ^ Γ.card) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) :=
  weak_dense_of_reach_summed251' hpodd hR hβdense
    (fun γ₁ hγ₁ => summedIntMid_of_classC254 (zc := zc) hpodd hγ₁ hc0 hc hcβ)

/-- **Single-interval high-density regime**
(`summedIntMid_of_single_interval254`): if every class `Tr_C` has
`val_{γ₁}`-parity `π_C` and `u`-coordinates in one interval
`[l_C, r_C]` at density `≥3/4`, then `SummedIntMid251` holds
unconditionally (per-class `c=1/18` from §3 + crossover §4). -/
theorem summedIntMid_of_single_interval254 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ) {B Tr : Finset (ZMod p)}
    (hβle : ((Tr.card : ℝ) / (B.card : ℝ)) ≤ 1)
    (hSI : ∀ C : Γ → ZMod 2 × ZMod 2, ∃ π l r : ℕ, π ≤ 1 ∧ l ≤ r ∧
      (∀ a ∈ Tr.filter (fun a => classKey249 Γ zc a = C),
        (a - zc γ₁).val % 2 = π) ∧
      (∀ a ∈ Tr.filter (fun a => classKey249 Γ zc a = C),
        l ≤ ((a - zc γ₁).val - π) / 2 ∧ ((a - zc γ₁).val - π) / 2 ≤ r) ∧
      ((3 / 4 : ℝ) ≤ ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        / (((r + 1 - l : ℕ)) : ℝ))) :
    SummedIntMid251 Γ zc γ₁ B Tr := by
  refine summedIntMid_of_classC254 (zc := zc) hpodd hγ₁ (c := 1 / 18)
    (by norm_num) ?_ ?_
  · intro C
    obtain ⟨π, l, r, hπ, hlr, hpar, hmem, hdense⟩ := hSI C
    have hbound := intMid_ge_of_val_mem_Icc254 (zc γ₁)
      (Tr.filter (fun a => classKey249 Γ zc a = C)) π l r hπ hlr hpar hmem hdense
    rw [P40_class_eq_intMid251 hpodd hγ₁ Tr C]
    have e : (1 / 18 : ℝ)
        * ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2
        = ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2 / 18 := by
      ring
    rw [e]
    exact hbound
  · have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ Γ.card := one_le_pow₀ (by norm_num)
    have hge : (1 : ℝ) ≤ (1 / 18 : ℝ) * 256 * (2 : ℝ) ^ Γ.card := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 256 / 18 by norm_num)
        (show (0 : ℝ) ≤ (2 : ℝ) ^ Γ.card - 1 by linarith)]
    linarith [hβle, hge]

/-! ## §5. Crossover obstruction: in-tree Roth constants are too small -/

theorem exp_neg_le254 {x : ℝ} {N : ℕ} (hN : (N : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((2 : ℝ) ^ N)⁻¹ := by
  calc Real.exp (-x) ≤ Real.exp (-(N : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (N : ℝ))⁻¹ := Real.exp_neg _
    _ ≤ ((2 : ℝ) ^ N)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) (pow_pos (by norm_num) _)).mpr
          (Sub160AlignedIteration.exp_nat_ge_two_pow160 N)

theorem pow_two_inv_mul_le254 {d N : ℕ} (hd : d + 9 ≤ N) :
    ((2 : ℝ) ^ N)⁻¹ * 256 * (2 : ℝ) ^ d ≤ 1 / 2 := by
  have e : ((2 : ℝ) ^ N)⁻¹ * 256 * (2 : ℝ) ^ d
      = (256 * (2 : ℝ) ^ d) / (2 : ℝ) ^ N := by
    rw [div_eq_mul_inv]; ring
  rw [e, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) N)]
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
  rw [h256, ← pow_add]
  have hle : 8 + d ≤ N' := by omega
  calc (2 : ℝ) ^ (8 + d) ≤ (2 : ℝ) ^ N' :=
        pow_le_pow_right₀ (by norm_num) hle
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (N' + 1) := by rw [pow_succ]; ring

/-- Sub92 exponent lower bound at embedding density `α∈[1/4,1/2]`:
`2432α⁻²log²(2/α) ≥ 18000`. -/
theorem sub92_exponent_ge254 {α : ℝ} (h1 : (1 / 4 : ℝ) ≤ α) (h2 : α ≤ 1 / 2) :
    (18000 : ℝ) ≤ (2432 / α ^ 2) * (Real.log (2 / α)) ^ 2 := by
  have hαpos : (0 : ℝ) < α := by linarith
  have hα2 : α ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hαpos.le h2 2
    norm_num at h
    exact h
  have hinv : (4 : ℝ) ≤ 1 / α ^ 2 := by
    have h := one_div_le_one_div_of_le (pow_pos hαpos 2) hα2
    norm_num at h
    rwa [one_div]
  have hcoef : (2432 : ℝ) * 4 ≤ 2432 / α ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have h4 : (4 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hαpos]; linarith
  have hlog4le : Real.log 4 ≤ Real.log (2 / α) :=
    Real.log_le_log (by norm_num) h4
  have hlog4ge : (69 / 50 : ℝ) ≤ Real.log 4 := by
    have h := Real.log_two_gt_d9
    have e : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      simp [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    rw [e]; linarith
  have hlogsq : (19 / 10 : ℝ) ≤ (Real.log (2 / α)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 69 / 50 by norm_num)
      (le_trans hlog4ge hlog4le) 2
    norm_num at hsq
    linarith
  have hmul := mul_le_mul hcoef hlogsq (by norm_num) (by positivity)
  norm_num at hmul
  linarith

/-- **Sub92 constants insufficient for `d ≤ 17991`**
(`sub92_insufficient254`): even granting `LocalizedStep`, the Sub92
constant `exp(−2432α⁻²log²(2/α))/16` at `α∈[1/4,1/2]` cannot meet
`c·256·2^d ≥ β` for `β>1/2` when `d+9 ≤ 18000`. -/
theorem sub92_insufficient254 {α β : ℝ} {d : ℕ}
    (h1 : (1 / 4 : ℝ) ≤ α) (h2 : α ≤ 1 / 2) (hβ : (1 / 2 : ℝ) < β)
    (hd : d + 9 ≤ 18000) :
    ¬ (Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 16
      * 256 * (2 : ℝ) ^ d ≥ β) := by
  intro hge
  have hexp : Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2))
      ≤ ((2 : ℝ) ^ 18000)⁻¹ :=
    exp_neg_le254 (by simpa using sub92_exponent_ge254 h1 h2)
  have hle : Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 16
      * 256 * (2 : ℝ) ^ d ≤ 1 / 2 := by
    have h16 : Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 16
        ≤ ((2 : ℝ) ^ 18000)⁻¹ :=
      le_trans (div_le_self (Real.exp_pos _).le (by norm_num)) hexp
    have hnn : (0 : ℝ) ≤ 256 * (2 : ℝ) ^ d :=
      mul_nonneg (by norm_num) (pow_nonneg (by norm_num) d)
    have hmul := mul_le_mul_of_nonneg_right h16 hnn
    have hle1 : Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 16
        * 256 * (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ 18000)⁻¹ * 256 * (2 : ℝ) ^ d := by
      have e1 : Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 16
          * 256 * (2 : ℝ) ^ d
          = (Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 16)
            * (256 * (2 : ℝ) ^ d) := by ring
      have e2 : ((2 : ℝ) ^ 18000)⁻¹ * 256 * (2 : ℝ) ^ d
          = ((2 : ℝ) ^ 18000)⁻¹ * (256 * (2 : ℝ) ^ d) := by ring
      rw [e1, e2]
      exact hmul
    exact le_trans hle1 (pow_two_inv_mul_le254 hd)
  linarith

theorem E162_ge254 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    134400000 ≤ Sub168Iteration162.E162 ℓ := by
  have hLoss : (33600000 : ℝ) ≤ Loss161 ℓ := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ ℓ + 1 by linarith) 4
    norm_num at h
    unfold Loss161
    linarith
  rw [Sub168Iteration162.E162_eq_E161]
  show (134400000 : ℝ) ≤ 4 * Loss161 ℓ + ℓ + 5
  linarith

/-- **E162 constants insufficient for `d+9 ≤ 134400000`**
(`E162_insufficient254`). -/
theorem E162_insufficient254 {β ℓ : ℝ} {d : ℕ}
    (hℓ : 1 ≤ ℓ) (hβ : (1 / 2 : ℝ) < β) (hd : d + 9 ≤ 134400000) :
    ¬ (Real.exp (-(Sub168Iteration162.E162 ℓ)) / 8
      * 256 * (2 : ℝ) ^ d ≥ β) := by
  intro hge
  have hexp : Real.exp (-(Sub168Iteration162.E162 ℓ))
      ≤ ((2 : ℝ) ^ 134400000)⁻¹ :=
    exp_neg_le254 (by simpa using E162_ge254 hℓ)
  have hle : Real.exp (-(Sub168Iteration162.E162 ℓ)) / 8
      * 256 * (2 : ℝ) ^ d ≤ 1 / 2 := by
    have h8 : Real.exp (-(Sub168Iteration162.E162 ℓ)) / 8
        ≤ ((2 : ℝ) ^ 134400000)⁻¹ :=
      le_trans (div_le_self (Real.exp_pos _).le (by norm_num)) hexp
    have hnn : (0 : ℝ) ≤ 256 * (2 : ℝ) ^ d :=
      mul_nonneg (by norm_num) (pow_nonneg (by norm_num) d)
    have hmul := mul_le_mul_of_nonneg_right h8 hnn
    have hle1 : Real.exp (-(Sub168Iteration162.E162 ℓ)) / 8
        * 256 * (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ 134400000)⁻¹ * 256 * (2 : ℝ) ^ d := by
      have e1 : Real.exp (-(Sub168Iteration162.E162 ℓ)) / 8
          * 256 * (2 : ℝ) ^ d
          = (Real.exp (-(Sub168Iteration162.E162 ℓ)) / 8)
            * (256 * (2 : ℝ) ^ d) := by ring
      have e2 : ((2 : ℝ) ^ 134400000)⁻¹ * 256 * (2 : ℝ) ^ d
          = ((2 : ℝ) ^ 134400000)⁻¹ * (256 * (2 : ℝ) ^ d) := by ring
      rw [e1, e2]
      exact hmul
    exact le_trans hle1 (pow_two_inv_mul_le254 hd)
  linarith

/-- **iteration162 second disjunct is trivial**
(`iteration162_second_trivial254`): under its nonempty/`α≤1/2`
hypotheses the linear disjunct follows from `P40 ≥ |T0|` alone, so
the disjunctive statement gives no quadratic Roth bound. -/
theorem iteration162_second_trivial254 {p : ℕ} [Fact p.Prime]
    {T0 : Finset (ZMod p)} (hT : T0.Nonempty)
    (hα : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    (T0.card : ℝ)
      * Real.exp (-(Sub168Iteration162.E162 (ℓ160 T0)))
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hT) hpposR
  have hℓnn : (0 : ℝ) ≤ ℓ160 T0 := by
    unfold ℓ160
    apply Real.log_nonneg
    rw [le_div_iff₀ hαpos]
    linarith
  have hE : (0 : ℝ) ≤ Sub168Iteration162.E162 (ℓ160 T0) := by
    rw [Sub168Iteration162.E162_eq_E161]
    show (0 : ℝ) ≤ 4 * Loss161 (ℓ160 T0) + ℓ160 T0 + 5
    have hL := Loss161_nonneg (ℓ160 T0)
    linarith
  have hexp1 : Real.exp (-(Sub168Iteration162.E162 (ℓ160 T0))) ≤ 1 := by
    calc Real.exp (-(Sub168Iteration162.E162 (ℓ160 T0)))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  calc (T0.card : ℝ) * Real.exp (-(Sub168Iteration162.E162 (ℓ160 T0)))
      ≤ (T0.card : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _)
    _ = (T0.card : ℝ) := mul_one _
    _ ≤ ((P40 T0 : ℕ) : ℝ) := by exact_mod_cast card_le_P40 T0

/-- Fuel bound forces `d ≤ 17000` when `ℓ₀ ≤ 3`, where Sub92
constants are insufficient (`sub92_insufficient_of_ell_le_three254`). -/
theorem sub92_insufficient_of_ell_le_three254 {α β ℓ : ℝ} {d : ℕ}
    (hα1 : (1 / 4 : ℝ) ≤ α) (hα2 : α ≤ 1 / 2) (hβ : (1 / 2 : ℝ) < β)
    (hℓ1 : 1 ≤ ℓ) (hℓ3 : ℓ ≤ 3)
    (hd : (d : ℝ) ≤ 8 * ℓ + 1000 * (ℓ + 1) ^ 2) :
    ¬ (Real.exp (-((2432 / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 16
      * 256 * (2 : ℝ) ^ d ≥ β) := by
  have hsq : (ℓ + 1) ^ 2 ≤ 16 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 4 by linarith) 2
    norm_num at h
    exact h
  have hdR : (d : ℝ) ≤ 16024 := by linarith [hd, hsq]
  have hdN : d ≤ 16024 := by exact_mod_cast hdR
  exact sub92_insufficient254 hα1 hα2 hβ (by omega)

/-- Fuel bound forces `d+9 ≤ 134400000` when `ℓ₀ ≤ 182`, where
E162 constants are insufficient (`E162_insufficient_of_ell_le254`). -/
theorem E162_insufficient_of_ell_le254 {β ℓ : ℝ} {d : ℕ}
    (hβ : (1 / 2 : ℝ) < β) (hℓ1 : 1 ≤ ℓ) (hℓ182 : ℓ ≤ 182)
    (hd : (d : ℝ) ≤ 8 * ℓ + 1000 * (ℓ + 1) ^ 2) :
    ¬ (Real.exp (-(Sub168Iteration162.E162 ℓ)) / 8
      * 256 * (2 : ℝ) ^ d ≥ β) := by
  have hsq : (ℓ + 1) ^ 2 ≤ 33489 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 183 by linarith) 2
    norm_num at h
    exact h
  have hdR : (d : ℝ) ≤ 33490456 := by linarith [hd, hsq]
  have hdN : d ≤ 33490456 := by exact_mod_cast hdR
  exact E162_insufficient254 hℓ1 hβ (by omega)

end Erdos787Analytic.Sub254SummedIntMid

#print axioms Erdos787Analytic.Sub254SummedIntMid.card_le_intMid254
#print axioms Erdos787Analytic.Sub254SummedIntMid.summedIntMid_of_diag254
#print axioms Erdos787Analytic.Sub254SummedIntMid.weak_dense_of_diag254
#print axioms Erdos787Analytic.Sub254SummedIntMid.interval_midpoint_ge254
#print axioms Erdos787Analytic.Sub254SummedIntMid.interval_midpoint_density_ge_3q254
#print axioms Erdos787Analytic.Sub254SummedIntMid.PInt_le_intMid_parity254
#print axioms Erdos787Analytic.Sub254SummedIntMid.intMid_ge_of_val_mem_Icc254
#print axioms Erdos787Analytic.Sub254SummedIntMid.sum_intMid_le_intMid_partition254
#print axioms Erdos787Analytic.Sub254SummedIntMid.summedIntMid_of_classC254
#print axioms Erdos787Analytic.Sub254SummedIntMid.weak_dense_of_classC254
#print axioms Erdos787Analytic.Sub254SummedIntMid.summedIntMid_of_single_interval254
#print axioms Erdos787Analytic.Sub254SummedIntMid.exp_neg_le254
#print axioms Erdos787Analytic.Sub254SummedIntMid.pow_two_inv_mul_le254
#print axioms Erdos787Analytic.Sub254SummedIntMid.sub92_exponent_ge254
#print axioms Erdos787Analytic.Sub254SummedIntMid.sub92_insufficient254
#print axioms Erdos787Analytic.Sub254SummedIntMid.E162_ge254
#print axioms Erdos787Analytic.Sub254SummedIntMid.E162_insufficient254
#print axioms Erdos787Analytic.Sub254SummedIntMid.iteration162_second_trivial254
#print axioms Erdos787Analytic.Sub254SummedIntMid.sub92_insufficient_of_ell_le_three254
#print axioms Erdos787Analytic.Sub254SummedIntMid.E162_insufficient_of_ell_le254
