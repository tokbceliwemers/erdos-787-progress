import Erdos787Analytic.Sub243TraceAlt
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub161HstepDischarge
import Erdos787Analytic.Sub168Iteration162
import Erdos787Analytic.Sub169Hp1Midpoint

/-!
# Sub245: dense case, β-free trichotomy, and trace⇒first redundancy

Scratch only: `C:\Temp\opencode\sub245_dense.lean` (+ `sub245_numeric.py`).
Built against in-tree oleans (Sub243TraceAlt, Sub242InitFirst, Sub161,
Sub162, Sub168, Sub169, Sub186, Sub196, MidpointCount); no in-tree file
edited. Verify with
`lake env lean C:\Temp\opencode\sub245_dense.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean
errors).

## Verdict

`TraceAlt242` is **not** proved unconditionally here, and the proposed
dense-case closure does not go through as stated.  What is proved is an
exact reduction that reorganises the problem, plus the β-free trichotomy
and its init/Alt1 consequences:

1. **β≤1/2 is genuinely unused** in `sector_trichotomy159`
   (MidpointCount:28465; the hypothesis is named `_hβle` and never occurs
   in the proof, lines 28547–28666).  §1 reproves it, in strengthened
   implication form
   (`sector_trichotomy159_strengthened245`, proof copied verbatim with
   `_hβle` deleted), and derives the plain disjunction without any β
   hypothesis (`sector_trichotomy159_no_beta245`).  So the trichotomy
   *does* apply at dense traces (β>1/2), with `α0 := α_T`.

2. **Trace ⇒ first (redundancy).**  §2–§3: for every permitted trace
   `(Γ,B,Tr,s,D)` — floors `|T0|exp(−D)≤|Tr|`, `D≤Loss161 ℓ`,
   `exp(−(ℓ+2s))≤β_Tr`, `(s:ℝ)≤1000(ℓ+1)²`, `|Γ₀|≤8ℓ` — weak-at-trace
   implies the first form `|T0|²exp(−E162ℓ)/8≤P40 T0`
   (`first_of_trace245`), via `P40_mono`, the floors, and the numeric
   inequality `2s+log Dalt196(|Γ|)≤2·Loss161ℓ+5+log8`
   (`two_s_add_logDalt_le245`; margin ≥1.3·10⁸ in `sub245_numeric.py`).
   Hence `TraceAlt242 ↔ FirstForAllInit245` (first form at *every* init
   tuple, components (1)–(11)+(5′)): the trace disjunct is redundant.
   Contrapositively, in Sub243's remaining shape (`¬first`), **no**
   trace exists, dense or otherwise; complementarily Sub243's
   singleton/cell traces all lie in the first-true regime
   (`log|T0|≤Loss+logDalt≪E162+log8` there).

3. **Alt1(α_T) at init ⇒ TraceAlt at init** (§4,
   `traceAlt_of_alt1_init245`, via Sub196 `weak_of_alt1_196` +
   `bohr_init_card_ge196` at `B_init`), and trichotomy at `α_Tinit`
   gives `TraceAlt-conclusion ∨ trigger` at init with **no** β
   hypothesis (`traceAlt_or_trigger245`).  But the trigger alternative
   cannot be iterated to termination inside the fuel allowance:
   at an aligned trace `α_T|M|≤64/49<4` (Sub243
   `alpha_mul_card_le_of_align243`, Parseval), so the `α_T|M|≥4`
   threshold never fires; and whenever a half character
   `ψ∉M, ψ+ψ∈M` exists, `α_T`-uniformity fails outright (Sub243
   `half_violates_uniformity243`; §5 `not_uniform_of_half245`), so
   §1's second component must produce a successor.  Sub148's dyadic
   chain (`length_vs_ell148` in-tree) realises half steps of length
   `K>C(ℓ+1)` for every `C` with `α_T|M|<2` throughout, so no fuel
   bound `K≤1000(ℓ+1)²` for the `α_T`-process follows from
   trichotomy+κ+β-floor alone.  (Sub162's fuel bound is for the
   *fixed* `α₀=|T0|/p` process, whose Alt1 bracket is vacuous in
   Alt1b — Sub242 §1.)

4. **Numerics** (`sub245_numeric.py`, run 2026-12-12):
   * redundancy margin `2Loss+5+log8−(2s+logDalt)≥1.36·10⁸` at
     `ℓ=log4`, growing like `ℓ⁴`;
   * first-failure needs `log p>E162ℓ+ℓ−log2+log8` (≥2.72·10⁸ at
     `ℓ=log4`), which dominates the cell-failure threshold — no
     finite counterexample search is possible;
   * dense search (`Γ={γ}`, `ρ₀=1/84`, random+greedy `T⊆B`, `β>1/2`,
     `p≤10007`): `min P40(T)/(|T|²β/Dalt196(1))≥586`, principal
     midpoint fraction in `B` ≈1/2 — the dense weak bound is true
     with huge margin at `d=1`, but the searches have `|B|≤37`;
   * Behrend digit fibres (correct scaling `|S|≳B^t/poly`, `p≈(2B)^t`,
     `ℓ≈t·log2`): `log|S|−E162ℓ→−∞` fast — digit fibres are **not**
     counterexamples to first form; first failure would require a
     midpoint-poor init tuple with `ℓ≪(log|T0|)^{1/4}`, i.e.
     `α₀≫exp(−(log|T0|)^{1/4})`, beyond Behrend (`ℓ≈√log p`).

So the exact remaining shape is: an init tuple with `¬first`
(equivalently Sub243's shape: `log|T0|>E162ℓ+log8`, `P40` poor, all
cells fail).  It is empty iff the Sanders-type quartic bound
`P40(T0)≥|T0|²exp(−E162ℓ)/8` holds under the init structure — which
is precisely what iteration162's dense/Alt1b second form does not
give.  Closing it needs a quantitative dense-input (e.g. a
principal-midpoint/Bohr-coset bound `P40(T)≥|T|²β_T/Dalt(|Γ_T|)` for
β-dense aligned `T`, or KM with exponent 4 under the init
large-spectrum structure); neither follows from the trichotomy
route above by §5/Sub148.  No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases

/-! ## §1. β-free strengthened trichotomy (proof copied from MidpointCount)

`sector_trichotomy159` (MidpointCount:28465) carries the hypothesis
`(_hβle : β ≤ 1/2)`, named with an underscore and never used in its
proof (lines 28547–28666).  Below is the same proof with that
hypothesis deleted, and the conclusion strengthened to the two
implications the proof actually establishes: uniformity at `α0`
implies corrected Alt1; failure of uniformity implies one of the
sector/spec/half successors. -/

namespace Erdos787Analytic.Sub159AlignedTrichotomy

set_option maxHeartbeats 1600000 in
/-- **β-free strengthened aligned trichotomy**
(`sector_trichotomy159_strengthened245`).  Identical hypotheses to
`sector_trichotomy159` except `_hβle` is deleted; conclusion is the
implication pair proved there.  Proof copied verbatim from
MidpointCount:28547–28666 with the two `by_cases` branches returning
the two implications (half: `Or.inr (Or.inr …)`, sector: `Or.inl …`,
spec: `Or.inr (Or.inl …)` in the successor disjunction). -/
theorem sector_trichotomy159_strengthened245 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev r α0 : ℝ} {T B : Finset (ZMod p)}
    (hΓdis : DissociatedSet Γ)
    (hAlign : AlignInv159 dev Γ B) (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hr0 : 0 < r) (hr2 : r ≤ 1 / 2)
    (hα0pos : 0 < α0) (_hα0le12 : α0 ≤ 1 / 2)
    (hαle : (T.card : ℝ) / (p : ℝ) ≤ α0) :
    ((∀ ψ ∉ signedSpan108 Γ,
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ≤
          α0 * ((signedSpan108 Γ).card : ℝ) / 4) →
      (((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
          (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - α0 / 4) ≤
        ((P40 T : ℕ) : ℝ)))
    ∧ ((¬ ∀ ψ ∉ signedSpan108 Γ,
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ≤
          α0 * ((signedSpan108 Γ).card : ℝ) / 4) →
      ((∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ signedSpan108 Γ ∧
          α0 * ((signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ≤
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4 ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 16)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + (α0 * ((signedSpan108 Γ).card : ℝ)) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * α0 * r / 1024
            ≤ (B''.card : ℝ) ∧
          ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
          AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
        ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ signedSpan108 Γ ∧
          α0 * ((signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          (α0 * ((signedSpan108 Γ).card : ℝ)) / 16 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∧
          ((1 / 8 : ℝ) <
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∨
            α0 * ((signedSpan108 Γ).card : ℝ) < 2) ∧
          ψ0 ∈ Erdos787Analytic.Sub146SectorSpec.spec146 B
            (α0 * ((signedSpan108 Γ).card : ℝ) / 16) ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              ((1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4) /
                (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖))
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
          AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
        ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (B'' T'' : Finset (ZMod p)) (z : ZMod p) (w : ℂ),
          ψ ∉ signedSpan108 Γ ∧ ψ + ψ ∈ signedSpan108 Γ ∧
          α0 * ((signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ∧
          ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          α0 * ((signedSpan108 Γ).card : ℝ) < 4 ∧
          ‖w‖ = 1 ∧
          B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧
          (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (T'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (((∀ y ∈ B'', ‖ψ y - w‖ ≤ dev) ∧
              (∀ y ∈ B'', (7 : ℝ) / 8 ≤ ((starRingEnd ℂ) w * ψ y).re)) ∨
            ((∀ y ∈ B'', ‖ψ y + w‖ ≤ dev) ∧
              (∀ y ∈ B'', ((starRingEnd ℂ) w * ψ y).re ≤ -7 / 8))) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 4 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) *
              ((7 / 8 + |(∑ x ∈ T, ((starRingEnd ℂ) w * ψ x).re) / (T.card : ℝ)|) / 4)
            ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          ((T.card : ℝ) * r / 1024 ≤ (B''.card : ℝ)) ∧
          ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
          AlignInv159 (dev + r) (insert ψ Γ) B'' ∧
          DissociatedSet (insert ψ Γ)))) := by
  classical
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hbposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hTne.mono hsub)
  have hβnn : (0 : ℝ) ≤ (T.card : ℝ) / (B.card : ℝ) :=
    div_nonneg htposR.le hbposR.le
  have hMnn : (0 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h0mem : (signedSpan108 Γ).card ≠ 0 :=
      (Finset.card_pos.mpr ⟨0, zero_mem_signedSpan108 Γ⟩).ne'
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0mem
  by_cases hUnifFixed : ∀ ψ ∉ signedSpan108 Γ,
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ≤
        α0 * ((signedSpan108 Γ).card : ℝ) / 4
  · refine ⟨fun _ => alt1_aligned159 hAlign hdev0 hdev8 hsub hTne hα0pos.le
      hUnifFixed, fun h => absurd hUnifFixed h⟩
  · have hNotUnif := hUnifFixed
    push Not at hUnifFixed
    obtain ⟨ψ, hψM, hmgt⟩ := hUnifFixed
    refine ⟨fun h => absurd h hNotUnif, fun _ => ?_⟩
    by_cases h2ψM : ψ + ψ ∈ signedSpan108 Γ
    · -- Half case.
      have hq04 : α0 * ((signedSpan108 Γ).card : ℝ) < 4 := by
        have hle1 := Erdos787Analytic.norm_fourierCoeff_densityOfSubset_le_one hTne (ψ + ψ)
        linarith [hmgt, hle1]
      have hMα4 : ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 := by
        have hle : ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) ≤
            ((signedSpan108 Γ).card : ℝ) * α0 :=
          mul_le_mul_of_nonneg_left hαle hMnn
        rw [mul_comm (((signedSpan108 Γ).card : ℝ)) α0] at hle
        linarith [hle, hq04]
      obtain ⟨B'', T'', z, w, hw1, hB''sub, hT''sub, hT''B'', hB''trace, hT''trace,
        hside, hratio4, hratio_imp, hshrink, hP40, hAlignB''⟩ :=
        half_aligned159 hAlign hdev0 hdev8 hsub hTne hr0 hr2 hψM h2ψM
      have hdisins : DissociatedSet (insert ψ Γ) :=
        Erdos787Analytic.Sub143TracedTrichotomy.dissociated_insert_of_notMem_signedSpan143
          hΓdis hψM
      exact Or.inr (Or.inr ⟨ψ, B'', T'', z, w, hψM, h2ψM, hmgt, hMα4, hq04,
        hw1, hB''sub, hT''sub, hT''B'', hB''trace, hT''trace, hside, hratio4,
        hratio_imp, hshrink, hP40, hAlignB'', hdisins⟩)
    · -- `χ := ψ + ψ ∉ M`: sector/spec dichotomy at `χ`.
      have hχM : ψ + ψ ∉ signedSpan108 Γ := h2ψM
      have hmpos : (0 : ℝ) <
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ := by
        have hnn : (0 : ℝ) ≤ α0 * ((signedSpan108 Γ).card : ℝ) / 4 :=
          div_nonneg (mul_nonneg hα0pos.le hMnn) (by norm_num)
        linarith [hmgt, hnn]
      by_cases hBsmallχ : ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) (ψ + ψ)‖ ≤
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ / 4
      · -- Sector at `χ`.
        obtain ⟨T'', B'', z, hB''eq, hT''eq, hT''sub, hB''sub, hT''B'',
          hincr_m, hshrink_m, hPle⟩ :=
          sector159 hsub hTne hr0 hr2 hmpos hBsmallχ
        have hfactorq0 : ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + (α0 * ((signedSpan108 Γ).card : ℝ)) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) := by
          refine le_trans ?_ hincr_m
          apply mul_le_mul_of_nonneg_left _ hβnn
          linarith [hmgt]
        have hshrinkα0r : ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * α0 * r / 1024
            ≤ (B''.card : ℝ) := by
          have hβB : ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) =
              (T.card : ℝ) := div_mul_cancel₀ _ hbposR.ne'
          have hmge : α0 / 4 ≤
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ := by
            have hMα : α0 ≤ α0 * ((signedSpan108 Γ).card : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hM1 hα0pos.le
              simpa using hmul
            linarith [hmgt, hMα]
          have hprod : ((α0 / 4) * (T.card : ℝ)) * r ≤
              (‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ *
                (T.card : ℝ)) * r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmge htposR.le) hr0.le
          have heq : ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * α0 * r / 1024 =
              ((T.card : ℝ) * (α0 / 4)) * r / 256 := by
            rw [hβB]
            ring
          rw [heq]
          have hle := mul_le_mul_of_nonneg_right hprod (show (0:ℝ) ≤ 1/256 by norm_num)
          nlinarith [hle, hshrink_m]
        have halign : AlignInv159 (dev + r) (insert (ψ + ψ) Γ) B'' := by
          rw [hB''eq]
          exact trace_align159 hχM hAlign hr0.le
        have hdisins : DissociatedSet (insert (ψ + ψ) Γ) :=
          Erdos787Analytic.Sub143TracedTrichotomy.dissociated_insert_of_notMem_signedSpan143
            hΓdis hχM
        exact Or.inl ⟨ψ + ψ, T'', B'', z, hχM, hmgt, hBsmallχ, hB''eq,
          hT''eq, hT''sub, hB''sub, hT''B'', hincr_m, hfactorq0, hshrink_m,
          hshrinkα0r, hPle, halign, hdisins⟩
      · -- Spec at `χ` (traced).
        have hgt : ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) (ψ + ψ)‖ :=
          not_le.mp hBsmallχ
        have hq16 : (α0 * ((signedSpan108 Γ).card : ℝ)) / 16 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) (ψ + ψ)‖ := by
          linarith [hmgt, hgt]
        have hspecOr : (1 / 8 : ℝ) <
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) (ψ + ψ)‖ ∨
            α0 * ((signedSpan108 Γ).card : ℝ) < 2 := by
          by_cases hlarge : (1 / 2 : ℝ) <
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖
          · exact Or.inl (by linarith [hgt, hlarge])
          · have hle12 : ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ≤ 1 / 2 :=
              not_lt.mp hlarge
            exact Or.inr (by linarith [hmgt, hle12])
        have hmem : ψ + ψ ∈ Erdos787Analytic.Sub146SectorSpec.spec146 B
            (α0 * ((signedSpan108 Γ).card : ℝ) / 16) :=
          Erdos787Analytic.Sub146SectorSpec.mem_spec146.mpr hq16
        obtain ⟨T'', B'', z, hB''eq, hT''eq, hT''sub, hB''sub, hT''B'',
          hratioΛ, hratiohalf, hshrink, hPle, halign⟩ :=
          spec_trace159 hAlign hsub hTne hr0 hr2 hχM hmpos
        have hdisins : DissociatedSet (insert (ψ + ψ) Γ) :=
          Erdos787Analytic.Sub143TracedTrichotomy.dissociated_insert_of_notMem_signedSpan143
            hΓdis hχM
        exact Or.inr (Or.inl ⟨ψ + ψ, T'', B'', z, hχM, hmgt, hq16,
          hspecOr, hmem, hB''eq, hT''eq, hT''sub, hB''sub, hT''B'', hratioΛ,
          hratiohalf, hshrink, hPle, halign, hdisins⟩)

set_option maxHeartbeats 1600000 in
/-- **Plain β-free trichotomy** (`sector_trichotomy159_no_beta245`):
`sector_trichotomy159` with the `_hβle` hypothesis deleted.  Derived
from `sector_trichotomy159_strengthened245` by cases on uniformity. -/
theorem sector_trichotomy159_no_beta245 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev r α0 : ℝ} {T B : Finset (ZMod p)}
    (hΓdis : DissociatedSet Γ)
    (hAlign : AlignInv159 dev Γ B) (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hr0 : 0 < r) (hr2 : r ≤ 1 / 2)
    (hα0pos : 0 < α0) (_hα0le12 : α0 ≤ 1 / 2)
    (hαle : (T.card : ℝ) / (p : ℝ) ≤ α0) :
    (((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - α0 / 4) ≤
      ((P40 T : ℕ) : ℝ))
      ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ signedSpan108 Γ ∧
          α0 * ((signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ≤
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4 ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 16)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + (α0 * ((signedSpan108 Γ).card : ℝ)) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * α0 * r / 1024
            ≤ (B''.card : ℝ) ∧
          ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
          AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
      ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ signedSpan108 Γ ∧
          α0 * ((signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          (α0 * ((signedSpan108 Γ).card : ℝ)) / 16 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∧
          ((1 / 8 : ℝ) <
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∨
            α0 * ((signedSpan108 Γ).card : ℝ) < 2) ∧
          ψ0 ∈ Erdos787Analytic.Sub146SectorSpec.spec146 B
            (α0 * ((signedSpan108 Γ).card : ℝ) / 16) ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              ((1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4) /
                (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖))
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
          AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
      ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (B'' T'' : Finset (ZMod p)) (z : ZMod p) (w : ℂ),
          ψ ∉ signedSpan108 Γ ∧ ψ + ψ ∈ signedSpan108 Γ ∧
          α0 * ((signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ∧
          ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          α0 * ((signedSpan108 Γ).card : ℝ) < 4 ∧
          ‖w‖ = 1 ∧
          B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧
          (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (T'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (((∀ y ∈ B'', ‖ψ y - w‖ ≤ dev) ∧
              (∀ y ∈ B'', (7 : ℝ) / 8 ≤ ((starRingEnd ℂ) w * ψ y).re)) ∨
            ((∀ y ∈ B'', ‖ψ y + w‖ ≤ dev) ∧
              (∀ y ∈ B'', ((starRingEnd ℂ) w * ψ y).re ≤ -7 / 8))) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 4 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) *
              ((7 / 8 + |(∑ x ∈ T, ((starRingEnd ℂ) w * ψ x).re) / (T.card : ℝ)|) / 4)
            ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          ((T.card : ℝ) * r / 1024 ≤ (B''.card : ℝ)) ∧
          ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
          AlignInv159 (dev + r) (insert ψ Γ) B'' ∧
          DissociatedSet (insert ψ Γ)) := by
  obtain ⟨h1, h2⟩ := sector_trichotomy159_strengthened245 hΓdis hAlign hdev0
    hdev8 hsub hTne hr0 hr2 hα0pos _hα0le12 hαle
  by_cases hUnif : ∀ ψ ∉ signedSpan108 Γ,
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ≤
        α0 * ((signedSpan108 Γ).card : ℝ) / 4
  · exact Or.inl (h1 hUnif)
  · exact Or.inr (h2 hUnif)

end Erdos787Analytic.Sub159AlignedTrichotomy

namespace Erdos787Analytic.Sub245Dense

/-! ## §2. Numeric redundancy inequality -/

/-- **Numeric inequality** (`two_s_add_logDalt_le245`): for `ℓ ≥ 1`,
`(s:ℝ) ≤ 1000(ℓ+1)²` and `(d:ℝ) ≤ 8ℓ + s`,
`2s + log Dalt196 d ≤ 2·Loss161 ℓ + 5 + log 8`.
Proof: `d ≤ 1008(ℓ+1)²`, `log(210(d+1)) ≤ log(211890(ℓ+1)²) ≤ 14+2ℓ ≤ 16(ℓ+1)`
(Sub243 `cell_frac243` technique), so `log Dalt ≤ 3 + 16128(ℓ+1)³`;
with `2s ≤ 2000(ℓ+1)²` this is `≤ 8564(ℓ+1)⁴+3 ≤ 2·Loss161ℓ+5+log8`
for `ℓ+1 ≥ 2`.  Margin at `ℓ=log4` is `≥1.3·10⁸` (numeric script). -/
theorem two_s_add_logDalt_le245 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {s d : ℕ}
    (hs : (s : ℝ) ≤ 1000 * (ℓ + 1) ^ 2) (hd : (d : ℝ) ≤ 8 * ℓ + (s : ℝ)) :
    2 * (s : ℝ) + Real.log (Dalt196 d)
      ≤ 2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ + 5 + Real.log 8 := by
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hx2 : (2 : ℝ) ≤ ℓ + 1 := by linarith [hℓ]
  have hxpos : (0 : ℝ) < ℓ + 1 := by linarith [hℓ]
  have hℓle : ℓ ≤ (ℓ + 1) ^ 2 := by nlinarith [sq_nonneg ℓ, hℓ]
  have hd1008 : (d : ℝ) ≤ 1008 * (ℓ + 1) ^ 2 := by linarith [hd, hs, hℓle]
  have h1sq : (1 : ℝ) ≤ (ℓ + 1) ^ 2 := by nlinarith [sq_nonneg (ℓ + 1), hx2]
  have hd1 : (d : ℝ) + 1 ≤ 1009 * (ℓ + 1) ^ 2 := by linarith [hd1008, h1sq]
  have h210pos : (0 : ℝ) < 210 * ((d : ℝ) + 1) := by positivity
  have hlog211890 : Real.log 211890 ≤ 14 := by
    calc Real.log 211890 ≤ Real.log ((2 : ℝ) ^ 19) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 19 * Real.log 2 := by
          rw [Real.log_pow]
          norm_num
      _ ≤ 14 := by linarith [Real.log_two_lt_d9]
  have hlogℓ1 : Real.log (ℓ + 1) ≤ ℓ := by
    have h := Real.log_le_sub_one_of_pos hxpos
    linarith [h]
  have hlogle : Real.log (210 * ((d : ℝ) + 1)) ≤ 16 * (ℓ + 1) := by
    have h420 : 210 * ((d : ℝ) + 1) ≤ 211890 * (ℓ + 1) ^ 2 := by linarith [hd1]
    have h1 : Real.log (210 * ((d : ℝ) + 1)) ≤ Real.log (211890 * (ℓ + 1) ^ 2) :=
      Real.log_le_log h210pos h420
    have h2 : Real.log (211890 * (ℓ + 1) ^ 2)
        = Real.log 211890 + 2 * Real.log (ℓ + 1) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hxpos.ne'), Real.log_pow]
      norm_num
    linarith [h1, h2.le, hlog211890, hlogℓ1, hℓ]
  have hlogcoef : Real.log (256 / 43 : ℝ) ≤ 3 := by
    calc Real.log (256 / 43 : ℝ) ≤ Real.log 8 :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 3 := by linarith [Real.log_two_lt_d9]
  have hlogDalt : Real.log (Dalt196 d)
      = Real.log (256 / 43 : ℝ) + (d : ℝ) * Real.log (210 * ((d : ℝ) + 1)) := by
    unfold Dalt196
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ h210pos.ne'), Real.log_pow]
  have hlognn : (0 : ℝ) ≤ Real.log (210 * ((d : ℝ) + 1)) :=
    Real.log_nonneg (by linarith [hdnn])
  have hprod : (d : ℝ) * Real.log (210 * ((d : ℝ) + 1)) ≤ 16128 * (ℓ + 1) ^ 3 := by
    calc (d : ℝ) * Real.log (210 * ((d : ℝ) + 1))
        ≤ (1008 * (ℓ + 1) ^ 2) * (16 * (ℓ + 1)) :=
          mul_le_mul hd1008 hlogle hlognn (by positivity)
      _ = 16128 * (ℓ + 1) ^ 3 := by ring
  have h2s : 2 * (s : ℝ) ≤ 2000 * (ℓ + 1) ^ 2 := by linarith [hs]
  have hx4nn : (0 : ℝ) ≤ (ℓ + 1) ^ 4 := by positivity
  have hx3le : (ℓ + 1) ^ 3 ≤ (ℓ + 1) ^ 4 / 2 := by
    have heq : (ℓ + 1) ^ 4 = (ℓ + 1) ^ 3 * (ℓ + 1) := by ring
    have hnn3 : (0 : ℝ) ≤ (ℓ + 1) ^ 3 := by positivity
    have hmul : (ℓ + 1) ^ 3 * (2 : ℝ) ≤ (ℓ + 1) ^ 3 * (ℓ + 1) :=
      mul_le_mul_of_nonneg_left hx2 hnn3
    rw [heq]
    linarith [hmul]
  have hx2le : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 4 / 4 := by
    have heq : (ℓ + 1) ^ 4 = (ℓ + 1) ^ 2 * (ℓ + 1) ^ 2 := by ring
    have hsq4 : (4 : ℝ) ≤ (ℓ + 1) ^ 2 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hx2 2
      norm_num at h
      linarith [h]
    have hmul : (4 : ℝ) * (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 2 * (ℓ + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq4 (by positivity)
    linarith [heq.le, hmul]
  have hlog8nn : (0 : ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  rw [Erdos787Analytic.Sub243TraceAlt.loss161_eq243, hlogDalt]
  linarith [h2s, hprod, hlogcoef, hx3le, hx2le, hx4nn, hlog8nn]

/-! ## §3. Trace ⇒ first form, and `TraceAlt242 ↔` first-for-all-init -/

set_option maxHeartbeats 1600000 in
/-- **Trace ⇒ first form** (`first_of_trace245`).  Given any trace data
`Γ B Tr s D` with `Γ.card = Γ₀.card+s`, `(Γ₀.card:ℝ)≤8ℓ`, `(s:ℝ)≤1000(ℓ+1)²`,
size floor `|T0|exp(−D)≤|Tr|`, `D≤Loss161ℓ`, β-floor
`exp(−(ℓ+2s))≤|Tr|/|B|`, `Tr⊆T0`, and weak-at-trace, the first form
`|T0|²exp(−E162ℓ)/8≤P40 T0` holds.  Proof: `P40 T0 ≥ P40 Tr ≥ weak LHS
≥ |T0|²exp(−(2Loss+ℓ+2s))/Dalt196(|Γ|) ≥ |T0|²exp(−E162ℓ)/8`, the last
step by `two_s_add_logDalt_le245` (`E162=4Loss+ℓ+5`).  `Inv161` is not
needed. -/
theorem first_of_trace245 {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {T0 B Tr : Finset (ZMod p)}
    {s : ℕ} {D : ℝ}
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0card : (Γ0.card : ℝ)
      ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)
    (hΓcard : Γ.card = Γ0.card + s)
    (hs : (s : ℝ)
      ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2)
    (hfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ))
    (hDle : D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
    (hβfloor : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
        + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) / (B.card : ℝ))
    (hTrT0 : Tr ⊆ T0)
    (hweak : ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        / Dalt196 Γ.card ≤ ((P40 Tr : ℕ) : ℝ)) :
    (T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos hT0posR hpposR
  set ℓ : ℝ := Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 with hℓdef
  have hℓ1 : (1 : ℝ) ≤ ℓ :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  have hDaltpos : (0 : ℝ) < Dalt196 Γ.card := Dalt196_pos _
  have hdR : (Γ.card : ℝ) ≤ 8 * ℓ + (s : ℝ) := by
    have heq : (Γ.card : ℝ) = (Γ0.card : ℝ) + (s : ℝ) := by
      rw [hΓcard]
      push_cast
      ring
    linarith [heq, hΓ0card]
  have hlogDalt := two_s_add_logDalt_le245 hℓ1 hs hdR
  have hstepA : (T0.card : ℝ)
        * Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))
      ≤ (Tr.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [hDle] :
        -(Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ) ≤ -D)) hT0posR.le) hfloor
  have hsq : (T0.card : ℝ) ^ 2
        * Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))
      ≤ (Tr.card : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀
      (mul_nonneg hT0posR.le (Real.exp_pos _).le) hstepA 2
    have e : ((T0.card : ℝ)
          * Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))) ^ 2
        = (T0.card : ℝ) ^ 2
          * Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ)) := by
      have e2 : (Real.exp
            (-(Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))) ^ 2
          = Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, e2]
    rwa [e] at h
  have hprod : (T0.card : ℝ) ^ 2
        * Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))
        * Real.exp (-(ℓ + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)) :=
    mul_le_mul hsq hβfloor (Real.exp_pos _).le (sq_nonneg _)
  have hexpX : Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))
        * Real.exp (-(ℓ + 2 * (s : ℝ)))
      = Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
          + ℓ + 2 * (s : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hEeq : Erdos787Analytic.Sub168Iteration162.E162 ℓ
      = 4 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ + ℓ + 5 := by
    rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
    rfl
  have hDaltle : Dalt196 Γ.card
      ≤ 8 * Real.exp (2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
          + 5 - 2 * (s : ℝ)) := by
    calc Dalt196 Γ.card = Real.exp (Real.log (Dalt196 Γ.card)) :=
          (Real.exp_log hDaltpos).symm
      _ ≤ Real.exp (Real.log 8
          + (2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ + 5
            - 2 * (s : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith [hlogDalt])
      _ = 8 * Real.exp (2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
          + 5 - 2 * (s : ℝ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hnum : Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ)) / 8
      ≤ Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
          + ℓ + 2 * (s : ℝ))) / Dalt196 Γ.card := by
    rw [div_le_div_iff₀ (by norm_num) hDaltpos]
    have hexpE : Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ))
          * Real.exp (2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
            + 5 - 2 * (s : ℝ))
        = Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
            + ℓ + 2 * (s : ℝ))) := by
      rw [← Real.exp_add]; congr 1; rw [hEeq]; ring
    calc Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ)) * Dalt196 Γ.card
        ≤ Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ))
          * (8 * Real.exp (2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
            + 5 - 2 * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hDaltle (Real.exp_pos _).le
      _ = Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
            + ℓ + 2 * (s : ℝ))) * 8 := by
          have e : Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ))
              * (8 * Real.exp (2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
                + 5 - 2 * (s : ℝ)))
            = 8 * (Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ))
              * Real.exp (2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
                + 5 - 2 * (s : ℝ))) := by ring
          rw [e, hexpE]; ring
  have hPmono : ((P40 Tr : ℕ) : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast Erdos787Analytic.Sub92RothZMod.P40_mono hTrT0
  calc (T0.card : ℝ) ^ 2
        * Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ)) / 8
      = (T0.card : ℝ) ^ 2
        * (Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162 ℓ)) / 8) := by ring
    _ ≤ ((T0.card : ℝ) ^ 2
        * Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
            + ℓ + 2 * (s : ℝ)))) / Dalt196 Γ.card := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hnum (sq_nonneg _)
    _ ≤ ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card := by
        refine (div_le_div_iff_of_pos_right hDaltpos).mpr ?_
        calc (T0.card : ℝ) ^ 2
              * Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
                + ℓ + 2 * (s : ℝ)))
            = (T0.card : ℝ) ^ 2
              * Real.exp (-(2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))
              * Real.exp (-(ℓ + 2 * (s : ℝ))) := by
              rw [← hexpX]; ring
          _ ≤ (Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)) := hprod
    _ ≤ ((P40 Tr : ℕ) : ℝ) := hweak
    _ ≤ ((P40 T0 : ℕ) : ℝ) := hPmono

/-- **First form at every init tuple** (`FirstForAllInit245`): the
components (1)–(11)+(5′) of `TraceAlt242` (Sub242:461ff) with the
conclusion replaced by the first form. -/
def FirstForAllInit245 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
      (T0 : Finset (ZMod p)),
    Odd p →
    T0.Nonempty →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
    (((T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ)))

set_option maxHeartbeats 1600000 in
/-- **`TraceAlt242 ↔` first-for-all-init** (`traceAlt242_iff_first245`).
Forward: `TraceAlt242` at a tuple gives first or a trace; a trace gives
first by `first_of_trace245`.  Backward: first form is the left
disjunct. -/
theorem traceAlt242_iff_first245 :
    Erdos787Analytic.Sub242InitFirst.TraceAlt242 ↔ FirstForAllInit245 := by
  constructor
  · intro h p _inst Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hmax hΓ0le
      hAlign160 hAlign159 hβinit hαinit hInitFloor hTinitB hTinitT0 hTinitne
    obtain hfirst | htrace := h Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hmax
      hΓ0le hAlign160 hAlign159 hβinit hαinit hInitFloor hTinitB hTinitT0
      hTinitne
    · exact hfirst
    · obtain ⟨Γ, B, Tr, s, D, _hInv, _hTrB, hTrT0, _hTrne, hΓcard, hs,
        hfloor, hDle, hβfloor, hweak⟩ := htrace
      exact first_of_trace245 hT0ne hαle hΓ0le hΓcard hs hfloor hDle
        hβfloor hTrT0 hweak
  · intro hf p _inst Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hmax hΓ0le
      hAlign160 hAlign159 hβinit hαinit hInitFloor hTinitB hTinitT0 hTinitne
    exact Or.inl (hf Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hmax hΓ0le
      hAlign160 hAlign159 hβinit hαinit hInitFloor hTinitB hTinitT0 hTinitne)

/-! ## §4. Alt1(α_T) at init ⇒ TraceAlt conclusion; init trichotomy -/

set_option maxHeartbeats 1600000 in
/-- **Alt1 at init ⇒ TraceAlt conclusion**
(`traceAlt_of_alt1_init245`).  At an init tuple, if Alt1 with parameter
`α_Tinit` holds at `T_init` (`Alt1At196 Γ0 T_init`), the trace
`Γ=Γ0, B=B_init, Tr=T_init, s=0, D=1000(ℓ+1)²` witnesses the right
disjunct: `Inv161` at deviation `1/42` (`align159_init169` +
`devBound161_self`), floors from components (6),(8),
`D≤Loss161ℓ`, weak from Sub196 `weak_of_alt1_196` +
`bohr_init_card_ge196`.  No β≤1/2 hypothesis anywhere. -/
theorem traceAlt_of_alt1_init245 :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
        (T0 : Finset (ZMod p)),
      Odd p →
      T0.Nonempty →
      ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
      DissociatedSet Γ0 →
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) →
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
      (T0.card : ℝ)
        * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
      Alt1At196 Γ0
        (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (((T0.card : ℝ) ^ 2 *
          Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((P40 T0 : ℕ) : ℝ)) ∨
      (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
        Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
        Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
        Γ.card = Γ0.card + s ∧
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
        (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
        D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
            + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
        (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
          ≤ ((P40 Tr : ℕ) : ℝ)))) := by
  intro p _inst Γ0 z0 T0 _hpodd hT0ne hαle hdis _hspec _hmax _hΓ0le
    _hAlign160 _hAlign159 hβinit _hαinit hInitFloor hTinitB hTinitT0
    hTinitne hAlt1
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos hT0posR hpposR
  have hℓnn : (0 : ℝ)
      ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    Erdos787Analytic.Sub243TraceAlt.ell160_nonneg243 hαpos hαle
  have hα0eq : ((T0.card : ℝ) / (p : ℝ)) =
      2 * Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := by
    have hℓdef : Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 =
        Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) := rfl
    have hexpℓ : Real.exp (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) =
        2 / ((T0.card : ℝ) / (p : ℝ)) := by
      rw [hℓdef]
      exact Real.exp_log (div_pos (by norm_num) hαpos)
    have hhalf : ((T0.card : ℝ) / (p : ℝ)) / 2 =
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := by
      rw [Real.exp_neg, hexpℓ, inv_div]
    linarith [hhalf]
  have hDle : 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2
      ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) := by
    rw [Erdos787Analytic.Sub243TraceAlt.loss161_eq243]
    have h1 : (1 : ℝ)
        ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1 := by linarith [hℓnn]
    have hpow : (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2
        ≤ (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 4 := by
      have h := pow_le_pow_right₀ h1 (show 2 ≤ 4 by norm_num)
      simpa using h
    have hnn : (0 : ℝ)
        ≤ (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 4 := by positivity
    nlinarith [hpow, hnn]
  have hβexp : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)
        / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) := by
    have h1 : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
        ≤ ((T0.card : ℝ) / (p : ℝ)) := by
      rw [hα0eq]; linarith [(Real.exp_pos
        (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))).le]
    exact le_trans h1 hβinit
  refine Or.inr ⟨Γ0,
    (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b),
    T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b),
    0, 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2,
    ?_, hTinitB, hTinitT0, hTinitne, by simp, ?_, hInitFloor, hDle, ?_, ?_⟩
  · refine ⟨hdis, Finset.Subset.refl Γ0, 1 / 42, by norm_num, ?_,
      Erdos787Analytic.Sub169Hp1Midpoint.align159_init169⟩
    exact (Erdos787Analytic.Sub161HstepDischarge.devBound161_self Γ0).symm.le
  · simp only [Nat.cast_zero]
    positivity
  · simpa using hβexp
  · exact weak_of_alt1_196 hdis hTinitne hTinitB
      (Erdos787Analytic.Sub196InitCases.bohr_init_card_ge196 Γ0 z0) hAlt1

set_option maxHeartbeats 1600000 in
/-- **Init `α_T`-trichotomy: TraceAlt conclusion or a trigger**
(`traceAlt_or_trigger245`).  At an init tuple, applying §1's β-free
strengthened trichotomy at `α0 := α_Tinit` (deviation `1/42` via
`align159_init169`, radius `radius160 Γ0 Γ0/2`): either uniformity
holds, giving Alt1(α_Tinit) and hence the TraceAlt conclusion by
`traceAlt_of_alt1_init245`; or a trigger character `ψ ∉ signedSpan108 Γ0`
with `α_Tinit·|M₀|/4 < ‖μ̂_Tinit(ψ+ψ)‖` exists (in which case §1's
second component produces a sector/spec/half successor).  No
β≤1/2 hypothesis is used — the dense case `β_init>1/2` is included. -/
theorem traceAlt_or_trigger245 :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
        (T0 : Finset (ZMod p)),
      Odd p →
      T0.Nonempty →
      ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
      DissociatedSet Γ0 →
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) →
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
      (T0.card : ℝ)
        * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
      ((((T0.card : ℝ) ^ 2 *
          Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((P40 T0 : ℕ) : ℝ)) ∨
      (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
        Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
        Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
        Γ.card = Γ0.card + s ∧
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
        (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
        D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
            + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
        (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
          ≤ ((P40 Tr : ℕ) : ℝ)))) ∨
      (∃ ψ ∉ signedSpan108 Γ0,
        (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ))
          * ((signedSpan108 Γ0).card : ℝ) / 4
        < ‖fourierCoeff (densityOfSubset
            (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b))) (ψ + ψ)‖)) := by
  intro p _inst Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hmax hΓ0le
    hAlign160 hAlign159 hβinit hαinit hInitFloor hTinitB hTinitT0 hTinitne
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hTinitposR : (0 : ℝ)
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) :=
    Nat.cast_nonneg _
  have hαTpos : (0 : ℝ)
      < ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hTinitne) hpposR
  have hrpos : (0 : ℝ)
      < Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2 := by
    have h := Erdos787Analytic.Sub160AlignedIteration.radius160_pos Γ0 Γ0
    linarith [h]
  have hr2 : Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2 ≤ 1 / 2 := by
    have h1 : Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0
        ≤ Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0 :=
      Erdos787Analytic.Sub160AlignedIteration.radius160_le_rho0 Γ0 Γ0
    have h2 : Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0 ≤ 1 / 42 :=
      Erdos787Analytic.Sub160AlignedIteration.rho0160_le_one_div_42 Γ0
    linarith [h1, h2]
  obtain ⟨hUnifImp, _hNotUnifImp⟩ :=
    Erdos787Analytic.Sub159AlignedTrichotomy.sector_trichotomy159_strengthened245
      (Γ := Γ0) (dev := 1 / 42)
      (r := Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2)
      (α0 := ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ))
      (T := T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b))
      (B := (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b))
      hdis Erdos787Analytic.Sub169Hp1Midpoint.align159_init169
      (by norm_num) (by norm_num) hTinitB hTinitne hrpos hr2 hαTpos
      (by linarith [hαinit, hαle]) (le_refl _)
  by_cases hUnif : ∀ ψ ∉ signedSpan108 Γ0,
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset
        (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b))) (ψ + ψ)‖
      ≤ (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ))
        * ((signedSpan108 Γ0).card : ℝ) / 4
  · refine Or.inl (traceAlt_of_alt1_init245 Γ0 z0 T0 hpodd hT0ne hαle hdis
      hspec hmax hΓ0le hAlign160 hAlign159 hβinit hαinit hInitFloor hTinitB
      hTinitT0 hTinitne ?_)
    exact hUnifImp hUnif
  · push Not at hUnif
    obtain ⟨ψ, hψM, hmgt⟩ := hUnif
    exact Or.inr ⟨ψ, hψM, hmgt⟩

/-! ## §5. Half-character obstruction to the α_T-trichotomy route -/

/-- **Half characters violate `α_T`-uniformity**
(`not_uniform_of_half245`, via Sub243 `half_violates_uniformity243`):
at an aligned trace (`dev≤1/8`, `T⊆B` nonempty) with a half character
`ψ∉M, ψ+ψ∈M`, some character outside `M` (namely `ψ`) violates the
`α_T`-uniformity bound `‖μ̂_T(χ+χ)‖≤α_T|M|/4`.  Hence §1's
strengthened trichotomy at `α0:=α_T` cannot take its Alt1 branch via
uniformity — it must produce a successor.  Combined with
`α_T|M|≤64/49` (Sub243 `alpha_mul_card_le_of_align243`) and Sub148's
dyadic chain (`length_vs_ell148`: half steps of arbitrary length
`K>C(ℓ+1)` with `q=|M|α_T<2`), this blocks the α_T-process fuel
induction. -/
theorem not_uniform_of_half245 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)} {dev : ℝ}
    {ψ : AddChar (ZMod p) ℂ}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hTB : T ⊆ B) (hTne : T.Nonempty)
    (hψM : ψ ∉ signedSpan108 Γ) (h2ψM : ψ + ψ ∈ signedSpan108 Γ) :
    ∃ χ ∉ signedSpan108 Γ,
      ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4
        < ‖fourierCoeff (densityOfSubset T) (χ + χ)‖ :=
  ⟨ψ, hψM, Erdos787Analytic.Sub243TraceAlt.half_violates_uniformity243
    hAlign hdev0 hdev8 hTB hTne hψM h2ψM⟩

/-- **Negated `α_T`-uniformity at half characters**:
`¬∀χ∉M, ‖μ̂_T(χ+χ)‖≤α_T|M|/4`.  This is the exact hypothesis of the
second component of `sector_trichotomy159_strengthened245` at
`α0:=α_T`, which therefore yields a sector/spec/half successor
whenever a half character exists at an aligned trace. -/
theorem not_uniform_form_of_half245 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)} {dev : ℝ}
    {ψ : AddChar (ZMod p) ℂ}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hTB : T ⊆ B) (hTne : T.Nonempty)
    (hψM : ψ ∉ signedSpan108 Γ) (h2ψM : ψ + ψ ∈ signedSpan108 Γ) :
    ¬ ∀ χ ∉ signedSpan108 Γ,
      ‖fourierCoeff (densityOfSubset T) (χ + χ)‖
        ≤ ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 := by
  obtain ⟨χ, hχM, hmgt⟩ := not_uniform_of_half245 hAlign hdev0 hdev8 hTB hTne
    hψM h2ψM
  intro hUnif
  exact absurd (hUnif χ hχM) (not_le.mpr hmgt)

end Erdos787Analytic.Sub245Dense

#print axioms Erdos787Analytic.Sub159AlignedTrichotomy.sector_trichotomy159_strengthened245
#print axioms Erdos787Analytic.Sub159AlignedTrichotomy.sector_trichotomy159_no_beta245
#print axioms Erdos787Analytic.Sub245Dense.two_s_add_logDalt_le245
#print axioms Erdos787Analytic.Sub245Dense.first_of_trace245
#print axioms Erdos787Analytic.Sub245Dense.traceAlt242_iff_first245
#print axioms Erdos787Analytic.Sub245Dense.traceAlt_of_alt1_init245
#print axioms Erdos787Analytic.Sub245Dense.traceAlt_or_trigger245
#print axioms Erdos787Analytic.Sub245Dense.not_uniform_of_half245
#print axioms Erdos787Analytic.Sub245Dense.not_uniform_form_of_half245
