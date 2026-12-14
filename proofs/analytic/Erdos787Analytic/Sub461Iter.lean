import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub448Recentre
import Erdos787Analytic.Sub459Width
import Erdos787Analytic.Sub452Sampler438
import Erdos787Analytic.Sub456OutSpan

/-!
# Sub460 — `Iter452` construction modulo explicit hypotheses (two-phase termination, literal-floor volume)

Scratch only: `C:\Temp\opencode\sub460_iter.lean`.
Namespace `Erdos787Analytic.Sub461Iter`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub460_iter.lean` (retry once). No `lake build`.

Sibling check at start: `C:\Temp\opencode\sub460_layercake.md` was **absent**
(no `sub460*` file in `C:\Temp\opencode`), so `RowGain460` below uses the
placeholder `c460 = 1/1024` (Sub446 `exists_large_relCoeff_of_deviation442`
constant scale: `‖aχ‖² = 1/1024` obstruction value, `Sub446Cor.lean:81,244`),
with the layer-cake factor `c460·ε²·α·δB·(|G|/|B|)/γd` stated as a hypothesis.

## What is proved here

1. **Hypothesis packages (verbatim forms).**
   * `OutSpanDev460 := @OutSpanDev452 G _ _ _` (Sub454 P-A verbatim);
     `SamplerDefectCD460` = Sub456 `SamplerDefect455` conjuncts (c)+(d)
     verbatim at a chosen level `s` (`Sub456OutSpan.lean:318-326`);
     `hDev460` = Sub457 `row_successor455`'s `hDev` verbatim.
     Bridge: `SamplerDefectCD460` is the `(h s).2.2.2.2.2.2` projection of
     `SamplerDefect455` (`samplerDefectCD460_of_455`), and
     `outSpanDev460_of_samplerDefect455460` is Sub456 `outspanDev455`.
   * `SamplerTransfer460 := @SamplerTransfer452 G _ _ _` (Sub454 P-C
     verbatim: `Sampler438` at centre `0` for all step data);
     `sampler438c460_of_setup460` = Sub452 `sampler438c_proof452` with its
     setup hypotheses verbatim (centred `Sampler438c448` at
     `rankBd452 δs W T K kk`; verbatim centre-`0` needs the extra
     `ZeroCentre452`, Sub452 §7 – flagged, not hidden).
   * `RowGain460`: layer-cake Row successor (placeholder `c460=1/1024`),
     conclusion shape of Sub454 `row_gain452` with
     `min(1/16, c460·εdev²·α·δB·(|G|/|B|)/γd)` in place of
     `min((εdev/2)²αδB,1/16)`.
   * `VolStep460`: **literal** floor265 step
     (`ρ' ∈ [floor265 Γ ρ τ X, 2·floor265 Γ ρ τ X]`, `floor265` =
     Sub300RelTransfer:185 verbatim) + card ratio `|B'| ≤ |B|/10`.
     The Sub454 `VolStep452` conjunct `ρ' ≥ 1/(10|Γ'|)` is
     **dropped** (it does not follow from literal `floor265`,
     Sub457 §5). The ratio `≤1/10` is kept as part of the hypothesis:
     `floor265 ≤ ρ/2` alone does not prove it (see §5 lemma
     `bohr_subset_floor460`, the true consequence: inclusion only).

2. **Step successors.**
   `row_successor460` = Sub457 `row_successor455` (= Sub454 `row_gain452`)
   modulo `OutSpanDev460` + `hDev460`;
   `c2_successor460` = Sub457 `c2_grid_gain455` modulo `SamplerTransfer460`;
   `g2k_successor460` = Sub457 `g2k_grid_successor455`;
   `c2_centred_successor460` = Sub448 `gamma448_c2_gain448` modulo
   `Sampler438c448` (the `gamma448` form, centre existential);
   `terminal_Z460` = Sub457 `terminal_Z455` (Sub441 `two_sided438` via
   Sub457 `Z438_eq_Zval455`).

3. **Termination460 (two-phase).**
   * `exists_terminal_seq460`: dependent choice (`Sub457
     exists_seq_of_step455` via `exists_terminal_seq455`) for the combined
     potential `Psi460 Φ PiF s = Φ s · min (PiF s) 1`, `PiF s = α s / V s ^ 2`.
     Row Phase 1 (`Π<1`): `Π` multiplies by `≥100` (`V` shrinks `/10`), so
     `min Π 1` supplies the uniform factor; the transition step is covered
     by the Row gain `(1+ε²δcΠ/2)` since `Π(1+δ) ≤ 1+Πδ ≤ 1+ε²δcΠ/2`.
     Row Phase 2 (`Π≥1`): `min Π 1 = 1`, gain is the Row gain
     `≥ 1+ε²δc/8`. C2/G2k steps: `Π` does not decrease, `Φ` gains
     `1+δC2`/`1+δG`. Hence uniform gain `1+δ460`,
     `δ460 = min (ε²δc/8) (min δC2 δG)`, and a terminal state is reached
     within `(2/δ460)·log(Psi460 init)⁻¹` steps.
   * Scalar ledger form: `termination460` = Sub454 `ledger452` verbatim
     (Phase 1 `≤1000H+1` via `phase1_bound452`/`pi_mul100_452`;
     Phase 2 `(16/(ε²δc))·4000H`; C2/G2k counts), and
     `steps_total460`: `nR+nC+nG ≤ Csteps460·k¹⁰H⁷` with explicit
     `Csteps460`, from `row_count_le452`/`c2_count_le452`/`g2k_count_le452`.

4. **Volume460.**
   * `log_inv_succ_le460`: **upper** one-step log-radius bound from the
     literal floor (`ρ' ≥ floor265`):
     `log ρ'⁻¹ ≤ log ρ⁻¹ + 2·log τ⁻¹ + 2·log|Γ| + log(1+T) + 20`.
     (Direction opposite to Sub457 `log_inv_floor_step455`, which is the
     lower/deficit direction from `ρ' ≤ 2·floor`.)
   * `cum_log_inv_le460`: cumulation
     `log ρ_n⁻¹ ≤ log ρ_0⁻¹ + Σ_{s<n} inc s`.
   * `vol460`: paper-budget form via Sub459 `vol458_paper_budget`:
     COMP460 orbit datum + budgets `U≤k¹⁰H⁷`, `W=log(2/r)≤k³H²`,
     `t≤k²H` ⇒ `α·N·exp(-C460·k¹³H⁹) ≤ |X'|`, `C460 = 5`
     (`paper_cost460` = Sub459 `paper_cost458`).
   * `deficit460`: the obstruction wrapper (Sub459
     `deficit458_of_floor458`): literal floor steps + Row-saturated
     `U, nR ≥ A·k⁷H` ⇒ `U·W > C·k¹³H⁹`. I.e. the budgets in `vol460`
     do **not** follow from the literal recursion at the corrected
     `ε²δc`-gain; they are exactly what `RowGain460` (layer-cake) +
     orbit compression must supply. Exponent computation in the report
     (`C:\Temp\opencode\sub460_iter.md`).

5. **`iter460_construction`**: `Iter452` (Sub454 §1 verbatim, fields in
   report) modulo `OutSpanDev460`, `SamplerTransfer460`, `RowGain460`,
   `VolStep460`, `Terminal460` (`= Sub457 Terminal455`: volume floor +
   `Z438 ≥ 2^{-k}` + `γ_j ≥ exp(-C442g·H)` + `m ≤ |X' i|`).
   Extraction is Sub457 `iter452_construction455` (explicit sequences);
   honest flag (inherited from Sub457 §4): the numeric `Iter452` fields
   are vacuous at a terminal initial state – the content is producing
   `Terminal460`, i.e. running §2–§4 to a passing state whose parts
   still satisfy the volume floor.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub441GraphInd
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub459Width

namespace Erdos787Analytic.Sub461Iter

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Hypothesis packages (verbatim forms) -/

/-- **P-A verbatim.** `OutSpanDev460` is Sub454 `OutSpanDev452` verbatim
(P-A): for every step datum there is `η ≤ (ε/2)·√(αδB)` with
`‖inSum452‖ ≤ η·(|G|/√(|T||X'|))` under `hDev`. -/
def OutSpanDev460 : Prop :=
  @OutSpanDev452 G _ _ _

/-- **SamplerDefectCD460:** Sub456 `SamplerDefect455` conjuncts (c)+(d)
verbatim at level `s` (`Sub456OutSpan.lean:318-326`): (c) coset deviation
`‖rel_Wχ − rel_Bχ‖ ≤ 2^{-s}` on `spanΓ∖{0}`,
`B = Bohr(Γ,ρ)`; (d) `rel_B`-part sum bound at level `2^{-s}`. -/
noncomputable def SamplerDefectCD460 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (ρ : ℝ) (W X' T : Finset G) (s : ℕ) : Prop :=
  (∀ χ ∈ spanChars268 γ, χ ≠ 0 →
    ‖relCoeff264 W χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
      (((2 : ℝ) ^ s)⁻¹)) ∧
  ‖∑ χ ∈ (spanChars268 γ).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
    (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- **hDev460:** Sub457 `row_successor455`'s deviation hypothesis verbatim. -/
noncomputable def hDev460 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ εdev : ℝ)
    (W X' T : Finset G) : Prop :=
  εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
    ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|

/-- `(c)+(d)` at every level is the projection of Sub456
`SamplerDefect455` (conjuncts 7–8: `.2.2.2.2.2.2`). -/
theorem samplerDefectCD460_of_455 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W X' T : Finset G} {K : ℝ}
    (h : Erdos787Analytic.Sub456OutSpan.SamplerDefect455 γ ρ W X' T K)
    (s : ℕ) :
    SamplerDefectCD460 γ ρ W X' T s :=
  ⟨(h s).2.2.2.2.2.2.1, (h s).2.2.2.2.2.2.2⟩

/-- **P-A from Sub456:** `SamplerDefect455` for all step data ⇒
`OutSpanDev460` (Sub456 `outspanDev455`; at a chosen `s` the hypothesis
used is exactly `SamplerDefectCD460 … s` via `inSum_norm_le455`). -/
theorem outSpanDev460_of_samplerDefect455460
    (hSamp : ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
      (W X' T : Finset G) (K : ℝ),
      Erdos787Analytic.Sub456OutSpan.SamplerDefect455 γ ρ W X' T K) :
    OutSpanDev460 (G := G) :=
  Erdos787Analytic.Sub456OutSpan.outspanDev455 hSamp

/-- **P-C verbatim.** `SamplerTransfer460` is Sub454 `SamplerTransfer452`
verbatim (`Sampler438` at centre `0`, quantified over step data). -/
def SamplerTransfer460 : Prop :=
  @SamplerTransfer452 G _ _ _

/-- `SamplerTransfer460` is literally `SamplerTransfer452` (alias form
for the Sub460 hypothesis list). -/
theorem samplerTransfer460_iff452 :
    SamplerTransfer460 (G := G) ↔ @SamplerTransfer452 G _ _ _ :=
  Iff.rfl

/-- **Centred sampler from Sub452 setup (verbatim hypotheses).**
`samp438c_proof452`'s antecedents copied exactly: regular `Γj, ρj`,
`0<δs≤1`, `W,T` nonempty, doubling `|W+Bohr(Γj,ρj)| ≤ K|W|`, and
`2·(1/2)^kk ≤ eps452 δs W · √(eta452 T)` with Sub452's `eps452/eta452`.
Conclusion: `Sampler438c448` at rank budget `rankBd452 δs W T K kk`
(Sub448 centred form; centre-`0` `Sampler438` additionally needs
Sub452 `ZeroCentre452`). -/
theorem sampler438c460_of_setup460 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs K : ℝ} {kk : ℕ}
    (hρj0 : 0 < ρj) (hρj2 : ρj ≤ 2) (hreg : IsRegularBohr Γj ρj)
    (hdpos : 0 < (Γj.card : ℝ))
    (hδs : 0 < δs) (hδs1 : δs ≤ 1) (hW : W.Nonempty) (hT : T.Nonempty)
    (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((Erdos787Analytic.Sub299Ss51.sumset265 W
        (bohrSet Γj ρj)).card : ℝ) ≤ K * (W.card : ℝ))
    (hkk : 2 * (1 / 2 : ℝ) ^ kk ≤
      Erdos787Analytic.Sub452Sampler438.eps452 δs W *
        Real.sqrt (Erdos787Analytic.Sub452Sampler438.eta452 T)) :
    Sampler438c448 Γj ρj W T X δs
      (Erdos787Analytic.Sub452Sampler438.rankBd452 δs W T K kk) :=
  Erdos787Analytic.Sub452Sampler438.sampler438c_proof452
    hρj0 hρj2 hreg hdpos hδs hδs1 hW hT hK1 hdbl hkk

/-- Placeholder layer-cake constant (sibling `sub460_layercake.md`
absent at start; Sub446 scale `1/1024`). -/
noncomputable def c460 : ℝ := 1 / 1024

/-- **RowGain460 (layer-cake target, hypothesis).** Row successor of
Sub454 `row_gain452` shape, with gain argument
`min (1/16) (c460 · εdev² · α · δB · (|G|/|B|) / γd)`
(`γd` = endpoint density parameter, `gamma448` form) in place of
`min ((εdev/2)²αδB) (1/16)`: active `χ`, `0<τE≤1/4`,
`τE ≤ ‖relCoeff264 W χ‖`, gain bound on `τE²`, regular sub-Bohr
`Bohr(insert χ Γ, ρ')` with `ρ' ∈ [floor265, 2·floor265]`, rank `+1`,
and density gain `(1 + min(...)/2)` on `W` at centre `x'`. -/
def RowGain460 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εdev α δB γd : ℝ},
    0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < α → 0 < εdev → 0 < δB → 0 < γd → γd ≤ 1 →
    α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    hDev460 γ ρ εdev W X' T →
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
          (c460 * εdev ^ 2 * α * δB *
            ((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) / γd) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min (1 / 16)
            (c460 * εdev ^ 2 * α * δB *
              ((Fintype.card G : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) / γd) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x'

/-- **`VolStep460` (literal floor + ratio).** At a floor265 step
(`floor265 Γ ρ τ X ≤ ρ' ≤ 2·floor265 Γ ρ τ X`, `floor265` = Sub300:185
verbatim): `|Bohr(insert χ Γ, ρ')| ≤ |Bohr(Γ,ρ)|/10`.
Replacement of Sub454 `VolStep452`: the `ρ' ≥ 1/(10|Γ'|)` conjunct is
removed; the ratio is retained as hypothesis (not proved from
`floor265 ≤ ρ/2` – see `bohr_subset_floor460`). -/
def VolStep460 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ τ : ℝ},
    0 < ρ → ρ ≤ 2 →
    0 < ((Finset.univ.image γ).card : ℝ) →
    IsRegularBohr (Finset.univ.image γ) ρ →
    ∀ {X : Finset G}, X.Nonempty → X ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < τ → τ ≤ 1 / 4 →
    ∀ {χ : AddChar G ℂ} {ρ' : ℝ},
    floor265 (Finset.univ.image γ) ρ τ X ≤ ρ' →
    ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X →
    ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ≤
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / 10

/-- **Terminal460** = Sub457 `Terminal455` verbatim: terminal parts
`X' ⊆ S`, `W` doubled from `S`, `γ_j ≥ exp(-C442g·H)`, `m ≤ |X' i|`,
`Z438 ≥ 2^{-k}` (via `terminal_Z460` below), and volume floor
`Nα·exp(-Cinit452·H²) ≤ m`. -/
def Terminal460 : Prop :=
  Terminal455

/-- Volume constant in `vol460`: `C460 = 5` (Sub459 `paper_cost458`). -/
noncomputable def C460 : ℝ := 5

/-- Total-steps constant: Row `(64000·9216²·92160000+1001)` (Sub454
`row_count_le452`) + C2 `(128·9216·5000)` (`c2_count_le452`) + G2k
`(128·5000)` (`g2k_count_le452`), at scale `k¹⁰H⁷`. -/
noncomputable def Csteps460 : ℝ :=
  (64000 * 9216 ^ 2 * 92160000 + 1001) + (128 * 9216 * 5000) + (128 * 5000)

/-- **Smax460** (ledger scale): sum of the three `ledger452` RHS bounds. -/
noncomputable def Smax460 (k : ℕ) : ℝ :=
  (1000 * H442 k + 1 +
      (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k)) +
    ((2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
      (5000 * (k : ℝ) * H442 k)) +
    ((2 / ((Real.log 2 / 32) / (k : ℝ))) *
      (5000 * (k : ℝ) * H442 k))

/-- Combined two-phase potential: `Ψ s = Φ s · min (PiF s) 1`. -/
noncomputable def Psi460 {State : Type*} (Φ PiF : State → ℝ) (s : State) : ℝ :=
  Φ s * min (PiF s) 1

/-! ## §2. Step successors -/

/-- **Row successor460** = Sub457 `row_successor455` (= Sub454
`row_gain452`) modulo `OutSpanDev460` + `hDev460` (verbatim forms):
regular `Bohr(insert χ Γ, ρ')`, `ρ' ∈ [floor265, 2·floor265]`, rank `+1`,
gain `1 + min((ε/2)²αδB,1/16)/2` on `W`. -/
theorem row_successor460 (hOutSpan : OutSpanDev460 (G := G)) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εdev α δB : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : hDev460 γ ρ εdev W X' T) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' :=
  row_successor455 hOutSpan γ hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
    hα hε hδB hWdens hX'dens hδdens hsout hDev

/-- **C2 successor460** = Sub457 `c2_grid_gain455` modulo
`SamplerTransfer460`: grid failure ⇒ thin endpoint + regular sub-Bohr
with gain `1 + (log2/32)/(9216k²)` on `W` (at a centre, `dens127`). -/
theorem c2_successor460 (hSamp : SamplerTransfer460 (G := G))
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ} {W Xi Xj : Finset G}
    {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (p + 1) <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * ((((9216 * k ^ 2) * (p + 1) : ℕ)) : ℝ))) :
    ∃ r < 2, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ 2 ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1))) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        γ * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
          dens127 W (bohrSet Γ' ρ') c :=
  c2_grid_gain455 hSamp hk hp16 hXi hXj hγpos hγ1 hgrid hδs

/-- **G2k successor460** = Sub457 `g2k_grid_successor455` (= Sub454
`g2k_gain442_452`) modulo `SamplerTransfer460`. -/
theorem g2k_successor460 (h : SamplerTransfer460 (G := G))
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ} {W Xi Xj : Finset G}
    {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 1 ≤ k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (k * p) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (((k * p : ℕ) : ℝ)))) :
    ∃ r < 2 * k, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (2 * k) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ (k * p)) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 + Real.log 2 / (32 * (k : ℝ))) * γ ≤
          density438 W (bohrSet Γ' ρ') :=
  g2k_grid_successor455 h hk hp16 hXi hXj hγpos hγ1 hgrid hδs

/-- **Centred C2 successor460** (Sub448 `gamma448_c2_gain448` form):
with `Sampler438c448` (e.g. from `sampler438c460_of_setup460`), the
`gamma448` density at the old centre gains `(1+(log2/32)/(9216k²))`
at a new centre. -/
theorem c2_centred_successor460 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs rankBd : ℝ} {p k : ℕ} {cj : G}
    (hk : 0 < k)
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < gamma448 W Γj ρj cj) (hγ1 : gamma448 W Γj ρj cj ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / gamma448 W Γj ρj cj) ^
        ((9216 * k ^ 2) * (p + 1))))
    (hsamp : Sampler438c448 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      gamma448 W Γj ρj cj * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        gamma448 W Γ' ρ' c :=
  gamma448_c2_gain448 hk hX hT hγpos hγ1 hp16 hmom hsamp hδs

/-- **Terminal Z datum460** = Sub457 `terminal_Z455`: Row/C2/G2k tests
pass for `kernel455` on parts `X'` ⇒ `1/2^k ≤ Z438 X' W γ`
(Sub441 `two_sided438` via `Z438_eq_Zval455`). This is the `Z` field
of `Terminal460`/`Iter452`. -/
theorem terminal_Z460 {k N : ℕ} {X' : Fin k → Finset (ZMod N)}
    {W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {B : ℝ} {p : ℕ}
    (hX'ne : ∀ i, (X' i).Nonempty)
    (hB : 1 ≤ B) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ (x : ↥(X' i)) (y : ↥(X' j)),
      0 ≤ kernel455 X' W γ i j x y ∧ kernel455 X' W γ i j x y ≤ B)
    (hrow : ∀ i j, i < j → ∀ x : ↥(X' i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (kernel455 X' W γ i j x))
    (hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (p + 1))
    (hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (k * p)) :
    1 / (2 : ℝ) ^ k ≤ Z438 X' W γ :=
  terminal_Z455 hX'ne hB hp2 heven hpL hFB hrow hC2 hG2k

/-! ## §3. Two-phase termination -/

/-- **exists_terminal_seq460 (two-phase, combined potential).**
Dependent-choice sequence (`Sub457 exists_terminal_seq455` applied to
`Psi460 Φ Π = Φ·min(Π,1)`) reaching a terminal state within
`(2/δ460)·log(Psi460 init)⁻¹`, `δ460 = min (ε²δc/8) (min δC2 δG)`,
from a step spec with three cases at nonterminal steps:
Row (`Φ` gains `1+min(ε²δcΠ,1/16)/2`, `Φ` monotone, `Π` multiplies
by `≥100` – i.e. `α` monotone and `V` shrinks by `/10`, Sub454
`pi_mul100_452`), C2 (`Φ` gains `1+δC2`, `Π` nondecreasing), G2k
(`Φ` gains `1+δG`, `Π` nondecreasing); terminal steps stutter.
Phase 1 (`Π<1`) gain comes from `min Π 1` (factor `100`, transition
step via `Π(1+δ) ≤ 1+ε²δcΠ/2`); Phase 2 (`Π≥1`) from the Row gain
`≥1+ε²δc/8`. This adapts `exists_terminal_seq455`'s uniform-gain
argument to the non-uniform two-phase Row gain of `ledger452`. -/
theorem exists_terminal_seq460 {State : Type*} {Inv : State → Prop}
    {Step : State → State → Prop} {Term : State → Prop} {Φ PiF : State → ℝ}
    {ε δc δC2 δG : ℝ} {init : State} (hinit : Inv init)
    (hstep : ∀ s, Inv s → ∃ t, Step s t ∧ Inv t ∧ (Term s → t = s) ∧
      (¬ Term s →
        (Φ s * (1 + min (ε ^ 2 * δc * PiF s) (1 / 16) / 2) ≤ Φ t ∧
          Φ s ≤ Φ t ∧ PiF s * 100 ≤ PiF t) ∨
        (Φ s * (1 + δC2) ≤ Φ t ∧ PiF s ≤ PiF t) ∨
        (Φ s * (1 + δG) ≤ Φ t ∧ PiF s ≤ PiF t)))
    (hεdcpos : 0 < ε ^ 2 * δc) (hεdc16 : ε ^ 2 * δc ≤ 1 / 16)
    (hδC2pos : 0 < δC2) (hδC2le : δC2 ≤ 1)
    (hδGpos : 0 < δG) (hδGle : δG ≤ 1)
    (hΦpos : ∀ s, Inv s → 0 < Φ s) (hΦ1 : ∀ s, Inv s → Φ s ≤ 1)
    (hPiFpos : ∀ s, Inv s → 0 < PiF s) :
    ∃ (seq : ℕ → State) (n0 : ℕ), seq 0 = init ∧ (∀ s, Inv (seq s)) ∧
      (∀ s, Step (seq s) (seq (s + 1))) ∧ Term (seq n0) ∧
      (∀ s, s < n0 → ¬ Term (seq s)) ∧
      (n0 : ℝ) ≤ (2 / min (ε ^ 2 * δc / 8) (min δC2 δG)) *
        Real.log (Psi460 Φ PiF init)⁻¹ := by
  classical
  set δ : ℝ := min (ε ^ 2 * δc / 8) (min δC2 δG) with hδdef
  have hδpos : 0 < δ :=
    lt_min (by linarith [hεdcpos]) (lt_min hδC2pos hδGpos)
  have hδle1 : δ ≤ 1 := by
    calc δ ≤ ε ^ 2 * δc / 8 := min_le_left _ _
      _ ≤ (1 / 16) / 8 := by linarith [hεdc16]
      _ ≤ 1 := by norm_num
  have hδleε : δ ≤ ε ^ 2 * δc / 8 := min_le_left _ _
  have hδleC2 : δ ≤ δC2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδleG : δ ≤ δG := le_trans (min_le_right _ _) (min_le_right _ _)
  have hΨpos : ∀ s, Inv s → 0 < Psi460 Φ PiF s := by
    intro s hs
    unfold Psi460
    have hmin1 : (0 : ℝ) ≤ min (PiF s) 1 :=
      le_min (hPiFpos s hs).le (by norm_num)
    have hminpos : (0 : ℝ) < min (PiF s) 1 :=
      lt_min (hPiFpos s hs) (by norm_num)
    exact mul_pos (hΦpos s hs) hminpos
  have hΨ1 : ∀ s, Inv s → Psi460 Φ PiF s ≤ 1 := by
    intro s hs
    unfold Psi460
    have hmin1 : min (PiF s) 1 ≤ 1 := min_le_right _ _
    have hminnn : (0 : ℝ) ≤ min (PiF s) 1 :=
      le_min (hPiFpos s hs).le (by norm_num)
    calc Φ s * min (PiF s) 1 ≤ 1 * 1 :=
          mul_le_mul (hΦ1 s hs) hmin1 hminnn (by norm_num)
      _ = 1 := one_mul 1
  have hstepΨ : ∀ s, Inv s → ∃ t, Step s t ∧ Inv t ∧
      (Term s → t = s) ∧
      (¬ Term s → Psi460 Φ PiF s * (1 + δ) ≤ Psi460 Φ PiF t) := by
    intro s hs
    obtain ⟨t, hStep, hInvt, hstut, hcases⟩ := hstep s hs
    refine ⟨t, hStep, hInvt, hstut, fun hnt => ?_⟩
    have hΦspos : 0 < Φ s := hΦpos s hs
    have hPiFspos : 0 < PiF s := hPiFpos s hs
    rcases hcases hnt with ⟨hRow, hΦmono, hPiF100⟩ | ⟨hC2g, hPiFmono⟩ |
      ⟨hGg, hPiFmono⟩
    · -- Row, two phases.
      by_cases hPiF1 : 1 ≤ PiF s
      · -- Phase 2: min Π 1 = min Πt 1 = 1.
        have hmin_s : min (PiF s) 1 = 1 := min_eq_right hPiF1
        have hPiFt1 : 1 ≤ PiF t := le_trans hPiF1 (by linarith [hPiF100, hPiFspos])
        have hmin_t : min (PiF t) 1 = 1 := min_eq_right hPiFt1
        have hmin_ge : ε ^ 2 * δc ≤ min (ε ^ 2 * δc * PiF s) (1 / 16) := by
          have hge : ε ^ 2 * δc * 1 ≤ ε ^ 2 * δc * PiF s :=
            mul_le_mul_of_nonneg_left hPiF1 hεdcpos.le
          rw [mul_one] at hge
          exact le_min hge hεdc16
        have hfac : (1 : ℝ) + δ ≤
            1 + min (ε ^ 2 * δc * PiF s) (1 / 16) / 2 := by
          linarith [hmin_ge, hδleε, hεdcpos]
        have hΨs : Psi460 Φ PiF s = Φ s := by
          unfold Psi460; rw [hmin_s, mul_one]
        have hΨt : Psi460 Φ PiF t = Φ t := by
          unfold Psi460; rw [hmin_t, mul_one]
        rw [hΨs, hΨt]
        exact le_trans (mul_le_mul_of_nonneg_left hfac hΦspos.le) hRow
      · -- Phase 1: PiF s < 1, min (PiF s) 1 = PiF s.
        have hPiFs1 : PiF s < 1 := lt_of_not_ge hPiF1
        have hmin_s : min (PiF s) 1 = PiF s := min_eq_left hPiFs1.le
        have hΨs : Psi460 Φ PiF s = Φ s * PiF s := by
          unfold Psi460; rw [hmin_s]
        by_cases hPiFt1 : 1 ≤ PiF t
        · -- Transition step: min (PiF t) 1 = 1.
          have hmin_t : min (PiF t) 1 = 1 := min_eq_right hPiFt1
          have hΨt : Psi460 Φ PiF t = Φ t := by
            unfold Psi460; rw [hmin_t, mul_one]
          have hmin_eq : min (ε ^ 2 * δc * PiF s) (1 / 16 : ℝ) =
              ε ^ 2 * δc * PiF s := by
            apply min_eq_left
            calc ε ^ 2 * δc * PiF s ≤ ε ^ 2 * δc * 1 :=
                  mul_le_mul_of_nonneg_left hPiFs1.le hεdcpos.le
              _ = ε ^ 2 * δc := mul_one _
              _ ≤ 1 / 16 := hεdc16
          have hkey : PiF s * (1 + δ) ≤
              1 + min (ε ^ 2 * δc * PiF s) (1 / 16) / 2 := by
            rw [hmin_eq]
            nlinarith [hPiFspos.le, hPiFs1.le, hδleε, hεdcpos.le, hδpos.le]
          rw [hΨs, hΨt]
          calc Φ s * PiF s * (1 + δ) = Φ s * (PiF s * (1 + δ)) := by ring
            _ ≤ Φ s * (1 + min (ε ^ 2 * δc * PiF s) (1 / 16) / 2) :=
                mul_le_mul_of_nonneg_left hkey hΦspos.le
            _ ≤ Φ t := hRow
        · -- Pure Phase 1: min (PiF t) 1 = PiF t ≥ 100·PiF s.
          have hPiFtlt : PiF t < 1 := lt_of_not_ge hPiFt1
          have hmin_t : min (PiF t) 1 = PiF t := min_eq_left hPiFtlt.le
          have hΨt : Psi460 Φ PiF t = Φ t * PiF t := by
            unfold Psi460; rw [hmin_t]
          have hfac1 : (1 : ℝ) ≤
              1 + min (ε ^ 2 * δc * PiF s) (1 / 16) / 2 := by
            have h1 : (0 : ℝ) ≤ min (ε ^ 2 * δc * PiF s) (1 / 16) :=
              le_min (mul_nonneg hεdcpos.le hPiFspos.le) (by norm_num)
            linarith
          have hΦtge : Φ s ≤ Φ t := hΦmono
          have hPiFtge : PiF s * (1 + δ) ≤ PiF t := by
            calc PiF s * (1 + δ) ≤ PiF s * 100 :=
                  mul_le_mul_of_nonneg_left
                    (by linarith [hδle1]) hPiFspos.le
              _ ≤ PiF t := hPiF100
          rw [hΨs, hΨt]
          calc Φ s * PiF s * (1 + δ) = Φ s * (PiF s * (1 + δ)) := by ring
            _ ≤ Φ s * PiF t := mul_le_mul_of_nonneg_left hPiFtge hΦspos.le
            _ ≤ Φ t * PiF t :=
                mul_le_mul_of_nonneg_right hΦtge (hPiFpos t hInvt).le
    · -- C2 step.
      have hminmono : min (PiF s) 1 ≤ min (PiF t) 1 :=
        min_le_min hPiFmono le_rfl
      have hminnn : (0 : ℝ) ≤ min (PiF s) 1 :=
        le_min hPiFspos.le (by norm_num)
      have hfac : (1 : ℝ) + δ ≤ 1 + δC2 := by linarith [hδleC2]
      have hΦtnn : (0 : ℝ) ≤ Φ t := (hΦpos t hInvt).le
      unfold Psi460
      calc Φ s * min (PiF s) 1 * (1 + δ)
          = (Φ s * (1 + δ)) * min (PiF s) 1 := by ring
        _ ≤ (Φ s * (1 + δC2)) * min (PiF s) 1 := by
            apply mul_le_mul_of_nonneg_right _ hminnn
            exact mul_le_mul_of_nonneg_left hfac hΦspos.le
        _ ≤ Φ t * min (PiF t) 1 :=
            mul_le_mul hC2g hminmono hminnn hΦtnn
    · -- G2k step.
      have hminmono : min (PiF s) 1 ≤ min (PiF t) 1 :=
        min_le_min hPiFmono le_rfl
      have hminnn : (0 : ℝ) ≤ min (PiF s) 1 :=
        le_min hPiFspos.le (by norm_num)
      have hfac : (1 : ℝ) + δ ≤ 1 + δG := by linarith [hδleG]
      have hΦtnn : (0 : ℝ) ≤ Φ t := (hΦpos t hInvt).le
      unfold Psi460
      calc Φ s * min (PiF s) 1 * (1 + δ)
          = (Φ s * (1 + δ)) * min (PiF s) 1 := by ring
        _ ≤ (Φ s * (1 + δG)) * min (PiF s) 1 := by
            apply mul_le_mul_of_nonneg_right _ hminnn
            exact mul_le_mul_of_nonneg_left hfac hΦspos.le
        _ ≤ Φ t * min (PiF t) 1 :=
            mul_le_mul hGg hminmono hminnn hΦtnn
  obtain ⟨seq, n0, hseq0, hInv, hStep, hterm, hbefore, hnR⟩ :=
    exists_terminal_seq455 hinit hstepΨ hδpos hδle1 hΨpos hΨ1
  exact ⟨seq, n0, hseq0, hInv, hStep, hterm, hbefore, hnR⟩

/-- **Phase 1 bound460** = Sub454 `phase1_bound452` verbatim:
`Π_{s+1} ≥ 100Π_s` (`V` shrinks `/10`) with `Π_s < 1` for `s<n` and
`α_0 ≥ exp(-4000H)` gives `n ≤ 1000H+1`. -/
theorem phase1_bound460 {αseq Vseq : ℕ → ℝ} {H : ℝ} (hH1 : 1 ≤ H)
    (hαpos : ∀ n, 0 < αseq n) (hVpos : ∀ n, 0 < Vseq n)
    (hVle1 : ∀ n, Vseq n ≤ 1)
    (hαmono : ∀ n, αseq n ≤ αseq (n + 1))
    (hVstep : ∀ n, Vseq (n + 1) ≤ Vseq n / 10)
    (hα0 : Real.exp (-(4000 * H)) ≤ αseq 0) {n : ℕ}
    (hlt : ∀ s, s < n → αseq s / (Vseq s) ^ 2 < 1) :
    (n : ℝ) ≤ 1000 * H + 1 :=
  phase1_bound452 hH1 hαpos hVpos hVle1 hαmono hVstep hα0 hlt

/-- **termination460 (ledger form).** Scalar two-phase termination =
Sub454 `ledger452` verbatim, plus total schedule `nR+nC+nG ≤ Smax460 k`:
there is a terminal schedule length `≤ Smax460`. Hypotheses are
`ledger452`'s verbatim (Row two-phase gain with
`ε=eps452 k=1/(9216k²)`, `δc=deltac452 k=1/(92160000k³)`; C2 gain
`deltaC2452 k=(log2/32)/(9216k²)`; G2k gain `deltaG452 k=(log2/32)/k`;
initial logs `4000H`/`5000H`/`5000H`). -/
theorem termination460 {k : ℕ} (hk : 2 ≤ k)
    {αseq Vseq : ℕ → ℝ} {γC γG : ℕ → Fin k → ℝ} {nR nC nG n0 : ℕ}
    {Δrank : ℕ → ℝ}
    (hαpos : ∀ n, 0 < αseq n) (hαle1 : ∀ n, αseq n ≤ 1)
    (hVpos : ∀ n, 0 < Vseq n) (hVle1 : ∀ n, Vseq n ≤ 1)
    (hαmono : ∀ n, αseq n ≤ αseq (n + 1))
    (hVstep : ∀ n, Vseq (n + 1) ≤ Vseq n / 10)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hRowGain : ∀ s, s < nR → αseq s * (1 +
      min ((eps452 k) ^ 2 * (deltac452 k) * (αseq s / (Vseq s) ^ 2))
        (1 / 16) / 2) ≤ αseq (s + 1))
    (hC2Gain : ∀ s, s < nC → (∏ j, γC s j) * (1 + deltaC2452 k) ≤
      ∏ j, γC (s + 1) j)
    (hγCpos : ∀ s j, 0 < γC s j) (hγCle1 : ∀ s j, γC s j ≤ 1)
    (hγC0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γC 0 j)
    (hG2kGain : ∀ s, s < nG → (∏ j, γG s j) * (1 + deltaG452 k) ≤
      ∏ j, γG (s + 1) j)
    (hγGpos : ∀ s j, 0 < γG s j) (hγGle1 : ∀ s j, γG s j ≤ 1)
    (hγG0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γG 0 j)
    (hΔsched : ∑ i ∈ Finset.range n0, Δrank i ≤ (nR : ℝ) +
      (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
      (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)) :
    (∃ Smax : ℝ, (nR + nC + nG : ℕ) ≤ Smax ∧
      (nR : ℝ) ≤ 1000 * H442 k + 1 +
          (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k) ∧
      (nC : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
        (5000 * (k : ℝ) * H442 k) ∧
      (nG : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
        (5000 * (k : ℝ) * H442 k) ∧
      (∑ i ∈ Finset.range n0, Δrank i) ≤
        Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7) ∧
      Smax460 k = (1000 * H442 k + 1 +
          (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k)) +
        ((2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
          (5000 * (k : ℝ) * H442 k)) +
        ((2 / ((Real.log 2 / 32) / (k : ℝ))) *
          (5000 * (k : ℝ) * H442 k)) := by
  obtain ⟨hnR, hnC, hnG, hΔ⟩ := ledger452 hk hαpos hαle1 hVpos hVle1
    hαmono hVstep hα0 hRowGain hC2Gain hγCpos hγCle1 hγC0 hG2kGain
    hγGpos hγGle1 hγG0 hΔsched
  refine ⟨⟨Smax460 k, ?_, hnR, hnC, hnG, hΔ⟩, rfl⟩
  have hcast : ((nR + nC + nG : ℕ) : ℝ) =
      (nR : ℝ) + (nC : ℝ) + (nG : ℝ) := by push_cast; ring
  rw [hcast]
  unfold Smax460
  linarith [hnR, hnC, hnG]

/-- **steps_total460.** Schedule length at polynomial scale:
`nR+nC+nG ≤ Csteps460·k¹⁰·H⁷` from the three Sub454 count bounds
(`row_count_le452`: `(64000·9216²·92160000+1001)k¹⁰H⁷`;
`c2_count_le452`: `(128·9216·5000)k³H`;
`g2k_count_le452`: `(128·5000)k²H`; `k³H, k²H ≤ k¹⁰H⁷` for `k,H≥1`). -/
theorem steps_total460 {k : ℕ} (hk : 2 ≤ k) {nR nC nG : ℕ}
    (hnR : (nR : ℝ) ≤ 1000 * H442 k + 1 +
      (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k))
    (hnC : (nC : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
      (5000 * (k : ℝ) * H442 k))
    (hnG : (nG : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
      (5000 * (k : ℝ) * H442 k)) :
    ((nR + nC + nG : ℕ) : ℝ) ≤ Csteps460 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith [hH1]
  have hR := row_count_le452 hk hnR
  have hC := c2_count_le452 hk hnC
  have hG := g2k_count_le452 hk hnG
  have hmonoC : (k : ℝ) ^ 3 * H442 k ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (show 3 ≤ 10 by norm_num))
      (by simpa using pow_le_pow_right₀ hH1 (show 1 ≤ 7 by norm_num)) hHnn
      (pow_nonneg hkposR.le 10)
  have hmonoG : (k : ℝ) ^ 2 * H442 k ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (show 2 ≤ 10 by norm_num))
      (by simpa using pow_le_pow_right₀ hH1 (show 1 ≤ 7 by norm_num)) hHnn
      (pow_nonneg hkposR.le 10)
  have hC' : (nC : ℝ) ≤ (128 * 9216 * 5000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by
    calc (nC : ℝ) ≤ (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k := hC
      _ = (128 * 9216 * 5000) * ((k : ℝ) ^ 3 * H442 k) := by ring
      _ ≤ (128 * 9216 * 5000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_left hmonoC (by norm_num)
  have hG' : (nG : ℝ) ≤ (128 * 5000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by
    calc (nG : ℝ) ≤ (128 * 5000) * (k : ℝ) ^ 2 * H442 k := hG
      _ = (128 * 5000) * ((k : ℝ) ^ 2 * H442 k) := by ring
      _ ≤ (128 * 5000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_left hmonoG (by norm_num)
  have hcast : ((nR + nC + nG : ℕ) : ℝ) =
      (nR : ℝ) + (nC : ℝ) + (nG : ℝ) := by push_cast; ring
  rw [hcast]
  have hR' : (nR : ℝ) ≤
      (64000 * 9216 ^ 2 * 92160000 + 1001) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by
    calc (nR : ℝ) ≤ (64000 * 9216 ^ 2 * 92160000 + 1001) *
          (k : ℝ) ^ 10 * (H442 k) ^ 7 := hR
      _ = (64000 * 9216 ^ 2 * 92160000 + 1001) *
            ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by ring
  unfold Csteps460
  calc (nR : ℝ) + (nC : ℝ) + (nG : ℝ)
      ≤ (64000 * 9216 ^ 2 * 92160000 + 1001) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) +
          (128 * 9216 * 5000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) +
          (128 * 5000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by
        linarith [hR', hC', hG']
    _ = ((64000 * 9216 ^ 2 * 92160000 + 1001) + (128 * 9216 * 5000) +
          (128 * 5000)) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring

/-- Rank total460 = Sub454 `rank_total452` (schedule + counts ⇒
`ΣΔrank ≤ Ctot452·k¹⁰H⁷`, C2/G2k rank `Crank452·k⁵H²`/step). -/
theorem rank_total460 {k : ℕ} (hk : 2 ≤ k) {nR nC nG : ℕ} {Δsum : ℝ}
    (hnR : (nR : ℝ) ≤ (64000 * 9216 ^ 2 * 92160000 + 1001) *
      (k : ℝ) ^ 10 * (H442 k) ^ 7)
    (hnC : (nC : ℝ) ≤ (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k)
    (hnG : (nG : ℝ) ≤ (128 * 5000) * (k : ℝ) ^ 2 * H442 k)
    (hΔ : Δsum ≤ (nR : ℝ) +
      (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
      (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)) :
    Δsum ≤ Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
  rank_total452 hk hnR hnC hnG hΔ

/-! ## §4. Literal-floor volume: subset, upper log-radius, cumulation -/

/-- **Literal floor inclusion (the true consequence of `ρ' ≤ ρ`).**
At a floor265 interval step, `Bohr(insert χ Γ, ρ') ⊆ Bohr(Γ, ρ)`
(`ρ' ≤ ρ` from Sub457 `floor265_le455`: `ρ' ≤ 2·floor ≤ ρ/16·10⁶·|Γ|²`).
The card ratio `≤1/10` in `VolStep460` is **not** proved here:
`floor265 ≤ ρ/2` (Sub300 `exists_regular_ge_floor265` doc) gives only
this inclusion; e.g. `Γ = {0}` (trivial character, `Bohr = univ` for
every radius) has ratio `1`. The `/10` ratio is part of the
`VolStep460` hypothesis (Sub334-finish input), flagged in the report. -/
theorem bohr_subset_floor460 {Γ : Finset (AddChar G ℂ)} {ρ ρ' τ : ℝ}
    {X : Finset G} {χ : AddChar G ℂ}
    (hρ : 0 < ρ) (hdpos : 0 < (Γ.card : ℝ))
    (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet Γ ρ)
    (hρ'le : ρ' ≤ 2 * floor265 Γ ρ τ X) :
    bohrSet (insert χ Γ) ρ' ⊆ bohrSet Γ ρ ∧ ρ' ≤ ρ := by
  have hfloor := floor265_le455 hρ hdpos hτ hτ4 hX hXB
  have hρ'le2 : ρ' ≤ ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
    have h1 : 2 * floor265 Γ ρ τ X ≤ ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
      have h2 : 2 * (ρ / (32000000 * (Γ.card : ℝ) ^ 2)) =
          ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
        field_simp [hdpos.ne']
        ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left hfloor (by norm_num)
    exact le_trans hρ'le h1
  have hMpos : (0 : ℝ) < 16000000 * (Γ.card : ℝ) ^ 2 := by positivity
  have hρ'leρ : ρ' ≤ ρ := by
    refine le_trans hρ'le2 ?_
    rw [div_le_iff₀ hMpos]
    have hMge : (1 : ℝ) ≤ 16000000 * (Γ.card : ℝ) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ (Γ.card : ℝ) := by
        have hn : 0 < Γ.card := by exact_mod_cast hdpos
        exact_mod_cast hn
      nlinarith [hd1, hdpos]
    nlinarith [hρ.le, hMge]
  exact ⟨bohrSet_subset438 (Finset.subset_insert χ Γ) hρ'leρ, hρ'leρ⟩

/-- `log (2·10⁶) ≤ 20` (via `log 10 ≤ 3`, `log 2 ≤ 1`). -/
theorem log_two_mul_mil_le460 : Real.log (2000000 : ℝ) ≤ 20 := by
  have hlog10 : Real.log 10 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)]
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h27 : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ Real.exp 3 := by
      have heq : Real.exp 3 =
          Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [heq]
    have hmul : (2.7 : ℝ) * 2.7 * 2.7 ≤
        Real.exp 1 * Real.exp 1 * Real.exp 1 :=
      mul_le_mul (mul_le_mul h1 h1 (by norm_num) (Real.exp_pos 1).le)
        h1 (by norm_num)
        (mul_nonneg (Real.exp_pos 1).le (Real.exp_pos 1).le)
    norm_num at hmul ⊢
    linarith [hmul, h27]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [log_two_le_one442]
  have heq : Real.log (2000000 : ℝ) = Real.log 2 + 6 * Real.log 10 := by
    have h : (2000000 : ℝ) = 2 * 10 ^ 6 := by norm_num
    rw [h, Real.log_mul (by norm_num) (pow_ne_zero 6 (by norm_num)),
      Real.log_pow]
    push_cast
    ring
  rw [heq]
  linarith [hlog2, hlog10]

/-- **One-step upper log-radius bound from literal floor265.**
If `ρ' ≥ floor265 Γ ρ τ X` (the `VolStep460` lower interval endpoint),
`0<τ`, `0<|Γ|`, `X ⊆ Bohr(Γ,ρ)` nonempty, then with
`T = 2·log(2|Bohr(Γ,ρ)|/|X|) + 2·log 2` (the `floor265` correction):
`log ρ'⁻¹ ≤ log ρ⁻¹ + 2·log τ⁻¹ + 2·log|Γ| + log(1+T) + 20`.
Proof: `floor265 = ρ·½·τ²/(10⁶|Γ|²(1+T)) ≤ ρ'` inverted and logged;
`log(2·10⁶) ≤ 20`. Direction is opposite to Sub457
`log_inv_floor_step455` (deficit direction, from `ρ' ≤ 2·floor`). -/
theorem log_inv_succ_le460 {Γ : Finset (AddChar G ℂ)} {ρ ρ' τ : ℝ}
    {X : Finset G} (hρ : 0 < ρ) (hρ'pos : 0 < ρ')
    (hdpos : 0 < (Γ.card : ℝ)) (hτ : 0 < τ)
    (hX : X.Nonempty) (hXB : X ⊆ bohrSet Γ ρ)
    (hρ'ge : floor265 Γ ρ τ X ≤ ρ') :
    Real.log ρ'⁻¹ ≤ Real.log ρ⁻¹ + 2 * Real.log τ⁻¹ +
      2 * Real.log (Γ.card : ℝ) +
      Real.log (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) /
        (X.card : ℝ)) + 2 * Real.log 2)) + 20 := by
  classical
  set B := bohrSet Γ ρ with hBdef
  set Tt : ℝ := 2 * Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) +
    2 * Real.log 2 with hTdef
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hXleB : (X.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXB
  have hratio : (1 : ℝ) ≤ (2 * (B.card : ℝ)) / (X.card : ℝ) := by
    rw [one_le_div hXpos]
    linarith [hXleB]
  have hTnn : 0 ≤ Tt := by
    have h1 : 0 ≤ Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) :=
      Real.log_nonneg hratio
    have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    rw [hTdef]
    linarith
  have h1Tpos : (0 : ℝ) < 1 + Tt := by linarith [hTnn]
  have hfloorEq : floor265 Γ ρ τ X =
      (ρ * (1 / 2) * τ ^ 2) /
        (1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt)) := by
    unfold floor265
    rw [hTdef, ← hBdef]
  have hdenpos : (0 : ℝ) < 1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt) := by
    positivity
  have hnumpos : (0 : ℝ) < ρ * (1 / 2) * τ ^ 2 := by positivity
  -- Invert: ρ'⁻¹ ≤ floor⁻¹ = (10⁶|Γ|²(1+T))/(ρ·½·τ²).
  have hfloorpos : 0 < floor265 Γ ρ τ X := by
    rw [hfloorEq]; exact div_pos hnumpos hdenpos
  have hinvle : ρ'⁻¹ ≤ (floor265 Γ ρ τ X)⁻¹ :=
    inv_anti₀ hfloorpos hρ'ge
  have hinvEq : (floor265 Γ ρ τ X)⁻¹ =
      (1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt)) / (ρ * (1 / 2) * τ ^ 2) := by
    rw [hfloorEq, inv_div]
  have hlogle : Real.log ρ'⁻¹ ≤
      Real.log ((1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt)) /
        (ρ * (1 / 2) * τ ^ 2)) := by
    apply Real.log_le_log (inv_pos.mpr hρ'pos)
    rw [← hinvEq]; exact hinvle
  have hDenNe : (1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt)) ≠ 0 := hdenpos.ne'
  have hNumNe : (ρ * (1 / 2) * τ ^ 2) ≠ 0 := hnumpos.ne'
  rw [Real.log_div hDenNe hNumNe] at hlogle
  have hlogDen : Real.log (1000000 * (Γ.card : ℝ) ^ 2 * (1 + Tt)) =
      6 * Real.log 10 + 2 * Real.log (Γ.card : ℝ) + Real.log (1 + Tt) := by
    have h1 : (1000000 : ℝ) = 10 ^ 6 := by norm_num
    rw [h1,
      Real.log_mul (mul_ne_zero (pow_ne_zero 6 (by norm_num))
        (pow_ne_zero 2 hdpos.ne')) h1Tpos.ne',
      Real.log_mul (pow_ne_zero 6 (by norm_num)) (pow_ne_zero 2 hdpos.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogNum : Real.log (ρ * (1 / 2) * τ ^ 2) =
      Real.log ρ + Real.log (1 / 2) + 2 * Real.log τ := by
    rw [Real.log_mul (mul_ne_zero hρ.ne' (by norm_num))
        (pow_ne_zero 2 hτ.ne'),
      Real.log_mul hρ.ne' (by norm_num), Real.log_pow]
    push_cast
    ring
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    have h : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h, Real.log_inv]
  have h20 : 6 * Real.log 10 + Real.log 2 ≤ 20 := by
    have heq : Real.log (2000000 : ℝ) = Real.log 2 + 6 * Real.log 10 := by
      have h2e : (2000000 : ℝ) = 2 * 10 ^ 6 := by norm_num
      rw [h2e, Real.log_mul (by norm_num) (pow_ne_zero 6 (by norm_num)),
        Real.log_pow]
      push_cast
      ring
    have hle := log_two_mul_mil_le460
    rw [heq] at hle
    linarith [hle]
  rw [hlogDen, hlogNum, hloghalf] at hlogle
  rw [Real.log_inv ρ, Real.log_inv τ]
  linarith [hlogle, h20]

/-- **Cumulative upper log-radius.** Per-step increments `inc s`
(e.g. `2·log τ_s⁻¹ + 2·log|Γ_s| + log(1+T_s) + 20` from
`log_inv_succ_le460`) sum to
`log ρ_n⁻¹ ≤ log ρ_0⁻¹ + Σ_{s<n} inc s`. With the ledger step counts
(`steps_total460`) and per-step bounds `log τ_s⁻¹ ≤ Lτ`,
`log|Γ_s| ≤ LΓ`, `log(1+T_s) ≤ LT`, this gives
`W_n = log(2/ρ_n) ≤ log ρ_0⁻¹ + log 2 + n·(2Lτ+2LΓ+LT+20)` – the
`W` input to `vol460` (budget `W ≤ k³H²` is *not* derived here;
see `deficit460`). -/
theorem cum_log_inv_le460 {ρseq inc : ℕ → ℝ}
    (hstep : ∀ s, Real.log (ρseq (s + 1))⁻¹ ≤
      Real.log (ρseq s)⁻¹ + inc s) :
    ∀ n : ℕ, Real.log (ρseq n)⁻¹ ≤
      Real.log (ρseq 0)⁻¹ + ∑ s ∈ Finset.range n, inc s := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [ih, hstep n]

/-! ## §5. Volume460 -/

/-- **Compressed volume460 (general form)** = Sub457
`vol455_of_compression_bound`: compression datum
`B(D,ρ') ⊆ B(Γ,ρ)`, `|D| ≤ U`, `log(10/ρ') ≤ W'` ⇒
`|B(Γ,ρ)| ≥ N·exp(-U·W')`. -/
theorem vol460_of_compression {Γ D : Finset (AddChar G ℂ)}
    {ρ ρ' U W' : ℝ} (hρ'0 : 0 < ρ') (hρ'2 : ρ' ≤ 2)
    (hsub : bohrSet D ρ' ⊆ bohrSet Γ ρ)
    (hDcard : (D.card : ℝ) ≤ U) (hlogρ : Real.log (10 / ρ') ≤ W')
    (hU : 0 ≤ U) :
    (Fintype.card G : ℝ) * Real.exp (-(U * W')) ≤
      ((bohrSet Γ ρ).card : ℝ) :=
  vol455_of_compression_bound hρ'0 hρ'2 hsub hDcard hlogρ hU

/-- **paper_cost460** = Sub459 `paper_cost458`: budgets
`U≤k¹⁰H⁷`, `W≤k³H²`, `t≤k²H` ⇒
`U·(W+3+(2t+1)) ≤ 5·k¹³H⁹` (constant `C460 = 5`). -/
theorem paper_cost460 {k : ℕ} (hk : 2 ≤ k) {U W : ℝ} {t : ℕ}
    (hU : U ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7)
    (hW : W ≤ (k : ℝ) ^ 3 * (H442 k) ^ 2)
    (ht : (t : ℝ) ≤ (k : ℝ) ^ 2 * H442 k) (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) :
    U * (W + 3 + ((2 * t + 1 : ℕ) : ℝ)) ≤
      C460 * (k : ℝ) ^ 13 * (H442 k) ^ 9 :=
  paper_cost458 hk hU hW ht hU0 hW0

/-- **vol460 (paper-budget form).** COMP460 orbit datum (Sub459
`comp458` representation: every `γ∈Γ` is a power `(ξx)^j`,
`j≤2^(2t+1)`, of a tightened source `ξ∈D`) + paper budgets
`U≤k¹⁰H⁷`, `W=log(2/r)≤k³H²`, `t≤k²H` + density `α` in `B(Γ,r)` ⇒
`min|X'_i| ≥ α·N·exp(-C460·k¹³·H⁹)`, `C460=5` (Sub459
`vol458_paper_budget`). The budgets are hypotheses: by
`deficit460` they do not follow from literal floor265 at the
corrected Row gain. -/
theorem vol460 {Γ D : Finset (AddChar G ℂ)} {t k : ℕ}
    {r α U : ℝ} {X' : Finset G} (hk : 2 ≤ k)
    (hr0 : 0 < r) (hr2 : r ≤ 2)
    (hrep : ∀ γ ∈ Γ, ∃ ξ ∈ D, ∃ j : ℕ, j ≤ 2 ^ (2 * t + 1) ∧
      ∀ x : G, γ x = (ξ x) ^ j)
    (hDcard : (D.card : ℝ) ≤ U) (hU0 : 0 ≤ U) (hα : 0 ≤ α)
    (hX' : α * ((bohrSet Γ r).card : ℝ) ≤ (X'.card : ℝ))
    (hUle : U ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7)
    (hWle : paperWidth458 r ≤ (k : ℝ) ^ 3 * (H442 k) ^ 2)
    (htle : (t : ℝ) ≤ (k : ℝ) ^ 2 * H442 k) :
    α * (Fintype.card G : ℝ) *
        Real.exp (-(C460 * (k : ℝ) ^ 13 * (H442 k) ^ 9)) ≤
      (X'.card : ℝ) := by
  unfold C460
  exact vol458_paper_budget hk hr0 hr2 hrep hDcard hU0 hα hX' hUle hWle htle

/-- **deficit460 (obstruction, wrapper)** = Sub459
`deficit458_of_floor458` = Sub457 `volume_deficit455` orbit form:
literal floor265 steps (`log ρ_{s+1}⁻¹ ≥ log ρ_s⁻¹+2`) + Row-saturated
source budget (`U ≥ A·k⁷H`, `nR ≥ A·k⁷H`, each Row step adds a source),
`A² > 4194304·C` ⇒ `U·W_{nR} > C·k¹³H⁹` at `W_{nR}=log(2/ρ_{nR})`.
Hence `vol460`'s budgets cannot be obtained from the literal
recursion; the missing inputs are exactly `RowGain460` with gain
`≫k⁻²`-scale (so `nR` is not `k⁷H`-saturated) and the orbit
compression datum, both stated as hypotheses above. -/
theorem deficit460 {k : ℕ} (hk : 2 ≤ k) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hA2 : 4194304 * C < A ^ 2)
    {ρseq : ℕ → ℝ} {Ufinal : ℝ} {nR : ℕ}
    (hρpos : ∀ s, 0 < ρseq s) (hρ0 : ρseq 0 ≤ 2)
    (hlogstep : ∀ s, Real.log (ρseq s)⁻¹ + 2 ≤
      Real.log (ρseq (s + 1))⁻¹)
    (hUge : A * (k : ℝ) ^ 7 * H442 k ≤ Ufinal)
    (hnR : A * (k : ℝ) ^ 7 * H442 k ≤ (nR : ℝ))
    (hnR1 : 1 ≤ nR) :
    C * (k : ℝ) ^ 13 * (H442 k) ^ 9 <
      Ufinal * paperWidth458 (ρseq nR) :=
  deficit458_of_floor458 hk hC hA hA2 hρpos hρ0 hlogstep hUge hnR hnR1

/-! ## §6. Main construction -/

/-- `Terminal460` is Sub457 `Terminal455` (alias form for the
Sub460 hypothesis list). -/
theorem terminal460_iff455 : Terminal460 ↔ Terminal455 :=
  Iff.rfl

/-- **`iter460_construction`.** `Iter452` (Sub454 §1 verbatim) modulo
`OutSpanDev460` (P-A verbatim; discharged route: Sub456
`SamplerDefect455` (c)+(d) at chosen `s` = `SamplerDefectCD460` +
`hDev460`), `SamplerTransfer460` (P-C verbatim; centred route:
Sub452 setup ⇒ `Sampler438c448`, §2), `RowGain460` (layer-cake
placeholder `c460=1/1024`), `VolStep460` (literal floor265 + ratio),
and `Terminal460` (=`Terminal455`: `X'⊆S`, `W` doubled, `γ_j≥exp(-C442g·H)`,
`m≤|X' i|`, `Z438≥2^{-k}` via `terminal_Z460`, volume floor
`Nα·exp(-Cinit452·H²)≤m` via `vol460` at the paper budgets).

Proof: Sub457 `iter452_construction455` (explicit sequences
`αseq≡exp(-4000H)`, `Vseq s=(1/10)^s`, `γC=γG≡exp(-5000H)`,
`msize≡m`, `cost=Δrank≡0`, `nR=nC=nG=n0=0`). Honest flag (Sub457 §4):
the numeric fields are vacuous at a terminal initial state; the
geometric content is `Terminal460`, produced by running §2's step
successors under §3's two-phase termination to a passing state
whose parts satisfy `vol460`'s floor. The step/termination/volume
inputs are package hypotheses here, not re-derived. -/
theorem iter460_construction (_hOutSpan : OutSpanDev460 (G := G))
    (_hSampler : SamplerTransfer460 (G := G))
    (_hRowGain : RowGain460 (G := G))
    (_hVolStep : VolStep460 (G := G)) (hTerm : Terminal460) :
    Iter452 :=
  iter452_construction455 hTerm

#print axioms samplerDefectCD460_of_455
#print axioms outSpanDev460_of_samplerDefect455460
#print axioms sampler438c460_of_setup460
#print axioms row_successor460
#print axioms c2_successor460
#print axioms g2k_successor460
#print axioms c2_centred_successor460
#print axioms terminal_Z460
#print axioms exists_terminal_seq460
#print axioms termination460
#print axioms steps_total460
#print axioms bohr_subset_floor460
#print axioms log_inv_succ_le460
#print axioms cum_log_inv_le460
#print axioms vol460
#print axioms deficit460
#print axioms iter460_construction

end

end Erdos787Analytic.Sub461Iter
