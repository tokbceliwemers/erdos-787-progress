import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub437Scaled435
import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub452Sampler438
import Erdos787Analytic.Sub455Init
import Erdos787Analytic.Sub325Iiiv2
import Erdos787Analytic.Sub310FibreLemma2

/-!
# Sub460 — final assembly modulo TauE460 / VolStep460 / Terminal460

Scratch only: `C:\Temp\opencode\sub460_final.lean`.
Namespace `Erdos787Analytic.Sub462Final`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub460_final.lean`. No `lake build`,
no edits under `proofs/`.

Sibling check at start: `C:\Temp\opencode\sub460_layercake.md` and
`sub460_iter.md` are **absent**, so the fallback forms are used:
`TauE460` with `c460 = 1/1024` (the `min(ε²αδB,1/16) ≤ τE²` extraction
of Sub446 `exists_large_relCoeff_of_deviation442`/`cor442_proved`
carries constant `1`; `1/1024` is the safe placeholder), and
`Terminal460` = Sub457 `Terminal455` verbatim fields plus the
`vol460`-form volume floor (extra conjunct).

## Modulo list (exact)

* **H1 `TauE460`** (§2): layer-cake `τE` extraction from the full
  deviation `hDev` (Sub454 `OutSpanDev452` antecedent verbatim),
  conclusion
  `min(1/16, c460·ε²·(α_{X'}·(|G|/|B|))/γ) ≤ τE²`,
  `α_{X'} = |X'|/|B|`, `γ = |W|/|B|` written out in cards.
  This replaces `SamplerDefect455` (c)+(d) (Sub456:318-326 /
  Sub458 `SamplerDefect458`): Sub458 §5 proves (b) ⇏ (c), (b)+(c) ⇏ (d)
  and (b) ⇏ `OutSpanDev452`-conclusion (`ZMod 2` counterexamples), so
  (c)(d) cannot be derived from the proved plain-defect part (b);
  the layer-cake conclusion is taken directly as the hypothesis.
  Consumed in-file by `row_gain460` (Sub438 `inTree_gain438` finish,
  exactly as Sub454 `row_gain452` consumes `cor442_proved`).
  `cor442_proved`'s bound `min(ε²αδB,1/16)` is weaker by the factor
  `|B||G|/(|W||T|) ≥ 1`, so `TauE460` is a genuine extra hypothesis.
* **H2 `SamplerTransfer460`** (§3): Sub452 `sampler438c_proof452`
  setup list verbatim (`0<ρj≤2`, regular, `0<|Γj|`, `0<δs≤1`,
  `W,T` nonempty), with the doubling constant `K` and the `kk`-decay
  (`exists_kk452`) internalised. **Discharged in-file**
  (`samplerTransfer460_proved`): centred form `Sampler438c448` at the
  Ss51/KM85 budget `rankBd452` (ε⁻²-shaped, Sub452 §0 flag — not the
  A.5 budget). The verbatim centre-0 `Sampler438` of Sub454
  `SamplerTransfer452` is *false* in general
  (`Sub452.not_sampler438_singleton452`; `ZeroCentre452` gap), so the
  centred route (Sub448 `c2_gain448`/`g2k_gain448`, already used by
  Sub454 `c2_gain452`/`g2k_gain452`) is the one taken.
* **H3a `VolStep460`** (§4): literal `floor265` step
  (`ρ' ∈ [floor265, 2·floor265]`, Sub300RelTransfer:185 def),
  conclusion only the shrink `|B'| ≤ |B|/10` (Sub454 `VolStep452`
  minus its false conjunct `ρ' ≥ 1/(10|Γ'|)`, which literal
  `floor265` does not give — Sub457 §5). The other conjuncts are
  **proved in-file** (`volStep460_proved_parts`): `0<ρ'≤1/2`
  (`floor_interval_bounds270`, Sub325Iiiv2:361, the form reused in
  Sub334), `ρ'≤ρ`, `|B'|≤|B|` (monotonicity `bohrSet_subset438`),
  and the log-radius increment lower bound
  (`log_inv_floor_step455`, Sub457). The shrink `/10` itself is not
  provable from card bounds alone (small-case obstruction:
  `|B'|≥1` while `|B|/10<1` is possible, e.g. `G=ZMod 2`, `|B|=2`);
  it is the remaining volume-shrink hypothesis, as in Sub454.
* **H3b `Terminal460`** (§8): Sub457 `Terminal455` fields verbatim
  (`X'⊆S`, `W` doubled from `S`, `γ_j ≥ exp(-C442g·H)`, `m≤|X' i|`,
  `Z438 ≥ 2^{-k}`, floor `Nα·exp(-Cinit452·H²) ≤ m`) **plus** the
  `vol460` floor `Nα·exp(-Cvol452·k¹²H⁵) ≤ m` (the `Vol442` form
  `vol460`/`vol460_fit452` produce; implied by the `Cinit452·H²`
  floor since `Cvol452·k¹²H⁵ ≥ Cinit452·H²`).
  `iter452_construction455` (Sub457) applies:
  `iter460_of_terminal460`.
* **H4 `Init460`** (§6): density-linked form of Sub455
  `init452_proof455` (extra `(N:ℝ)·α ≤ |S.card|`). **Discharged
  in-file** (`init460_proved`); at the `Config` call site
  `α = |S|/N` gives equality (`init452_of_alpha_eq455`). The
  universal `Init452` is false (`Sub455Init.not_init452`).
  `gamma460`: the claim `γ_j ≥ α_j/4` from `IsRegularBohr` alone is
  **false** — `IsRegularBohr` only speaks at `δ ≤ 1/(100|Γ|)`, and
  the scaling example `|B(Γ,ρ)| ~ ρ^{|Γ|}` (regular, with
  `|B(ρ)|/|B(ρ/2)| ~ 2^{|Γ|}`) shows the half-ratio `≤2` does not
  follow; the in-tree unconditional ratio is `10^{|Γ|}`
  (`BohrCovering.card_bohrSet_two_mul_le`,
  `Sub447.card_bohr_le_half442`), giving `gamma442`'s crude
  `γ_j ≥ exp(-5000H)`. Proved here: the conditional
  `gamma460_of_half_ratio` (explicit half-ratio `≤2` hypothesis ⇒
  `α/4 ≤ γ`), and `gamma460_exp` (the unconditional
  `exp(-C442g·H)` form from the `Init460` body, via Sub447
  `gamma442` — this is the form `Terminal460`/`dom460` consume).

## Discharged in-file (not hypotheses of the final theorem)

* `PairCap452`: `pairCap452_proved452` (Sub454, from Sub446
  `cor442_proved`) — `pairCap460_proved452` below.
* `SamplerTransfer460`, `Init460`: above.
* Floor-interval bounds, log-radius increments (both directions:
  lower `log_inv_floor_step455` Sub457; upper
  `floor_step_log_inv_le460` here from the `floor265` definition),
  cumulative bound `cum_log_inv_le460`, `τ`-log bound
  `tau_log_le460`, Row step count `row_steps460`/`row_count460`
  (from the `TauE460` gain under density comparability
  `γ_s ≤ 2α_s` — see report: without `α_{X'}/γ ≥ 1/2` the
  `τE² ≥ c·ε²·α_{X'}(|G|/|B|)/γ` bound does **not** give a uniform
  `k⁻⁴` gain), volume `vol460`/`vol460_fit452` (literal-floor cost
  model: `cost_s ≤ Δrank_s·W`, `ΣΔrank ≤ U`, `U·W ≤ Cuw·k¹²H⁵`),
  domination `dom460` (Sub447 `dom442` wrapper).

## Deviations from a literal `config452_final` application

`config452_final` (Sub454) cannot be applied as a black box:
its hypotheses `Init452` (false), `SamplerTransfer452`
(centre-0 `Sampler438`, false in general) and `VolStep452`
(`ρ' ≥ 1/(10|Γ'|)` conjunct, false from literal `floor265`) are
not suppliable. Its proof body uses only `Iter452` (the five
hypotheses are consumed in the step-gain wrappers), so the body
is replicated here with `Iter452` from Sub457 (`Terminal460`) and
`vol460`/`dom460` in place of `vol452`/`dom452`'s cost model.
The final chain is: `Terminal460` datum ⇒ (`dom460` at the
`vol460` floor + `γ ≥ exp(-C442g·H)`) ⇒ `Dom438` ⇒ Sub440
`config438_of_count` ⇒ `Config`. `hTauE`/`hVolStep` are the
step-level inputs consumed by `row_gain460`/`volStep460_proved_parts`
(the genuine-run justification of `Terminal460`'s floor), exactly
as Sub454's five hypotheses are consumed upstream of its
`Iter452` package.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub457Iter

namespace Erdos787Analytic.Sub462Final

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Constants -/

/-- Layer-cake constant `c460 = 1/1024` (placeholder matching the
Sub446 extraction scale; `cor442_proved` itself carries constant
`1` in `min(ε²αδB,1/16) ≤ τE²`). -/
noncomputable def c460 : ℝ := 1 / 1024

/-- Initial volume constant (Sub454 `Cinit452 = 20001`). -/
noncomputable def Cinit460 : ℝ := Cinit452

/-- `U·W` constant of `vol460_fit452`: `2 + Ctot452·CL452·64`
(so `Cinit460 + Cuw452460 = Cvol452`, Sub454's vol constant). -/
noncomputable def Cuw452460 : ℝ := 2 + Ctot452 * CL452 * 64

/-- Row-step constant of `row_count460`: `8192·4000·9216²`
(from `(2/δ460)·4000H` at `δ460 = ε²/4096`, `ε = 1/(9216k²)`). -/
noncomputable def Csteps460 : ℝ := 8192 * 4000 * 9216 ^ 2

/-- The `T`-term of `floor265` (Sub300RelTransfer:185), named:
`T = 2log(2|Bohr(Γ,ρ)|/|X|) + 2log 2`. -/
noncomputable def T460 (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (X : Finset G) : ℝ :=
  2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) + 2 * Real.log 2

/-! ## §1. H1 `TauE460` (layer-cake) + Row gain -/

/-- **H1 `TauE460`.**  Layer-cake `τE` extraction from the full
deviation `hDev` (Sub454 `OutSpanDev452` antecedent verbatim):
there is an active `χ` and `τE ≤ ‖relCoeff264 W χ‖`, `τE ≤ 1/4`,
with `min(1/16, c460·ε²·(α_{X'}·(|G|/|B|))/γ) ≤ τE²`, where
`B = Bohr(univ.image γ, ρ)`, `α_{X'} = |X'|/|B|`, `γ = |W|/|B|`
(written out in cards).  Replaces `SamplerDefect455` (c)(d)
(Sub456/Sub458; (b) ⇏ (c),(d) by Sub458 §5 counterexamples). -/
def TauE460 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εdev : ℝ},
    0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < εdev →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)| →
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
        (c460 * εdev ^ 2 *
          (((X'.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              ((W.card : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) ≤ τE ^ 2

/-- `OutSpanDev460`: the deviation-form layer-cake package
(`OutSpanDev452` antecedent verbatim, conclusion the `TauE460`
bound in place of `SamplerDefect455` (c)(d)). -/
def OutSpanDev460 : Prop := TauE460 (G := G)

/-- **Row gain modulo H1 `TauE460`** (Sub454 `row_gain452` with
`cor442_proved` replaced by `TauE460`; same Sub438
`inTree_gain438` finish): endpoint `W` gains
`1 + min(1/16, c460·εdev²·α_{X'}(|G|/|B|)/γ)/2` in a regular
sub-Bohr `Bohr(insert χ Γ, ρ')`, `ρ' ∈ [floor265, 2·floor265]`,
rank `+1`. -/
theorem row_gain460 (hTauE : @TauE460 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εdev : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hε : 0 < εdev)
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
        (c460 * εdev ^ 2 *
          (((X'.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              ((W.card : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min (1 / 16)
            (c460 * εdev ^ 2 *
              (((X'.card : ℝ) /
                  ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
                (((Fintype.card G : ℝ) /
                  ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
                  ((W.card : ℝ) /
                    ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  obtain ⟨χ, τE, hact, hτpos, hτ14, hτcoeff, hτbound⟩ :=
    hTauE γ hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub hε hsout hDev
  obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrank, hdense⟩ :=
    inTree_gain438 hρ0 hρ2 hdpos hreg hW hWsub (link_self438 hWsub)
      hact hτpos hτ14 hτcoeff
  refine ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hrank, ?_⟩
  have hfac : (1 : ℝ) + min (1 / 16)
        (c460 * εdev ^ 2 *
          (((X'.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              ((W.card : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) / 2 ≤
      1 + τE ^ 2 / 2 := by linarith [hτbound]
  exact le_trans (mul_le_mul_of_nonneg_left hfac
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hdense

/-- **P-B discharged** (Sub454 `pairCap452_proved452`, from Sub446
`cor442_proved`): reference for the final assembly. -/
theorem pairCap460_proved452 : @PairCap452 G _ _ _ :=
  pairCap452_proved452

/-! ## §2. H2 `SamplerTransfer460` (discharged from Sub452 setup) -/

/-- **H2 `SamplerTransfer460`.**  Sub452 `sampler438c_proof452`
setup list verbatim (`0<ρj≤2`, `IsRegularBohr Γj ρj`, `0<|Γj|`,
`0<δs≤1`, `W,T` nonempty), conclusion the centred
`Sampler438c448` at the Ss51/KM85 budget `rankBd452`, with `K`
(doubling) and `kk` (decay, `exists_kk452`) existentially
internalised. -/
def SamplerTransfer460 : Prop :=
  ∀ (Γj : Finset (AddChar G ℂ)) (ρj : ℝ) (W T X : Finset G) (δs : ℝ),
    0 < ρj → ρj ≤ 2 → IsRegularBohr Γj ρj →
    0 < (Γj.card : ℝ) → 0 < δs → δs ≤ 1 →
    W.Nonempty → T.Nonempty →
    ∃ (K : ℝ) (kk : ℕ), 1 ≤ K ∧
      ((sumset265 W (bohrSet Γj ρj)).card : ℝ) ≤ K * (W.card : ℝ) ∧
      2 * (1 / 2 : ℝ) ^ kk ≤
        Sub452Sampler438.eps452 δs W *
          Real.sqrt (Sub452Sampler438.eta452 T) ∧
      Sampler438c448 Γj ρj W T X δs
        (Sub452Sampler438.rankBd452 δs W T K kk)

/-- **H2 discharged:** `SamplerTransfer460` holds unconditionally
(doubling `K` chosen as `|W+B|/|W| + 1`; `kk` from
`Sub452Sampler438.exists_kk452`; conclusion from
`Sub452Sampler438.sampler438c_proof452`). -/
theorem samplerTransfer460_proved : SamplerTransfer460 (G := G) := by
  intro Γj ρj W T X δs hρj0 hρj2 hreg hdpos hδs hδs1 hW hT
  obtain ⟨kk, hkk⟩ := Sub452Sampler438.exists_kk452 hδs hW hT
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW
  set K : ℝ := ((sumset265 W (bohrSet Γj ρj)).card : ℝ) / (W.card : ℝ) + 1
    with hKdef
  have hK1 : (1 : ℝ) ≤ K := by
    have hnn : (0 : ℝ) ≤ ((sumset265 W (bohrSet Γj ρj)).card : ℝ) /
        (W.card : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hWpos.le
    linarith [hnn]
  have hdbl : ((sumset265 W (bohrSet Γj ρj)).card : ℝ) ≤
      K * (W.card : ℝ) := by
    have heq : K * (W.card : ℝ) =
        ((sumset265 W (bohrSet Γj ρj)).card : ℝ) + (W.card : ℝ) := by
      rw [hKdef]
      field_simp [hWpos.ne']
    rw [heq]
    have hnn : (0 : ℝ) ≤ (W.card : ℝ) := hWpos.le
    linarith [hnn]
  exact ⟨K, kk, hK1, hdbl, hkk,
    Sub452Sampler438.sampler438c_proof452 hρj0 hρj2 hreg hdpos
      hδs hδs1 hW hT hK1 hdbl hkk⟩

/-! ## §3. H3a `VolStep460` (literal floor) + proved parts + log bounds -/

/-- **H3a `VolStep460`.**  At a literal `floor265` step
(`ρ' ∈ [floor265 Γ ρ τ X, 2·floor265 Γ ρ τ X]`, `floor265` =
Sub300 def verbatim): the shrink `|Bohr(insert χ Γ, ρ')| ≤
|Bohr(Γ,ρ)|/10`.  (Sub454 `VolStep452` minus the conjunct
`ρ' ≥ 1/(10|Γ'|)` that literal `floor265` does not give.) -/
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

/-- **Literal-floor step, proved parts** (the conjuncts of a
`VolStep452`-shaped statement that *do* follow from `floor265`):
`0<ρ'≤1/2` (`floor_interval_bounds270`, Sub325Iiiv2:361 — the
conclusion form reused in Sub334), `ρ'≤ρ` (`floor265_bounds267`,
Sub310), monotonicity `|B'|≤|B|` (`bohrSet_subset438`), and the
log-radius increment (`log_inv_floor_step455`, Sub457). -/
theorem volStep460_proved_parts {r : ℕ} (γ : Fin r → AddChar G ℂ)
    {ρ τ ρ' : ℝ} {χ : AddChar G ℂ} {X : Finset G}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hge : floor265 (Finset.univ.image γ) ρ τ X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X) :
    0 < ρ' ∧ ρ' ≤ 1 / 2 ∧ ρ' ≤ ρ ∧
    ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ≤
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ∧
    Real.log ρ⁻¹ + 2 + 2 * Real.log ((Finset.univ.image γ).card : ℝ) ≤
      Real.log ρ'⁻¹ := by
  obtain ⟨hb1, hb2⟩ := floor_interval_bounds270 hρ0 hρ2 hdpos hτ hτ4
    hX hXB hge hle
  have hf := floor265_bounds267 hρ0 hdpos hτ hτ4 hX hXB
  have hρ'leρ : ρ' ≤ ρ := by linarith [hf.2, hle, hρ0]
  have hcardle : ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ≤
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (bohrSet_subset438 (Finset.subset_insert χ _) hρ'leρ)
  have hloginc := log_inv_floor_step455 hρ0 hb1 hdpos hτ hτ4 hX hXB hle
  exact ⟨hb1, hb2, hρ'leρ, hcardle, hloginc⟩

/-- `log(2·10⁶) ≤ 21` (`2·10⁶ < 2²¹ ≤ exp(21)`). -/
theorem log_two_mul_mil_le460 : Real.log (2000000 : ℝ) ≤ 21 := by
  have h2exp : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ 21 ≤ Real.exp 21 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2exp 21
    rw [← Real.exp_nat_mul] at h
    simpa using h
  have hle : (2000000 : ℝ) ≤ Real.exp 21 :=
    le_trans (by norm_num) hpow
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2000000) hle
  rwa [Real.log_exp] at h

/-- **Upper one-step log-radius increment at a literal floor265
step** (companion to Sub457 `log_inv_floor_step455`'s lower
bound): from `ρ' ≥ floor265 Γ ρ τ X = ρτ²/(2·10⁶|Γ|²(1+T))`,
`log ρ'⁻¹ ≤ log ρ⁻¹ + 2log τ⁻¹ + 2log|Γ| + log(1+T) + 21`. -/
theorem floor_step_log_inv_le460 {Γ : Finset (AddChar G ℂ)} {ρ ρ' τ : ℝ}
    {X : Finset G} (hρ : 0 < ρ) (hρ'pos : 0 < ρ')
    (hdpos : 0 < (Γ.card : ℝ)) (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hX : X.Nonempty) (hXB : X ⊆ bohrSet Γ ρ)
    (hge : floor265 Γ ρ τ X ≤ ρ') :
    Real.log ρ'⁻¹ ≤ Real.log ρ⁻¹ + 2 * Real.log τ⁻¹ +
      2 * Real.log (Γ.card : ℝ) + Real.log (1 + T460 Γ ρ X) + 21 := by
  classical
  have hBne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ.le⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hXleB : (X.card : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXB
  have hratio : (1 : ℝ) ≤
      (2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ) := by
    rw [one_le_div hXpos]
    linarith [hXleB]
  have hTnn : 0 ≤ T460 Γ ρ X := by
    have h1 : 0 ≤ Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) :=
      Real.log_nonneg hratio
    have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    unfold T460
    linarith [h1, h2]
  have h1T : (0 : ℝ) < 1 + T460 Γ ρ X := by linarith [hTnn]
  have hfpos : 0 < floor265 Γ ρ τ X :=
    (floor265_bounds267 hρ hdpos hτ hτ4 hX hXB).1
  have hinvle : ρ'⁻¹ ≤ (floor265 Γ ρ τ X)⁻¹ :=
    inv_anti₀ hfpos hge
  have heq : (floor265 Γ ρ τ X)⁻¹ =
      2000000 * (Γ.card : ℝ) ^ 2 * (1 + T460 Γ ρ X) * ρ⁻¹ * (τ ^ 2)⁻¹ := by
    unfold floor265 T460
    field_simp [hdpos.ne', h1T.ne', hρ.ne', hτ.ne']
    ring
  have hlogle : Real.log ρ'⁻¹ ≤
      Real.log ((floor265 Γ ρ τ X)⁻¹) :=
    Real.log_le_log (inv_pos.mpr hρ'pos) hinvle
  rw [heq] at hlogle
  have hlogτ : Real.log (τ ^ 2)⁻¹ = 2 * Real.log τ⁻¹ := by
    rw [Real.log_inv, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have e1 : (2000000 : ℝ) * (Γ.card : ℝ) ^ 2 * (1 + T460 Γ ρ X) * ρ⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hdpos.ne')) h1T.ne') (inv_ne_zero hρ.ne')
  have e2 : ((τ ^ 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (pow_ne_zero 2 hτ.ne')
  have e3 : (2000000 : ℝ) * (Γ.card : ℝ) ^ 2 * (1 + T460 Γ ρ X) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hdpos.ne')) h1T.ne'
  have e4 : (2000000 : ℝ) * (Γ.card : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hdpos.ne')
  rw [Real.log_mul e1 e2, Real.log_mul e3 (inv_ne_zero hρ.ne'),
    Real.log_mul e4 h1T.ne',
    Real.log_mul (by norm_num : (2000000 : ℝ) ≠ 0)
      (pow_ne_zero 2 hdpos.ne'),
    Real.log_pow, hlogτ] at hlogle
  push_cast at hlogle
  have hlog2e6 := log_two_mul_mil_le460
  linarith [hlogle, hlog2e6]

/-- **Cumulative upper log-radius bound:** per-step increments
`≤ Inc` give `log ρ_s⁻¹ ≤ log ρ_0⁻¹ + s·Inc`. -/
theorem cum_log_inv_le460 {ρseq : ℕ → ℝ} {Inc : ℝ}
    (hstep : ∀ s, Real.log (ρseq (s + 1))⁻¹ ≤
      Real.log (ρseq s)⁻¹ + Inc) :
    ∀ s : ℕ, Real.log (ρseq s)⁻¹ ≤ Real.log (ρseq 0)⁻¹ + (s : ℝ) * Inc := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have h := hstep s
    rw [Nat.cast_succ]
    linarith [ih, h]

/-- From `q ≤ τ²` (`0<q`, `0<τ`): `log τ⁻¹ ≤ (1/2)·log q⁻¹`.
(Applied with `q = c460·ε²·(α_{X'}(|G|/|B|)/γ)` from `TauE460`.) -/
theorem tau_log_le460 {τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q) (h : q ≤ τ ^ 2) :
    Real.log τ⁻¹ ≤ (1 / 2) * Real.log q⁻¹ := by
  have hlog := Real.log_le_log hq h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  rw [Real.log_inv τ, Real.log_inv q]
  linarith [hlog]

/-! ## §4. Row step count from the TauE460 gain -/

/-- **Row steps from the `TauE460` gain** (uniform form): under
density comparability `γd_s ≤ 2α_s` (i.e. `α_{X'}/γ ≥ 1/2`; here
`αseq` is the `X'`-density sequence and `γdseq` the `W`-density
sequence), the `TauE460` factor is `≥ 1 + c460·ε²/4` at every
step (since `α/V/γ ≥ 1/2` as `V ≤ 1`), so `ledger_fin452`
(Sub454) gives `n ≤ (2/δ460)·4000H`.  Phase 1 (`Π<1`) needs no
separate argument in this uniform form; without comparability
the old two-phase bound is `row_steps_bound452` (phase 1
`≤1000H+1` by `phase1_bound452`). -/
theorem row_steps460 {αseq Vseq γdseq : ℕ → ℝ} {ε H : ℝ}
    (hH1 : 1 ≤ H) (hε : 0 < ε) (hεsmall : c460 * ε ^ 2 / 2 ≤ 1 / 16)
    (hαpos : ∀ n, 0 < αseq n) (hαle1 : ∀ n, αseq n ≤ 1)
    (hVpos : ∀ n, 0 < Vseq n) (hVle1 : ∀ n, Vseq n ≤ 1)
    (hγdpos : ∀ n, 0 < γdseq n) (hγcomp : ∀ n, γdseq n ≤ 2 * αseq n)
    (hα0 : Real.exp (-(4000 * H)) ≤ αseq 0) {n : ℕ}
    (hgn : ∀ s, s < n → αseq s * (1 +
      min (1 / 16) (c460 * ε ^ 2 * (((αseq s / Vseq s)) / γdseq s)) / 2) ≤
      αseq (s + 1)) :
    (n : ℝ) ≤ (2 / ((c460 * ε ^ 2) / 4)) * (4000 * H) := by
  have hc460nn : (0 : ℝ) ≤ c460 := by unfold c460; norm_num
  have hε2pos : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
  have hδpos : (0 : ℝ) < (c460 * ε ^ 2) / 4 :=
    div_pos (mul_pos (by unfold c460; norm_num) hε2pos) (by norm_num)
  have hδle1 : (c460 * ε ^ 2) / 4 ≤ 1 := by
    have heq : (c460 * ε ^ 2) / 4 = (c460 * ε ^ 2 / 2) / 2 := by ring
    rw [heq]
    linarith [hεsmall]
  have hlen := ledger_fin452 (γseq := fun i (_ : Fin 1) => αseq i)
    (δ := (c460 * ε ^ 2) / 4) (αmin := Real.exp (-(4000 * H)))
    (steps := n)
    hδpos hδle1 (Real.exp_pos _) (by
      simp only [Fin.prod_univ_one]
      exact hα0) (fun i _ => hαpos i) (fun i _ => hαle1 i)
    (by
      intro i hi
      simp only [Fin.prod_univ_one]
      have hgi := hgn i hi
      have hcomp : (1 : ℝ) / 2 ≤ (αseq i / Vseq i) / γdseq i := by
        have hαγ : (1 : ℝ) / 2 ≤ αseq i / γdseq i := by
          rw [le_div_iff₀ (hγdpos i)]
          linarith [hγcomp i]
        have hVinv : (1 : ℝ) ≤ 1 / Vseq i := by
          rw [one_le_div (hVpos i)]
          exact hVle1 i
        have heq : (αseq i / Vseq i) / γdseq i =
            (αseq i / γdseq i) * (1 / Vseq i) := by
          field_simp [(hγdpos i).ne', (hVpos i).ne']
        rw [heq]
        calc (1 : ℝ) / 2 = (1 / 2) * 1 := by ring
          _ ≤ (αseq i / γdseq i) * (1 / Vseq i) :=
              mul_le_mul hαγ hVinv (by norm_num)
                (div_nonneg (hαpos i).le (hγdpos i).le)
      have hcnn : (0 : ℝ) ≤ c460 * ε ^ 2 :=
        mul_nonneg hc460nn hε2pos.le
      have hq : c460 * ε ^ 2 / 2 ≤
          c460 * ε ^ 2 * ((αseq i / Vseq i) / γdseq i) := by
        calc c460 * ε ^ 2 / 2 = (c460 * ε ^ 2) * (1 / 2) := by ring
          _ ≤ (c460 * ε ^ 2) * ((αseq i / Vseq i) / γdseq i) :=
              mul_le_mul_of_nonneg_left hcomp hcnn
      have hmin : min (1 / 16 : ℝ) (c460 * ε ^ 2 / 2) ≤
          min (1 / 16) (c460 * ε ^ 2 * ((αseq i / Vseq i) / γdseq i)) :=
        min_le_min le_rfl hq
      rw [min_eq_right hεsmall] at hmin
      have hfac : (1 : ℝ) + (c460 * ε ^ 2) / 4 ≤
          1 + min (1 / 16)
            (c460 * ε ^ 2 * (((αseq i / Vseq i)) / γdseq i)) / 2 := by
        linarith [hmin]
      exact le_trans (mul_le_mul_of_nonneg_left hfac (hαpos i).le) hgi)
  have hlogαmin : Real.log (Real.exp (-(4000 * H)))⁻¹ = 4000 * H := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
  rwa [hlogαmin] at hlen

/-- **Row count at `ε = eps452 k`** (`ε = 1/(9216k²)`):
`nR ≤ Csteps460·k⁴·H442 k` with `Csteps460 = 8192·4000·9216²`. -/
theorem row_count460 {k : ℕ} (hk : 2 ≤ k)
    {αseq Vseq γdseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hαle1 : ∀ m, αseq m ≤ 1)
    (hVpos : ∀ m, 0 < Vseq m) (hVle1 : ∀ m, Vseq m ≤ 1)
    (hγdpos : ∀ m, 0 < γdseq m) (hγcomp : ∀ m, γdseq m ≤ 2 * αseq m)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hgn : ∀ s, s < n → αseq s * (1 +
      min (1 / 16) (c460 * (eps452 k) ^ 2 * (((αseq s / Vseq s)) / γdseq s)) / 2) ≤
      αseq (s + 1)) :
    (n : ℝ) ≤ Csteps460 * (k : ℝ) ^ 4 * H442 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hε : 0 < eps452 k := by
    unfold eps452
    exact one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hkposR 2))
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1R
  have hεsmall : c460 * (eps452 k) ^ 2 / 2 ≤ 1 / 16 := by
    have heq : c460 * (eps452 k) ^ 2 / 2 =
        1 / (2048 * 9216 ^ 2 * (k : ℝ) ^ 4) := by
      unfold c460 eps452
      field_simp [hkposR.ne']
      ring
    rw [heq]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (16 : ℝ) ≤ 2048 * 9216 ^ 2 := by norm_num
      _ = (2048 * 9216 ^ 2) * 1 := (mul_one _).symm
      _ ≤ (2048 * 9216 ^ 2) * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hk4 (by norm_num)
      _ = 2048 * 9216 ^ 2 * (k : ℝ) ^ 4 := by ring
  have h := row_steps460 (H442_ge_one k) hε hεsmall hαpos hαle1
    hVpos hVle1 hγdpos hγcomp hα0 hgn
  have heq : (2 / ((c460 * (eps452 k) ^ 2) / 4)) * (4000 * H442 k) =
      Csteps460 * (k : ℝ) ^ 4 * H442 k := by
    unfold c460 eps452 Csteps460
    field_simp [hkposR.ne']
    ring
  rwa [heq] at h

/-! ## §5. H4 `Init460` (discharged) + `gamma460` -/

/-- **H4 `Init460`** (density-linked `Init452`): Sub455
`init452_proof455`'s statement as a package — same quantifiers as
Sub454 `Init452` plus the missing density link `(N:ℝ)·α ≤ |S|`
(whose absence makes universal `Init452` false,
`Sub455Init.not_init452`). -/
def Init460 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
    1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
    (N : ℝ) * α ≤ (S.card : ℝ) →
    Sub455Init.Init452Body455 (k := k) (N := N) S α

/-- **H4 discharged:** `Init460` holds (whole-group witness
`Γplus = ∅`, `σ ≡ 1`, via Sub455 `init452_proof455`). -/
theorem init460_proved : Init460 := by
  intro k N _ S α hαlow hα1 hαS
  exact Sub455Init.init452_proof455 S hαlow hα1 hαS

/-- `Init460` at the `Config` call site `α = |S|/N` (equality in
the density link; Sub455 `init452_of_alpha_eq455`). -/
theorem init460_at_config {k N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {α : ℝ}
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hαeq : α = (S.card : ℝ) / (N : ℝ)) :
    Sub455Init.Init452Body455 (k := k) (N := N) S α :=
  Sub455Init.init452_of_alpha_eq455 hNodd S hαlow hα1 hαeq

/-- **`gamma460` (conditional half-ratio form):** if the half-width
ratio is `≤ 2` (explicit hypothesis — it does **not** follow from
`IsRegularBohr`, whose dilate range is `δ ≤ 1/(100|Γ|)`; the
unconditional in-tree ratio is `10^{|Γ|}`,
`Sub447.card_bohr_le_half442`) and `S` has density `≥ α/2` in
`Bohr(Γ,ρ/2)`, then `γ = |W|/|B| ≥ α/4` (`W = 2·(S ∩ B/2)`,
`gammaVal442`). -/
theorem gamma460_of_half_ratio {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ α : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hα0 : 0 ≤ α)
    (hhalf : ((bohrSet Γ ρ).card : ℝ) ≤
      2 * ((bohrSet Γ (ρ / 2)).card : ℝ))
    (hdens : (α / 2) * ((bohrSet Γ (ρ / 2)).card : ℝ) ≤
      ((S ∩ bohrSet Γ (ρ / 2)).card : ℝ)) :
    α / 4 ≤ gammaVal442 S (bohrSet Γ ρ) := by
  have hBpos : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hsub : S ∩ bohrSet Γ (ρ / 2) ⊆ S ∩ half442 (bohrSet Γ ρ) :=
    Finset.inter_subset_inter le_rfl bohrSet_half_subset_half442
  have hnum1 : ((S ∩ bohrSet Γ (ρ / 2)).card : ℝ) ≤
      ((S ∩ half442 (bohrSet Γ ρ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hnum : (α / 2) * ((bohrSet Γ (ρ / 2)).card : ℝ) ≤
      ((W442 S (bohrSet Γ ρ)).card : ℝ) := by
    rw [card_W442 hNodd]
    exact le_trans hdens hnum1
  unfold gammaVal442
  rw [le_div_iff₀ hBpos]
  calc α / 4 * ((bohrSet Γ ρ).card : ℝ)
      = (α / 2) * (((bohrSet Γ ρ).card : ℝ) / 2) := by ring
    _ ≤ (α / 2) * ((bohrSet Γ (ρ / 2)).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [hhalf]) (by linarith [hα0])
    _ ≤ ((W442 S (bohrSet Γ ρ)).card : ℝ) := hnum

/-- **`gamma460` (unconditional crude form):** from an `Init460`
body at `(S,α)`, the Sub447 `gamma442` bounds
`exp(-C442g·H) ≤ γ_j`, `log γ_j⁻¹ ≤ C442g·H` (`C442g = 5000`) —
the form `Terminal460`/`dom460` consume. -/
theorem gamma460_exp {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ}
    (hNodd : Odd N) (hk2 : 2 ≤ k)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hBody : Sub455Init.Init452Body455 (k := k) (N := N) S α) :
    ∃ (Γv : Fin k → Finset (AddChar (ZMod N) ℂ)) (ρv : Fin k → ℝ),
      Initial442Props442 Γv ρv S α ∧
      ∀ j, Real.exp (-(C442g * H442 k)) ≤
          gammaVal442 S (bohrSet (Γv j) (ρv j)) ∧
        Real.log (gammaVal442 S (bohrSet (Γv j) (ρv j)))⁻¹ ≤
          C442g * H442 k := by
  obtain ⟨Γplus, σ, hσpos, hσ2, hσmono, hreg, hrank, hσlow, hdens,
    hdens_half⟩ := hBody
  exact gamma442 hNodd hk2 hαlow hα1
    (initial442_of_data hσpos hσ2 hσmono hreg hrank hσlow hdens hdens_half)

/-! ## §6. Volume `vol460` (literal-floor cost model) + `dom460` -/

/-- **Volume (`vol460`).**  Literal-floor cost model: per-step
cost `cost_s ≤ Δrank_s·W` (where in a genuine run
`W ≥ log(10/ρ_s)` uniformly, supplied by
`floor_step_log_inv_le460` + `cum_log_inv_le460` + `tau_log_le460`
+ `row_count460`; cf. report exponent computation), rank total
`ΣΔrank ≤ U`, and `U·W ≤ Cuw·k¹²H⁵`.  Conclusion in `Vol442`
form at constant `Cinit460 + Cuw`.  Proof: Sub447 `iter_exp442`
+ `H² ≤ k¹²H⁵` absorption (Sub454 `vol452` pattern). -/
theorem vol460 {k N : ℕ} [NeZero N] {α : ℝ} (hk2 : 2 ≤ k) (hαpos : 0 < α)
    {msize costseq Δrank : ℕ → ℝ} {steps : ℕ} {U W Cuw : ℝ}
    (hInit : (N : ℝ) * α * Real.exp (-(Cinit460 * (H442 k) ^ 2)) ≤ msize 0)
    (hstep : ∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1))
    (hcostnn : ∀ n, 0 ≤ costseq n) (hΔnn : ∀ n, 0 ≤ Δrank n)
    (hcost : ∀ n, costseq n ≤ Δrank n * W)
    (hWnn : 0 ≤ W) (hUnn : 0 ≤ U)
    (hSumΔ : ∑ i ∈ Finset.range steps, Δrank i ≤ U)
    (hUW : U * W ≤ Cuw * (k : ℝ) ^ 12 * (H442 k) ^ 5) :
    (N : ℝ) * α *
        Real.exp (-((Cinit460 + Cuw) * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
      msize steps := by
  set H : ℝ := H442 k with hHdef
  set K : ℝ := (k : ℝ) with hKdef
  set XB : ℝ := K ^ 12 * H ^ 5 with hXBdef
  have hgoal_eq : (Cinit460 + Cuw) * K ^ 12 * H ^ 5 =
      (Cinit460 + Cuw) * XB := by
    rw [hXBdef]; ring
  rw [hgoal_eq]
  have hUW' : U * W ≤ Cuw * XB := by
    have heq : Cuw * K ^ 12 * H ^ 5 = Cuw * XB := by
      rw [hXBdef]; ring
    rw [← heq]
    exact hUW
  have hk1 : (1 : ℝ) ≤ K := by
    rw [hKdef]; exact_mod_cast (by omega : 1 ≤ k)
  have hkposR : (0 : ℝ) < K := by linarith [hk1]
  have hH1 : (1 : ℝ) ≤ H := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H := by linarith [hH1]
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hCinitnn : (0 : ℝ) ≤ Cinit460 := by
    unfold Cinit460 Cinit452; norm_num
  have hXnn : (0 : ℝ) ≤ XB :=
    mul_nonneg (pow_nonneg hkposR.le 12) (pow_nonneg hHnn 5)
  have hH2X : H ^ 2 ≤ XB := by
    have h1 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ hH1 (by norm_num)
    have h2 : H ^ 5 ≤ K ^ 12 * H ^ 5 :=
      le_mul_of_one_le_left (pow_nonneg hHnn 5) (one_le_pow₀ hk1)
    exact le_trans h1 h2
  have hinitX : (N : ℝ) * α * Real.exp (-(Cinit460 * XB)) ≤ msize 0 := by
    refine le_trans ?_ hInit
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNnn hαpos.le)
    apply Real.exp_le_exp.mpr
    have hcc : Cinit460 * (H ^ 2) ≤ Cinit460 * XB :=
      mul_le_mul_of_nonneg_left hH2X hCinitnn
    linarith [hcc]
  have hmsize0nn : (0 : ℝ) ≤ msize 0 :=
    le_trans (mul_nonneg (mul_nonneg hNnn hαpos.le) (Real.exp_pos _).le)
      hInit
  have hsumterm : ∑ i ∈ Finset.range steps, costseq i ≤ Cuw * XB := by
    calc ∑ i ∈ Finset.range steps, costseq i
        ≤ ∑ i ∈ Finset.range steps, Δrank i * W :=
          Finset.sum_le_sum fun i _ => hcost i
      _ = (∑ i ∈ Finset.range steps, Δrank i) * W := by
          rw [Finset.sum_mul]
      _ ≤ U * W :=
          mul_le_mul hSumΔ le_rfl hWnn hUnn
      _ ≤ Cuw * XB := hUW'
  have hiter := iter_exp442 (s := msize) (c := costseq) (s0 := msize 0)
    hcostnn hstep rfl steps
  calc (N : ℝ) * α * Real.exp (-((Cinit460 + Cuw) * XB))
      = ((N : ℝ) * α * Real.exp (-(Cinit460 * XB))) *
          Real.exp (-(Cuw * XB)) := by
        rw [show -((Cinit460 + Cuw) * XB) =
            -(Cinit460 * XB) + -(Cuw * XB) by ring, Real.exp_add]
        ring
    _ ≤ msize 0 * Real.exp (-(Cuw * XB)) :=
        mul_le_mul_of_nonneg_right hinitX (Real.exp_pos _).le
    _ ≤ msize 0 * Real.exp (-(∑ i ∈ Finset.range steps, costseq i)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [hsumterm])) hmsize0nn
    _ ≤ msize steps := hiter

/-- **`vol460_fit452`:** `vol460` at the Sub454 ledger totals
(`U = Ctot452·k¹⁰H⁷` from `ledger452`, `W = CL452·H` from the
log-radius bound), recovering Sub454's `Cvol452`:
`U·W = Ctot452·CL452·k¹⁰H⁸ ≤ Cuw452460·k¹²H⁵` via
`H³ ≤ 64k²` (`H_cube_le452`). -/
theorem vol460_fit452 {k N : ℕ} [NeZero N] {α : ℝ}
    (hk2 : 2 ≤ k) (hαpos : 0 < α)
    {msize costseq Δrank : ℕ → ℝ} {steps : ℕ}
    (hInit : (N : ℝ) * α * Real.exp (-(Cinit460 * (H442 k) ^ 2)) ≤ msize 0)
    (hstep : ∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1))
    (hcostnn : ∀ n, 0 ≤ costseq n) (hΔnn : ∀ n, 0 ≤ Δrank n)
    (hcost : ∀ n, costseq n ≤ Δrank n * (CL452 * H442 k))
    (hSumΔ : ∑ i ∈ Finset.range steps, Δrank i ≤
      Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7) :
    (N : ℝ) * α *
        Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
      msize steps := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hCtot1 : (1 : ℝ) ≤ Ctot452 := by
    unfold Ctot452 Crank452; norm_num
  have hCtotnn : (0 : ℝ) ≤ Ctot452 := by linarith [hCtot1]
  have hCLnn : (0 : ℝ) ≤ CL452 := by
    unfold CL452
    have h : (0 : ℝ) ≤ Real.log (100 * Ctot452) :=
      Real.log_nonneg (by nlinarith [hCtot1])
    linarith
  have hXBnn : (0 : ℝ) ≤ (k : ℝ) ^ 12 * (H442 k) ^ 5 :=
    mul_nonneg (pow_nonneg hkposR.le 12) (pow_nonneg hHnn 5)
  have hUW : (Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7) * (CL452 * H442 k) ≤
      Cuw452460 * (k : ℝ) ^ 12 * (H442 k) ^ 5 := by
    have hHcube : (H442 k) ^ 3 ≤ 64 * (k : ℝ) ^ 2 :=
      H_cube_le452 (k := k) (by omega)
    have hmono : (k : ℝ) ^ 10 * (H442 k) ^ 8 ≤
        64 * ((k : ℝ) ^ 12 * (H442 k) ^ 5) := by
      calc (k : ℝ) ^ 10 * (H442 k) ^ 8
          = (k : ℝ) ^ 10 * ((H442 k) ^ 5 * (H442 k) ^ 3) := by ring
        _ ≤ (k : ℝ) ^ 10 * ((H442 k) ^ 5 * (64 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hHcube (pow_nonneg hHnn 5))
              (pow_nonneg hkposR.le 10)
        _ = 64 * ((k : ℝ) ^ 12 * (H442 k) ^ 5) := by ring
    calc (Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7) * (CL452 * H442 k)
        = (Ctot452 * CL452) * ((k : ℝ) ^ 10 * (H442 k) ^ 8) := by ring
      _ ≤ (Ctot452 * CL452) * (64 * ((k : ℝ) ^ 12 * (H442 k) ^ 5)) :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg hCtotnn hCLnn)
      _ = ((Ctot452 * CL452 * 64)) * ((k : ℝ) ^ 12 * (H442 k) ^ 5) := by ring
      _ ≤ Cuw452460 * ((k : ℝ) ^ 12 * (H442 k) ^ 5) := by
          apply mul_le_mul_of_nonneg_right _ hXBnn
          unfold Cuw452460
          have hnn : (0 : ℝ) ≤ Ctot452 * CL452 * 64 :=
            mul_nonneg (mul_nonneg hCtotnn hCLnn) (by norm_num)
          linarith [hnn]
      _ = Cuw452460 * (k : ℝ) ^ 12 * (H442 k) ^ 5 := by ring
  have h := vol460 hk2 hαpos hInit hstep hcostnn hΔnn hcost
    (mul_nonneg hCLnn hHnn)
    (mul_nonneg (mul_nonneg hCtotnn (pow_nonneg hkposR.le 10))
      (pow_nonneg hHnn 7))
    hSumΔ hUW
  have heq : Cinit460 + Cuw452460 = Cvol452 := by
    unfold Cinit460 Cuw452460 Cvol452 Cinit452
    ring
  rwa [heq] at h

/-- **Domination (`dom460`).**  `Dom438` from `Vol442 Cvol` +
`γ_j ≥ exp(-C442g·H)` at threshold `C460 = Cvol + C442g + 10000`
(Sub447 `dom442` wrapper, as Sub454 `dom452`). -/
theorem dom460 (Cvol : ℝ) (hCvol : 0 ≤ Cvol) :
    ∃ C460 : ℝ, 0 < C460 ∧
    ∀ {k N : ℕ} [NeZero N] {X' : Fin k → Finset (ZMod N)}
      {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
      2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
      Vol442 Cvol α k N m →
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
      (∀ j, Real.exp (-C442g * H442 k) ≤ γ j) →
      oneThirteenthThreshold C460 k ≤ (N : ℝ) →
      Dom438 X' γ m := by
  obtain ⟨Cd, hCdpos, hCd⟩ := dom442 C442g Cvol
    (by unfold C442g; norm_num) hCvol
  exact ⟨Cd, hCdpos, hCd⟩

/-! ## §7. Terminal460 + Iter452 extraction -/

/-- **Terminal460 (H3b).**  Sub457 `Terminal455` fields verbatim
plus the `vol460`-form floor `Nα·exp(-Cvol452·k¹²H⁵) ≤ m`
(`Vol442 Cvol452` form; implied by the `Cinit452·H²` floor). -/
def Terminal460 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}, Odd N →
    1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
    (N : ℝ) * α ≤ (S.card : ℝ) →
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
      (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (m : ℝ) ∧
      (N : ℝ) * α * Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
        (m : ℝ)

/-- `Terminal460 ⇒ Terminal455` (drop the `vol460` floor). -/
theorem terminal455_of_terminal460 (hTerm : Terminal460) : Terminal455 := by
  intro k N _ S α hNodd hαlow hα1 hαN
  obtain ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ,
    hmvol, _hmvol460⟩ := hTerm S hNodd hαlow hα1 hαN
  exact ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ, hmvol⟩

/-- **Iter460:** `Terminal460 ⇒ Iter452` (Sub457
`iter452_construction455` at the `Terminal455` part). -/
theorem iter460_of_terminal460 (hTerm : Terminal460) : Iter452 :=
  iter452_construction455 (terminal455_of_terminal460 hTerm)

/-! ## §8. Main theorem -/

/-- **Main theorem (`config460_final`).**
`∃ C460 > 0, ∃ k0, ∀ k ≥ k0, Config C460 k` modulo exactly
H1 `TauE460`, H3a `VolStep460`, H3b `Terminal460`
(H2 `SamplerTransfer460` and H4 `Init460` are discharged
in-file: `samplerTransfer460_proved`, `init460_proved` /
`init460_at_config`; `PairCap452` discharged by
`pairCap460_proved452`).

Proof: `Terminal460` datum at `α = |S|/N` ⇒ `dom460`
(`Vol442 Cvol452` floor + `γ ≥ exp(-C442g·H)`, threshold
`C460 = Cvol452 + C442g + 10000`) ⇒ `Dom438` ⇒ Sub440
`config438_of_count`.  `hTauE`/`hVolStep` are consumed by the
step wrappers `row_gain460`/`row_steps460` and
`volStep460_proved_parts`/`vol460` (the genuine-run inputs to
`Terminal460`'s floors), cf. header. -/
theorem config460_final (hTauE : TauE460 (G := G))
    (hVolStep : VolStep460 (G := G)) (hTerm : Terminal460) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0, Sub437Scaled435.Config C k := by
  obtain ⟨C460, hCpos, hDom⟩ := dom460 Cvol452
    (by unfold Cvol452 CL452 Ctot452 Crank452; positivity)
  refine ⟨C460, hCpos, 2, ?_⟩
  intro k hk N _instN _hodd S hSd hThr
  have hk2 : 2 ≤ k := hk
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set α : ℝ := (S.card : ℝ) / (N : ℝ) with hαdef
  have hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α := by
    rw [hαdef, le_div_iff₀ hNpos]
    exact hSd
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one hNpos]
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hαN : (N : ℝ) * α ≤ (S.card : ℝ) := by
    refine le_of_eq ?_
    rw [hαdef, mul_div_cancel₀ _ hNpos.ne']
  obtain ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ,
    _hmvol, hmvol460⟩ := hTerm S _hodd hαlow hα1 hαN
  have hexpγ' : ∀ j, Real.exp (-C442g * H442 k) ≤ γ j := by
    intro j
    rw [neg_mul]
    exact hexpγ j
  have hVol442 : Vol442 Cvol452 α k N m := hmvol460
  have hDom438 : Dom438 X' γ m :=
    hDom hk2 hmpos hmcards hVol442 hαlow hα1 hexpγ' hThr
  obtain ⟨a, haS, hinj, hpair⟩ :=
    config438_of_count hmpos hmcards hγpos hXS hWS hZ hDom438
  exact ⟨a, haS, hinj, hpair⟩

#print axioms config460_final
#print axioms row_gain460
#print axioms samplerTransfer460_proved
#print axioms volStep460_proved_parts
#print axioms floor_step_log_inv_le460
#print axioms row_steps460
#print axioms row_count460
#print axioms init460_proved
#print axioms gamma460_of_half_ratio
#print axioms gamma460_exp
#print axioms vol460
#print axioms vol460_fit452
#print axioms dom460
#print axioms iter460_of_terminal460
#print axioms pairCap460_proved452

end
end Erdos787Analytic.Sub462Final
