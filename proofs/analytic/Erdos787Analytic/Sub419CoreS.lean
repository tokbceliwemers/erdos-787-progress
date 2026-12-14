import Erdos787Analytic.Sub417SignedMain
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub415WeightedFourier

/-!
# Sub419 (scratch): `CoreS416` split at `M_D` — outside discharged by Sub219
# tail gain (corrected sign), inside isolated as `Inside419`

Scratch only: `C:\Temp\opencode\sub419_cores.lean`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub419_cores.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict / corrections to the assignment premises (audited in-tree)

* **`CoreS416` is already the inside term only** (Sub417SignedMain:291-315,
  copied verbatim as `CoreS419` in §1: the bound
  `-((1/4)ατ(r)#good_r) ≤ Re(errSumPart215 … (M_D∖{0}))` with
  `M_D = mainSet215 D = {ψ : ψ+ψ ∈ closure(D)}`, Sub215:922-925).
  There is no outside summand inside `CoreS416` to discharge. The honest
  split is the *total* error (Sub215 `errSum215_eq_main_add_tail215`):
  `errSum215 = errSumPart_{M_D∖{0}} + errSumPart_{outSet216 D}`
  (`cores419_split`, §3), and the pair sum is
  `Part216 + Re(outside)` (`cores419_split_pair`).
* **"Outside ≥ 0 from Sub219 tail gain" is false as stated.**
  `TailGain217` (Sub217:308-313) is `tailCS216 ≤ (1/4)ατ(r)#good_r`, and
  (Sub216 `norm_errSumPart_out216_le_cs`) `‖errSumPart_out‖ ≤ tailCS216`.
  Hence the proved outside discharge is
  `-(1/4)ατ(r)#good_r ≤ Re(outside)` (`outside419_re_ge_of_tailGain`),
  a norm bound, **not** `Re(outside) ≥ 0`: a norm bound never implies a
  sign (`norm_le_not_implies_re_nonneg419`, §2, `z=-1`).
  Sub219's outside gain is the `η219²`-smallness of `Σ_{out}B²`
  (`A219_le_of_not_mem_closure219` only for `2ψ∉closure(D)`), feeding
  Cauchy–Schwarz — not termwise positivity.
* **Indexing/scaling correction.** The inside sum is over
  `ψ ∈ M_D∖{0}` (i.e. `ψ≠0`, `2ψ∈closure(D)`), with summand
  `Ŝ(2ψ)·conj(Ê_y ψ)²`, weighted `|E_y|⁻¹`, times `N²` in the
  Mathlib normalization (`errPart215`, Sub215:613-617;
  `fourier_pair413`, Sub415). The assignment's
  `Σ_{χ∈closure(D)}|Ŝ(2χ)|·…` with factor `1/N` is the *unnormalized*
  form (`Ŝ_un=NŜ`, `Ê_un=NÊ`) and is off by a doubling in the index
  (`χ:=2ψ∈closure` gives `Ŝ(χ)`, not `Ŝ(2χ)`). The normalized inside
  absolute sum used here is
  `InsideAbs419 = N²·Σ_{ψ∈M_D∖{0}}‖Ŝ(2ψ)‖·B_{r,ψ}`,
  `B_{r,ψ}=specB215=Σ_{good}|Ê_y ψ|²/|E_y|` (§3), and
  `Re(inside) ≥ -InsideAbs419` is proved (`inside419_re_ge`).
* **Constant correction.** `(1/2)·main` does **not** imply `CoreS416`:
  the allowance is exactly `(1/4)·α·τ(r)·#good_r`, and `main0=Σα|E_y|`
  can exceed `ατ(r)#good_r` arbitrarily at this scale
  (`halfMain0_not_implies_core419`, §4). What
  `InsideAbs ≤ (1/2)·main0` does buy is proved:
  `Part216 ≥ (1/2)·main0` (`part419_ge_half_main0`). The hypothesis
  that *does* close `CoreS416` is `Inside419`
  (`InsideAbs419 ≤ (1/4)ατ(r)#good_r` at produced `D219` tuples), and
  `coreS419_of_inside419 : Inside419 kf → CoreS419 kf` is proved (§4),
  hence `WeightedAt` modulo `Inside419`.
* **D219 audit (§2).** `exists_eta_D219` (Sub219:803-813) proves:
  `0≤η≤1/2`, `DissociatedSet D`, `Spec_η⊆closure(D)` (both directions
  packaged: `‖density‖≤η` outside, `η≤‖density‖⇒∈closure`), and
  `η²≤term219(r)` for `1≤r<kf`. It **discards** from Chang:
  `D⊆Spec_η`, maximality of `D` in `Spec_η`, and the card bound
  `|D|η²≤2log(N/|S|)` (all present upstream in
  `exists_dissociated_span_largeSpectrum_card_le`,
  BernsteinChang:542-557, via `largeSpectrum_subset_span_maximal_dissociated`,
  ChangDissociated:164-175; the Sub219 proof obtains `_hDsub`,`_hcard`
  and drops them, Sub219:844). §2 recovers all three
  (`exists_eta_D219419_strengthened`) at the same `η219`.
  None of maximality/card/norm bounds gives `ReŜ(2χ)≥0` on
  `closure(D)` (norms only; §2 counterexample), and no lower bound on
  `‖Ŝ‖` holds on `closure(D)` (contrapositive only).
  The Chang card bound is vacuous for the adaptive tiny `η219`
  (`|D|≤2log(N/|S|)/η219²` blows up as `η219→0`; `η219=0` possible
  when some `#good_r=0`), unlike the `η=1/2` regime
  `|D|≲log(1/α)`; and `|closure(D)|≤2^{|D|}` is false for cyclic
  duals (multiples of one generator) and unproved in-tree — the
  dissociated bound available is `2^{|D|}≤N`
  (`two_pow_card_le_of_dissociated`, ChangDissociated:181-183),
  i.e. `|D|≤log₂N`, useless at produced scale. The closure-size
  route to `Inside419` therefore fails before constants.
* **Provable inside bound (§3).** The generic absolute bound closes
  only to `InsideAbs419 ≤ |S|·#good_r` (`insideAbs419_le_crude`:
  `‖Ŝ‖≤α` + Parseval `ΣB=#good/N`), exceeding the allowance by the
  factor `4N/τ(r)` (`crude_loss419`). Inside `M_D` Sub219 gives no
  gain (its gain is exactly outside), so `Inside419` is a genuine
  signed-cancellation hypothesis, not a consequence of Chang/Parseval.

## What is proved here

§1 verbatim `CoreS419` + `Iff.rfl` to Sub417 `CoreS416`.
§2 D219 audit + strengthened recovery + sign counterexamples.
§3 `cores419_split` (+ Re and pair-sum forms), outside discharge from
`TailGain217`, inside absolute bound, crude bound and its loss factor.
§4 `Inside419` (exact allowance form), `CoreS416` modulo `Inside419`,
`SignedMainInput257`/`WeightedAt` modulo `Inside419`, and the
`(1/2)main0`/`Part216` form with its non-implication counterexample.
`CoreS416`/`Inside419` themselves are **not** proved unconditionally.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub417SignedMain
open Erdos787Analytic.Sub263SignedMain
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub419CoreS

set_option maxRecDepth 8192

/-! ## §1. `CoreS416` verbatim (Sub417SignedMain lines 291-315) -/

/-- **Verbatim copy** of Sub417SignedMain `CoreS416` (lines 291-315):
at every produced tuple, at the Sub219 `D219` witness `D` (dissociated,
`‖Ŝ‖ ≤ α·η ≤ α/2` outside `closure(D)`, `TailGain217`), for `1 ≤ r < kf`,
`-((1/4)·α·τ(r)·#good_r) ≤ Re(errSumPart_{M_D∖{0}})`.
Note: this is the *inside* (`M_D`) term only; there is no outside
summand in its statement (see header). -/
def CoreS419 (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∀ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)),
      0 ≤ η → η ≤ 1 / 2 → DissociatedSet D →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η) →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        -((1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
            * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ))
          ≤ (errSumPart215 (X''.image f)
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) r
              ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re

/-- The verbatim copy is definitionally Sub417's `CoreS416`. -/
theorem coreS419_iff_416 (kf : ℕ) :
    CoreS419 kf ↔ Erdos787Analytic.Sub417SignedMain.CoreS416 kf :=
  Iff.rfl

/-! ## §2. D219 audit: what `exists_eta_D219` proves, what it drops, sign -/

/-- **`exists_eta_D219` restated verbatim** (Sub219ModelSq:803-813):
one adaptive tiny `η` (`η² = min_{1≤r<kf} term219(r)`, `term219` at
Sub219:740-744) and a dissociated `D` with `Spec_η ⊆ closure(D)`
(density normalization), `η ≤ 1/2`, `η² ≤ term219(r)` at every level.
No maximality, no `D ⊆ Spec_η`, no card bound is in this conclusion. -/
theorem exists_eta_D219419 {kf N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (τ₁ K : ℝ) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (hkf : 2 ≤ kf)
    (hτle : ∀ r : ℕ, Sub44Propagation.tau44 τ₁ K r ≤ (S.card : ℝ))
    (hSleN : (S.card : ℝ) ≤ (N : ℝ)) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ χ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (densityOfSubset S) χ‖ ≤ η)
      ∧ (∀ χ : AddChar (ZMod N) ℂ,
          η ≤ ‖fourierCoeff (densityOfSubset S) χ‖ →
            χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
      ∧ ∀ r : ℕ, 1 ≤ r → r < kf → η ^ 2 ≤ term219 S τ₁ K r :=
  exists_eta_D219 hNodd S hSpos τ₁ K hτ₁pos hKpos hkf hτle hSleN

/-- **Strengthened recovery**: at the *same* adaptive `η219`
(`η² = min_r term219(r)`, proof adapted verbatim from Sub219:814-855),
Chang's `D` additionally satisfies the three properties Sub219 drops:
`D ⊆ Spec_η`, maximality in `Spec_η`, and the card bound
`|D|·η² ≤ 2·log(N/|S|)`. Proof: `largeSpectrum_subset_span_maximal_dissociated`
(ChangDissociated:164) for subset/maximality/span and
`card_mul_sq_le_two_mul_log_of_dissociated` (BernsteinChang:528) for the
card bound. Audit note: the card bound gives **no** usable bound on
`|D|` when `η219` is tiny or `0` (division by `η219²`), unlike the
`η=1/2` regime; and maximality is a statement about norms
(`η ≤ ‖μ̂‖`), giving no sign information (§2 counterexamples). -/
theorem exists_eta_D219419_strengthened {kf N : ℕ} [NeZero N] (_hNodd : Odd N)
    (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (τ₁ K : ℝ) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (hkf : 2 ≤ kf)
    (hτle : ∀ r : ℕ, Sub44Propagation.tau44 τ₁ K r ≤ (S.card : ℝ))
    (hSleN : (S.card : ℝ) ≤ (N : ℝ)) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ D ⊆ Finset.univ.filter
          (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖)
      ∧ (∀ χ ∈ Finset.univ.filter
          (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
          χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
      ∧ (∀ D' : Finset (AddChar (ZMod N) ℂ),
          D' ⊆ Finset.univ.filter
            (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖) →
          DissociatedSet D' → D ⊆ D' → D' = D)
      ∧ (D.card : ℝ) * η ^ 2 ≤ 2 * Real.log ((N : ℝ) / (S.card : ℝ))
      ∧ (∀ χ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (densityOfSubset S) χ‖ ≤ η)
      ∧ (∀ χ : AddChar (ZMod N) ℂ,
          η ≤ ‖fourierCoeff (densityOfSubset S) χ‖ →
            χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
      ∧ ∀ r : ℕ, 1 ≤ r → r < kf → η ^ 2 ≤ term219 S τ₁ K r := by
  classical
  set Tset : Finset ℕ := (Finset.range kf).filter (fun r => 1 ≤ r) with hTsetdef
  have h1mem : 1 ∈ Tset :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_refl 1⟩
  have hTne : Tset.Nonempty := ⟨1, h1mem⟩
  set terms : Finset ℝ := Tset.image (term219 S τ₁ K) with htermsdef
  have htermsne : terms.Nonempty := hTne.image _
  set m : ℝ := terms.min' htermsne with hmdef
  have hmnn : 0 ≤ m := by
    have hmem : m ∈ terms := Finset.min'_mem _ _
    obtain ⟨r0, _, hr0eq⟩ := Finset.mem_image.mp hmem
    have hnn : (0 : ℝ) ≤ term219 S τ₁ K r0 := term219_nonneg219 hτ₁pos hKpos r0
    rwa [hr0eq] at hnn
  have hmle : ∀ r : ℕ, 1 ≤ r → r < kf → m ≤ term219 S τ₁ K r := by
    intro r hr1 hrk
    have hmem : term219 S τ₁ K r ∈ terms :=
      Finset.mem_image.mpr ⟨r,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, hr1⟩, rfl⟩
    exact Finset.min'_le _ _ hmem
  set η : ℝ := Real.sqrt m with hηdef
  have hηnn : 0 ≤ η := Real.sqrt_nonneg m
  have hηsq : η ^ 2 = m := Real.sq_sqrt hmnn
  have hηle : η ≤ 1 / 2 := by
    by_contra hc
    push Not at hc
    have hlt : (1 / 2 : ℝ) ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have hmle1 := hmle 1 (le_refl 1) (by omega)
    have hterm1 := term219_le219 hSpos hτ₁pos hKpos (hτle 1) hSleN (r := 1)
    nlinarith [hlt, hmle1, hterm1, hηsq]
  obtain ⟨D, hDsub, hDdis, hDmax, hspanD⟩ :=
    largeSpectrum_subset_span_maximal_dissociated (densityOfSubset S) η
  have hcard : (D.card : ℝ) * η ^ 2 ≤ 2 * Real.log ((N : ℝ) / (S.card : ℝ)) := by
    have h := card_mul_sq_le_two_mul_log_of_dissociated (Finset.card_pos.mp hSpos)
      hDdis hηnn (fun γ hγ => (Finset.mem_filter.mp (hDsub hγ)).2)
    have hcardN : Fintype.card (ZMod N) = N := ZMod.card N
    rw [hcardN] at h
    exact h
  refine ⟨η, D, hηnn, hηle, hDdis, hDsub, hspanD, hDmax, hcard, ?_, ?_, ?_⟩
  · intro χ hχ
    by_contra hc
    push Not at hc
    exact hχ (hspanD χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hc.le⟩))
  · intro χ hχle
    exact hspanD χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχle⟩)
  · intro r hr1 hrk
    rw [hηsq]
    exact hmle r hr1 hrk

/-- **D219 produced package** (Sub417 `exists_D219_tail416` restated,
= Sub219 `tailGain217_at_produced219`): single tiny-`η` dissociated `D`,
`‖Ŝ‖≤αη` and `≤α/2` outside `closure(D)`, `SumSqB217` level bound,
`TailGain217`. This is all Sub219 proves at produced tuples; in
particular no sign of `ReŜ` on `closure(D)` and no bound inside. -/
theorem exists_D219_tail419 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η)
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
      ∧ (∀ r : ℕ, 1 ≤ r → r < kf →
          (∑ ψ ∈ outSet216 D,
              (specB215 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r ψ) ^ 2)
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)
                * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2
                * ((goodPrefixes (X''.image f)
                    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                      (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) ^ 2)
              / (16 * (N : ℝ) ^ 4))
      ∧ TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D :=
  exists_D219_tail416 hprod

/-- **No sign from a norm bound** (audit of "`ReŜ(2χ)≥0` on
`closure(D)`"): `‖z‖≤1` does not imply `0≤z.re`. Hence neither the
`η219` outside bound, nor `Spec_η⊆closure(D)`, nor maximality of `D`
(all norm statements) can give `ReŜ(2χ)≥0` for `2χ∈closure(D)`;
inside `closure(D)` even a lower bound on `‖Ŝ‖` is unavailable
(the `Spec_η` implication is one-way). -/
theorem norm_le_not_implies_re_nonneg419 :
    ¬ ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.re := by
  intro h
  have h1 := h (-1 : ℂ) (by simp)
  simp at h1
  norm_num at h1

/-! ## §3. The split: total = inside + outside; outside via TailGain -/

/-- **Inside absolute sum** (normalized): the `N²`-scaled absolute
inside quantity `N²·Σ_{ψ∈M_D∖{0}}‖Ŝ(2ψ)‖·B_{r,ψ}`, where
`B_{r,ψ}=specB215 S τ₁ K r ψ = Σ_{y∈good_r}|Ê_y(ψ)|²/|E_y|`
(Sub215:372-376). This is the assignment's
`Σ_χ|Ŝ(2χ)|Σ_y|Ê_y(χ)|²/|E_y|` in Mathlib normalization
(`N²`, index `ψ∈M_D∖{0}`), cf. header scaling note. -/
noncomputable def InsideAbs419 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  (N : ℝ) ^ 2 * ∑ ψ ∈ (mainSet215 D).filter
      (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
    ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ

/-- **`cores419_split`**: total averaged error = inside (`M_D∖{0}`) +
outside (`outSet216 D`). This is Sub215
`errSum215_eq_main_add_tail215` at `M = mainSet215 D`
(`outSet216 D` is definitionally the complementary filter). -/
theorem cores419_split {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    errSum215 S τ₁ K r
      = errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
        + errSumPart215 S τ₁ K r (outSet216 D) := by
  have h := errSum215_eq_main_add_tail215 S τ₁ K r (mainSet215 D)
    (zero_mem_mainSet215 D)
  rwa [outSet216_eq]

/-- Real form of `cores419_split`. -/
theorem cores419_split_re {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    (errSum215 S τ₁ K r).re
      = (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
        + (errSumPart215 S τ₁ K r (outSet216 D)).re := by
  rw [cores419_split]
  exact Complex.add_re _ _

/-- Pair-sum form: `Σ_{good} pair_y/|E_y| = Part216 + Re(outside)`.
Via Sub215 `sum_pair_div_eq_main_add_err215` (pair sum = `main0` +
`Re(total)`), the split, and Sub417 `part216_eq_main_add_re416`
(`Part216 = main0 + Re(inside)`). This is where the outside term
actually enters `WeightedAt` — not in `CoreS416` itself. -/
theorem cores419_split_pair {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = part216 S τ₁ K r D
        + (errSumPart215 S τ₁ K r (outSet216 D)).re := by
  classical
  have h1 := sum_pair_div_eq_main_add_err215 hNodd S τ₁ K r
  have h2 := cores419_split_re S τ₁ K r D
  have hpart := part216_eq_main_add_re416 S τ₁ K r D
  linarith [h1, h2, hpart]

/-- **Outside discharge (corrected sign)**: from `TailGain217` at `D`
(Sub219-proved at `D219`), `-((1/4)ατ(r)#good_r) ≤ Re(outside)`.
Proof verbatim pattern: `‖outside‖ ≤ tailCS216` (Sub216
`norm_errSumPart_out216_le_cs`, Cauchy–Schwarz over `outSet216 D`
with `Σ_{out}|Ŝ(2ψ)|²≤α`), `tailCS216 ≤ (1/4)ατ(r)#good_r`
(`TailGain217` def, Sub217:308-313), and `-‖z‖≤z.re`.
This is **not** `Re(outside)≥0` (counterexample §2). -/
theorem outside419_re_ge_of_tailGain {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {D : Finset (AddChar (ZMod N) ℂ)}
    (hTail : TailGain217 (kf := kf) S τ₁ K D) {r : ℕ} (hr1 : 1 ≤ r) (hrkf : r < kf) :
    -((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ (errSumPart215 S τ₁ K r (outSet216 D)).re := by
  classical
  have hnorm := norm_errSumPart_out216_le_cs hNodd S τ₁ K r D
  have htail := hTail r hr1 hrkf
  have habs := Complex.abs_re_le_norm (errSumPart215 S τ₁ K r (outSet216 D))
  have h2 := neg_abs_le (errSumPart215 S τ₁ K r (outSet216 D)).re
  linarith [hnorm, htail, habs, h2]

/-- **Inside absolute bound**: `Re(inside) ≥ -InsideAbs419`.
Proof: `‖errSumPart_Φ‖ ≤ N²Σ_{ψ∈Φ}‖Ŝ(2ψ)‖·B_{r,ψ}` for any `Φ`
(Sub216 pattern at `norm_errSumPart216_le_cs`:234-243, via
`errSumPart_eq_wSpec216` + `norm_wSpec216_le`), then `-‖z‖≤z.re`.
Note `|conj(Ê)²|=|Ê|²`: the per-fibre triangle is over `y` only
(`‖W_ψ‖≤B_ψ`), already in `norm_wSpec216_le`. -/
theorem inside419_re_ge {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    -(InsideAbs419 S τ₁ K r D)
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
  classical
  have hnorm : ‖errSumPart215 S τ₁ K r
        ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))‖
      ≤ InsideAbs419 S τ₁ K r D := by
    unfold InsideAbs419
    rw [errSumPart_eq_wSpec216 S τ₁ K r
      ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))]
    have hnormN : ‖(N : ℂ) ^ 2‖ = (N : ℝ) ^ 2 := by simp
    rw [norm_mul, hnormN]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun ψ _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_wSpec216_le S τ₁ K r ψ) (norm_nonneg _)
  have habs := Complex.abs_re_le_norm (errSumPart215 S τ₁ K r
    ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)))
  have h2 := neg_abs_le (errSumPart215 S τ₁ K r
    ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
  linarith [hnorm, habs, h2]

/-- **Crude inside bound (the provable generic estimate)**:
`InsideAbs419 ≤ |S|·#good_r`, from `‖Ŝ(2ψ)‖≤α` for all `ψ`
(Sub217 `norm_fourierCoeff_ind215_le217`) and Parseval total
`Σ_ψ B_{r,ψ} = #good_r/N` (Sub216 `sum_specB216_eq`), restricted to
`M_D∖{0}`. The `Σ_{closure}B ≤ #good/N` Parseval fraction is `≤1`,
not `≤1/2`: no gain inside `M_D` is available from Parseval or from
Sub219 (whose `η²` gain is exactly *outside* `closure(D)`). -/
theorem insideAbs419_le_crude {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    InsideAbs419 S τ₁ K r D
      ≤ (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hsumB : (∑ ψ ∈ (mainSet215 D).filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0), specB215 S τ₁ K r ψ)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ) := by
    refine le_trans ?_ (le_of_eq (sum_specB216_eq hSpos hτ₁pos hKpos r))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ψ _ _ => specB215_nonneg S τ₁ K r ψ)
  have hterm : ∀ ψ ∈ (mainSet215 D).filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ
        ≤ ((S.card : ℝ) / (N : ℝ)) * specB215 S τ₁ K r ψ :=
    fun ψ _ => mul_le_mul_of_nonneg_right
      (norm_fourierCoeff_ind215_le217 S (ψ + ψ)) (specB215_nonneg S τ₁ K r ψ)
  calc InsideAbs419 S τ₁ K r D
      = (N : ℝ) ^ 2 * ∑ ψ ∈ (mainSet215 D).filter
          (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ := rfl
    _ ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ))
          * ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            specB215 S τ₁ K r ψ) := by
        have h1 : (∑ ψ ∈ (mainSet215 D).filter
              (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
              ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ)
            ≤ ((S.card : ℝ) / (N : ℝ))
              * ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
                specB215 S τ₁ K r ψ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hterm
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ))
          * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsumB hαnn) (by positivity)
    _ = (S.card : ℝ)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
        field_simp

/-- **Crude loss factor**: the crude bound `|S|·#good_r` exceeds the
`CoreS416` allowance `(1/4)ατ(r)#good_r` by exactly the factor
`4N/τ(r)` (pure algebra). At produced scale `τ(r)≤|S|≤N`, so the
factor is `≥4` — and in fact `τ(r)` is exponentially small in `kf`
relative to `N`, so the generic absolute inside bound is off by
`≫1`. This is the precise sense in which `Inside419` needs signed
cancellation inside `M_D`, not size. -/
theorem crude_loss419 {s N τ g : ℝ} (hN : (N : ℝ) ≠ 0) (hτ : τ ≠ 0) :
    ((1 / 4) * (s / N) * τ * g) * (4 * N / τ) = s * g := by
  field_simp

/-! ## §4. `Inside419`: the isolated inside hypothesis, and its consequences -/

/-- **Inside419 (exact allowance form)**: at every produced tuple, at
every `D219`-data `D` (same antecedents as `CoreS419`: tiny-`η`,
dissociated, `αη`/`α/2` outside bounds, `TailGain217`), levels
`1≤r<kf`: `InsideAbs419 ≤ (1/4)·α·τ(r)·#good_r`, i.e. in full
(normalized)
`N²·Σ_{ψ∈M_D∖{0}}‖Ŝ(2ψ)‖·Σ_{y∈good_r}|Ê_y(ψ)|²/|E_y|
  ≤ (1/4)·(|S|/N)·τ(r)·#good_r`.
This is the assignment's "`Σ_{closure}|Ŝ(2χ)|Σ_y|Ê_y|²/|E_y| ≤ main`"
with the scaling/indexing corrected (§3 header) and the constant
corrected from `(1/2)·main` to the actual allowance `(1/4)ατ#good`
(see `part419_ge_half_main0` + `halfMain0_not_implies_core419` for
what `(1/2)·main0` gives). -/
def Inside419 (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∀ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)),
      0 ≤ η → η ≤ 1 / 2 → DissociatedSet D →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η) →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        InsideAbs419 (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r D
          ≤ (1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
            * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)

/-- **Level core from an inside-absolute bound**: at a single level,
`InsideAbs419 ≤ allowance` implies the `CoreS416` inequality, via
`inside419_re_ge` (`Re ≥ -InsideAbs`). -/
theorem core_level419_of_insideAbs {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ))
    (hI : InsideAbs419 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    -((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
  classical
  have hRe := inside419_re_ge S τ₁ K r D
  linarith [hRe, hI]

/-- **`CoreS416` modulo exactly `Inside419`** (`coreS419_of_inside419`):
instantiate the level bound at the `D219` antecedents. Note no outside
hypothesis is consumed here — `CoreS419` is the inside term alone; the
outside/`TailGain217` antecedent is carried only because `Inside419`
is stated at `D219` data (and is used for the total form in §3). -/
theorem coreS419_of_inside419 {kf : ℕ} (hI : Inside419 kf) : CoreS419 kf := by
  intro N instN X Y Y0 Xp X'' d f hprod η D hηnn hηle hdis hηout hαhalf hTail
    r hr1 hrkf
  haveI := instN
  exact core_level419_of_insideAbs (X''.image f) _ _ r D
    (hI hprod η D hηnn hηle hdis hηout hαhalf hTail r hr1 hrkf)

/-- **`SignedMainInput257` at `D219` modulo `Inside419`**: at every
produced tuple, the Sub219 `D219` witness (`exists_D219_tail419`)
carries `SignedMainInput257` (Sub263 form, as in Sub417
`signedMain257_discharge416`, with `CoreS416` replaced by its proof
from `Inside419`). -/
theorem signedMain257419_of_inside419 {kf : ℕ} (hI : Inside419 kf) :
    ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)),
        0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
        ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
            ‖fourierCoeff (ind215 (X''.image f)) ψ‖
              ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η)
        ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
            ‖fourierCoeff (ind215 (X''.image f)) ψ‖
              ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
        ∧ TailGain217 (kf := kf) (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) D
        ∧ SignedMainInput257 (kf := kf) (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) D := by
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨η, D, hηnn, hηle, hdis, hηout, hαhalf, _hsumSq, hTail⟩ :=
    exists_D219_tail419 hprod
  exact ⟨η, D, hηnn, hηle, hdis, hηout, hαhalf, hTail,
    fun r hr1 hrkf => core_level419_of_insideAbs (X''.image f) _ _ r D
      (hI hprod η D hηnn hηle hdis hηout hαhalf hTail r hr1 hrkf)⟩

/-- **`WeightedAt` modulo exactly `Inside419`**: via
`coreS419_of_inside419` and Sub417 `weightedAt416_of_coreS416`. -/
theorem weightedAt419_of_inside419 {kf : ℕ} (hI : Inside419 kf) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf :=
  weightedAt416_of_coreS416
    ((coreS419_iff_416 kf).mp (coreS419_of_inside419 hI))

/-- **What `(1/2)·main0` actually buys**: if
`InsideAbs419 ≤ (1/2)·main0` (`main0 = Σα|E_y|`), then
`Part216 ≥ (1/2)·main0`. Since `main0 ≥ ατ(r)#good_r`
(Sub216 `alpha_tau_card_le_main0216`, `1≤r`), this gives the
`(1/2)ατ#good` Part-scale — sufficient for the `(3/8)` `PartLower257`
route to `WeightedAt`, but strictly weaker than `CoreS416`'s
`-(1/4)ατ#good` bound on `Re(inside)` (next lemma). -/
theorem part419_ge_half_main0 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ))
    (hI : InsideAbs419 S τ₁ K r D
      ≤ (1 / 2) * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) :
    (1 / 2) * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((S.card : ℝ) / (N : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ part216 S τ₁ K r D := by
  classical
  have hpart := part216_eq_main_add_re416 S τ₁ K r D
  have hRe := inside419_re_ge S τ₁ K r D
  rw [hpart]
  linarith [hRe, hI]

/-- **`(1/2)·main0` does not imply the core allowance** (abstract
arithmetic, cf. Sub417 `tripleLower_not_implies_signedLower_arith416`):
`Re ≥ -(1/2)main0` with `ατ#good ≤ main0` does not give
`Re ≥ -(1/4)ατ#good` when `main0` is large. Hence the assignment's
`(1/2)·main` form of `Inside419` cannot close `CoreS416`; the
allowance form in `Inside419` above is the correct one. -/
theorem halfMain0_not_implies_core419 :
    ¬ ∀ main0 X Re : ℝ, 0 ≤ X → X ≤ main0 → 0 ≤ main0 →
      -(1 / 2) * main0 ≤ Re → -((1 / 4) * X) ≤ Re := by
  intro h
  have h1 := h 100 4 (-50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

end Erdos787Analytic.Sub419CoreS

#print axioms Erdos787Analytic.Sub419CoreS.coreS419_iff_416
#print axioms Erdos787Analytic.Sub419CoreS.exists_eta_D219419
#print axioms Erdos787Analytic.Sub419CoreS.exists_eta_D219419_strengthened
#print axioms Erdos787Analytic.Sub419CoreS.exists_D219_tail419
#print axioms Erdos787Analytic.Sub419CoreS.norm_le_not_implies_re_nonneg419
#print axioms Erdos787Analytic.Sub419CoreS.cores419_split
#print axioms Erdos787Analytic.Sub419CoreS.cores419_split_re
#print axioms Erdos787Analytic.Sub419CoreS.cores419_split_pair
#print axioms Erdos787Analytic.Sub419CoreS.outside419_re_ge_of_tailGain
#print axioms Erdos787Analytic.Sub419CoreS.inside419_re_ge
#print axioms Erdos787Analytic.Sub419CoreS.insideAbs419_le_crude
#print axioms Erdos787Analytic.Sub419CoreS.crude_loss419
#print axioms Erdos787Analytic.Sub419CoreS.core_level419_of_insideAbs
#print axioms Erdos787Analytic.Sub419CoreS.coreS419_of_inside419
#print axioms Erdos787Analytic.Sub419CoreS.signedMain257419_of_inside419
#print axioms Erdos787Analytic.Sub419CoreS.weightedAt419_of_inside419
#print axioms Erdos787Analytic.Sub419CoreS.part419_ge_half_main0
#print axioms Erdos787Analytic.Sub419CoreS.halfMain0_not_implies_core419
