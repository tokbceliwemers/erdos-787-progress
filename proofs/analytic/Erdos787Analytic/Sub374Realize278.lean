import Erdos787Analytic.Sub361Capstone6
import Erdos787Analytic.Sub345Rank1Realize
import Erdos787Analytic.Sub351Rank1Form

/-!
# Sub281: discharge of the (amended) `hRank1Realize278` field

Scratch only: `C:\Temp\opencode\sub281_realize278.lean` (+ report
`C:\Temp\opencode\sub281_realize278.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub281_realize278.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub374Realize278`.

## The Sub361 field, verbatim

`Sub361Capstone6.lean` lines 460-466 (record `KmInputs277`, line 404):

```lean
  /-- Realisation/packaging for the `μ > 1/2` strong route: Sub340
  `Rank1RealizePack273` verbatim. REMAINING. With `hW270Norm277`
  this is Sub340 `hRank1High273` (`Rank1High273`: `κ = 1/18` many or
  genuine `StepProps269` successor), applied in-copy as
  `rank1High273_of_KmInputs277`. -/
  hRank1Realize277 : Rank1RealizePack273 (Csize := Csize) (C10 := C10)
    (Cd2 := Cd2) (Cr := Cr)
```

i.e. in Sub361 the field is named `hRank1Realize277` (not 278; the
278 name is the capstone8 draft's rename). Its type
`Rank1RealizePack273` is Sub340 `Rank1RealizePack273` (Sub340:354-388):
regime `1/2 < μ ≤ 3/4`, `2 < μ|A|`, `2^{-d0} ≤ μ`; existential over a
bundled group `𝔊 : FinAddCommGroup272`; full Sub329 gain setup
`(γ, ρ, S, X, χ, τ₀, ρ')`; β-identification clause (Sub340:376-377)

```lean
      (hβid : (X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)
        = density261 A (box261 Ns))
```

(iii-Q) clause (Sub340:378)
`(1/32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 / 2` with
`τ0 ≤ 1/4`; Bohr size bound with `loss269 … 1`; ∀`x'` packaging.
No sign hypotheses on `C10, Cd2, Cr`.

## The capstone8 draft field, verbatim

`C:\Temp\opencode\sub280_capstone8_siblingconcurrent.lean` lines
549-580 (`Rank1Realize278`, constants `Csize278` etc. explicit there)
and field lines 688-691 `hRank1Realize278 : Rank1Realize278`: the
same regime `1/2 < μ ≤ 3/4`, conclusion the conjunction of
(1) the Sub345 weak-successor data (`p ∈ (2N,4N]`, density
`(μ/8)(1 + (1/64 − 1/160000))` in a successor box `box261 tt`, size
retention `2^{-loss270 … 1}·|A|`, midpoint monotonicity,
`|box tt| ≤ 4|box Ns|`) and (2) a Sub351 `StepProps275` successor.
The draft is scratch; Sub361 is the integrated record, so the
amended field below keeps Sub361's parametric constants and
Pack273 pack shape, and adds the draft's two successor conjuncts
(`loss269` for `loss270` at `r = 1`, definitionally equal by
Sub351 `loss270_eq_loss269275`).

## Amended field `Realize278'` and discharge

`Rank1Realize278Amended281` below is Pack273 verbatim in regime,
quantifiers, bundled-`𝔊` existential, setup binders, (iii-Q) and
`hBsize` clauses, and ∀`x'` packaging, with exactly these
amendments, each forced by Sub345:

* sign hypotheses `0 ≤ C10, Cd2, Cr` added (the size bound needs
  `loss269 ≥ 1` at `r = 1`, Sub345 `loss269_one_ge_one274`);
* `hβid : β = μ` replaced by β-bounds
  `μ/8 ≤ β ≤ μ/4` (Sub345 `beta_bounds274`, prime `p ∈ (2N,4N]`,
  `S = cast274 A`, `X = S`, `Γ = univ.image (gamma274 p) = {0}`,
  `ρ = 2`, `B = univ`, `|B| = 2p`, `β = |A|/(2p)`);
* explicit `hτ0eq : τ0 = 1/4` added ((iii-Q) forces it, below);
* conjoined successor conclusions: Sub345 weak successor at the
  β-scale and Sub351 `StepProps275` successor (density `(1/4)μ`).

`hRank1Realize278_discharge281` proves it. The three components
share one prime construction (`ZMod p × ZMod 2`, `γ ≡ 0`,
`Γ = {0}`, sign character `χ`, `τ₀ = 1/4`, floor radius `ρ'`,
`B' = univ ×ˢ {0}`, `|B'| = p`):

* pack: Sub345 `rank1RealizePack274_proved` construction re-run
  (its regime `μ ≤ 1/2` is unused in the proof; Pack273's regime
  `1/2 < μ ≤ 3/4` is used here), with `𝔊.carrier := ZMod p × ZMod 2`;
* weak successor: Sub345 `rank1_weak_successor274` construction
  re-run (again `μ ≤ 1/2` unused there) via Sub332
  `dens_gain_of_iiiW271` at `c₀ = 1/64 − 1/160000`. NOTE: the
  exported `rank1_weak_successor274` cannot be applied verbatim
  in the `1/2 < μ ≤ 3/4` regime (its `μ ≤ 1/2` hypothesis fails);
* `StepProps275` successor: Sub351
  `exists_step275_of_config275` (regime-free). Its density
  `(1/4)μ` in the successor box is the `x'.2` upgrade: at the
  gained centre `x'.2 = 1` would make the piece empty
  (contradicting the positive gain), so `x'.2 = 0`, the piece is
  all of `S`, `|A'| = |A|`, `density' = |A|/p = 2β ≥ μ/4`.
  The `(μ/8)(1+c₀)` weak bound would need `c₀ ≥ 1` to reach
  `(1/4)μ` in the `p`-box; Sub351 recovers the factor `1/4`
  instead by this case analysis, not from the gain factor.

## Exact mismatch vs the Sub361 field (`mismatch281`)

* β=μ clause: FALSE for the prime realisation. `β ≤ μ/4 < μ`
  (`β ∈ [μ/8, μ/4]`, Sub345 `beta_bounds274`); `β ≠ μ` whenever
  `μ > 0` (Sub345 `beta_ne_mu274`). Hence no proof of
  `Rank1RealizePack273` can go through the prime embedding, and
  the genuine `StepProps269` density `(1+1/1024)μ` is unavailable
  at this β-scale.
* (iii-Q) clause: TRUE but tight. With `q = |X|/|S| ≤ 1` and
  `τ₀ ≤ 1/4`, `(1/32) ≤ q·τ₀²/2` forces `τ₀ = 1/4` and `q = 1`
  (Sub345 `tau_eq_quarter_of_Q274`); the prime realisation attains
  equality (`X = S`, `τ₀ = 1/4`: `1·(1/4)²/2 = 1/32`).
* Regime mismatch of the *source* packs: Sub345's
  `Rank1RealizePack274` / `rank1_weak_successor274` carry
  `μ ≤ 1/2` (disjoint from Pack273's `1/2 < μ ≤ 3/4`); their
  constructions do not use it, which is what the re-runs above
  exploit. The draft `Rank1Realize278` weak conjunct, cited to
  `rank1_weak_successor274` in the `1/2 < μ ≤ 3/4` regime, has
  exactly this application gap; it is closed here by the re-run.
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

namespace Erdos787Analytic.Sub374Realize278

/-- **Amended realisation field `Realize278'`**
(`Rank1Realize278Amended281`): Sub361 `hRank1Realize277`
(`Rank1RealizePack273`, Sub340) verbatim in regime
(`1/2 < μ ≤ 3/4`, `2 < μ|A|`, `2^{-d0} ≤ μ`), bundled-group
existential, Sub329 setup binders, (iii-Q) clause, Bohr size
bound, and ∀`x'` packaging — with `hβid : β = μ` replaced by
β-bounds `μ/8 ≤ β ≤ μ/4` and explicit `τ0 = 1/4`, sign
hypotheses added, and the two successor conclusions of the
capstone8 draft `Rank1Realize278` conjoined (Sub345 weak
successor at the β-scale; Sub351 `StepProps275` successor).
See the file header for the verbatim source statements and
`mismatch281` for the exact clauses that fail. -/
def Rank1Realize278Amended281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 → 0 ≤ C10 → 0 ≤ Cd2 → 0 ≤ Cr →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    1 / 2 < density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 3 / 4 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    (∃ (𝔊 : FinAddCommGroup272) (k : ℕ) (γ : Fin k → AddChar 𝔊.carrier ℂ)
      (ρ : ℝ) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
      (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
      (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
      (S X : Finset 𝔊.carrier) (hS : S.Nonempty) (hX : X.Nonempty)
      (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
      (χ : AddChar 𝔊.carrier ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
      (τ0 : ℝ) (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
      (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
      (hlink : ∃ x0 : 𝔊.carrier, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
        (fun b => x0 + b)).image (fun s => s - x0))
      (ρ' : ℝ) (hρ'pos : 0 < ρ')
      (hρ'ge : floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ')
      (hρ'le : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X)
      (hreg' : IsRegularBohr (insert χ (Finset.univ.image γ)) ρ')
      (hτ0eq : τ0 = 1 / 4)
      (hβlo : density261 A (box261 Ns) / 8 ≤
        (X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
      (hβhi : (X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
        density261 A (box261 Ns) / 4)
      (hQ : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 / 2)
      (hBsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ)
        ≤ ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ)),
    ∀ x' : 𝔊.carrier, ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
      A' ⊆ box261 tt ∧
      (A'.card : ℝ) = ((translateBack272 S
          (bohrSet (insert χ (Finset.univ.image γ)) ρ') x').card : ℝ) ∧
      ((box261 tt).card : ℝ)
        = ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ∧
      midCount261 A' ≤ midCount261 A) ∧
    (∃ (p : ℕ), p.Prime ∧ 2 * Ns 0 < p ∧ p ≤ 4 * Ns 0 ∧
      ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
        A' ⊆ box261 tt ∧
        (density261 A (box261 Ns) / 8) * (1 + (1 / 64 - 1 / 160000))
          ≤ density261 A' (box261 tt) ∧
        (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
          ≤ (A'.card : ℝ) ∧
        midCount261 A' ≤ midCount261 A ∧
        ((box261 tt).card : ℝ) ≤ 4 * ((box261 Ns).card : ℝ)) ∧
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c')

/-- **`hRank1Realize278_discharge281`**: the amended field
`Realize278'` is proved. One prime construction
(`p ∈ (2N,4N]`, `G = ZMod p × ZMod 2`, `γ ≡ 0`, `Γ = {0}`,
`ρ = 2`, `S = X = cast274 A`, sign character `χ`, `τ₀ = 1/4`,
floor radius `ρ'`, `B' = univ ×ˢ {0}`) supplies all three
conjuncts: the Pack273-shaped pack with β-bounds (Sub345
construction, regime `μ ≤ 1/2` there unused), the β-scale weak
successor (Sub345 gain construction re-run, same remark), and
the `StepProps275` successor (Sub351
`exists_step275_of_config275`, whose `x'.2` case analysis
upgrades the successor density to `(1/4)μ`). -/
theorem hRank1Realize278_discharge281 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ} :
    Rank1Realize278Amended281 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 hC10 hCd2 hCr Ns A hsub hdens _hμgt _hμle34 _hndiag
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  obtain ⟨p, hpprime, hpgt, hple⟩ :=
    exists_prime_gt_two_mul_le_four_mul274 hNpos
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hSne : (S274 (p := p) A).Nonempty := hAne.image _
  have hXB : S274 A ⊆ bohrSet (Finset.univ.image (gamma274 p)) 2 := by
    rw [bohr_gamma274_two]
    exact Finset.subset_univ _
  obtain ⟨ρ', hρ'ge, hρ'le, hρ'pos, hρ'lt2, hreg'⟩ :=
    exists_floor_radius274 (p := p) hAne
  obtain ⟨hβlo, hβhi⟩ := beta_bounds274 hsub hNpos hpgt hple
  have hloss := loss269_one_ge_one274 (Csize := Csize) hd0 hC10 hCd2 hCr
  have hlossle := two_rpow_neg_loss_le_half274 hloss
  have hBsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ)
      ≤ ((bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p)))
          ρ').card : ℝ) := by
    rw [card_bohr_insert_chi274 hρ'pos.le hρ'lt2, card_box261_one274]
    have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
    have hpgtR : (2 : ℝ) * (Ns 0 : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
    have hnn : (0 : ℝ) ≤ (Ns 0 : ℝ) := hNposR.le
    calc (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (Ns 0 : ℝ)
        ≤ (1 / 2) * (Ns 0 : ℝ) :=
          mul_le_mul_of_nonneg_right hlossle hnn
      _ ≤ (p : ℝ) := by linarith
  have hQ : (1 / 32 : ℝ) ≤ (((S274 (p := p) A).card : ℝ) / ((S274 (p := p) A).card : ℝ))
      * (1 / 4) ^ 2 / 2 := by
    have hc : ((S274 (p := p) A).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hSne).ne'
    rw [div_self hc]
    norm_num
  -- Weak successor at the β-scale (Sub345 §9 construction; its
  -- exported `rank1_weak_successor274` requires `μ ≤ 1/2`, unused).
  obtain ⟨x', hx'gain⟩ := dens_gain_of_iiiW271
    (γ := gamma274 p) (ρ := 2) (S := S274 A) (X := S274 A)
    (χ := chi274 p) (τ0 := 1 / 4)
    (by norm_num) (by norm_num) (hdpos_gamma274 p)
    (isRegularBohr_gamma274_two p) hSne hXB link274
    (chi274_active274 p) (by norm_num) (by norm_num)
    (tau_le_relCoeff274 hAne) ρ' hρ'ge hρ'le hreg'
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hc0eq : (1 / 4 : ℝ) ^ 2 *
        ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
        / (4 * (Fintype.card (ZMod p × ZMod 2) : ℝ))
      - (1 / 4) ^ 2 / (10000 *
        ((Finset.univ.image (gamma274 p)).card : ℝ))
      = 1 / 64 - 1 / 160000 := by
    rw [card_bohr_gamma274_two274, card_zmod_prod274, card_image_gamma274]
    field_simp [hpposR.ne'] <;> ring
  rw [hc0eq] at hx'gain
  obtain ⟨ttw, A'w, hAsubw, hAcardw, hboxcardw, hmidw⟩ :=
    packaging274 hsub hpgt hρ'pos.le hρ'lt2 x'
  have hB'cardw : ((bohrSet (insert (chi274 p)
      (Finset.univ.image (gamma274 p))) ρ').card : ℝ) = (p : ℝ) := by
    rw [card_bohr_insert_chi274 hρ'pos.le hρ'lt2]
  have hdensA'w : density261 A'w (box261 ttw)
      = dens127 (S274 (p := p) A)
        (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ') x' := by
    unfold density261
    rw [hAcardw, hboxcardw, dens127_eq_translateBack272]
  have hgainμw : (density261 A (box261 Ns) / 8) * (1 + (1 / 64 - 1 / 160000))
      ≤ dens127 (S274 (p := p) A)
        (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ') x' := by
    refine le_trans ?_ hx'gain
    exact mul_le_mul_of_nonneg_right hβlo (by norm_num)
  have hsizew : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'w.card : ℝ) := by
    have hβp : (((S274 (p := p) A).card : ℝ) /
          ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ))
        * (1 + (1 / 64 - 1 / 160000)) * (p : ℝ)
        ≤ (A'w.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hx'gain hpposR.le
      have hdeq : dens127 (S274 (p := p) A)
            (bohrSet (insert (chi274 p) (Finset.univ.image (gamma274 p))) ρ') x'
            * (p : ℝ)
          = (A'w.card : ℝ) := by
        rw [dens127_eq_translateBack272, hB'cardw,
          div_mul_cancel₀ _ hpposR.ne']
        exact_mod_cast hAcardw.symm
      rwa [hdeq] at hmul
    have hβeq : ((S274 (p := p) A).card : ℝ) /
          ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
        = (A.card : ℝ) / (2 * (p : ℝ)) := by
      rw [card_S274 hsub hpgt, card_bohr_gamma274_two274]
    rw [hβeq] at hβp
    have heq : (A.card : ℝ) / (2 * (p : ℝ)) * (1 + (1 / 64 - 1 / 160000))
        * (p : ℝ)
        = (A.card : ℝ) * (1 + (1 / 64 - 1 / 160000)) / 2 := by
      field_simp [hpposR.ne'] <;> ring
    rw [heq] at hβp
    have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    calc (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
        ≤ (1 / 2) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right hlossle hAcardnn
      _ ≤ (A.card : ℝ) * (1 + (1 / 64 - 1 / 160000)) / 2 := by
          have hc0nn : (0 : ℝ) ≤ (1 / 64 - 1 / 160000 : ℝ) := by norm_num
          have hprodnn : (0 : ℝ) ≤ (A.card : ℝ) * (1 / 64 - 1 / 160000) :=
            mul_nonneg hAcardnn hc0nn
          linarith [hprodnn]
      _ ≤ (A'w.card : ℝ) := hβp
  have hboxw : ((box261 ttw).card : ℝ) ≤ 4 * ((box261 Ns).card : ℝ) := by
    rw [hboxcardw, hB'cardw, card_box261_one274]
    have hpleR : (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := by exact_mod_cast hple
    calc (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := hpleR
      _ = 4 * ((Ns 0 : ℕ) : ℝ) := by norm_num
  -- Step275 successor (Sub351 upgrade; regime-free).
  obtain ⟨c', hc'step⟩ :=
    Erdos787Analytic.Sub351Rank1Form.exists_step275_of_config275
      hC10 hCd2 hCr hd0 hsub hdens
  refine ⟨?_, ⟨p, hpprime, hpgt, hple, ttw, A'w, hAsubw, ?_, hsizew, hmidw,
    hboxw⟩, ⟨c', hc'step⟩⟩
  · -- Pack conjunct: Pack273 shape at `𝔊.carrier = ZMod p × ZMod 2`.
    refine ⟨⟨ZMod p × ZMod 2⟩, 1, gamma274 p, 2,
      by norm_num, by norm_num, isRegularBohr_gamma274_two p,
      hdpos_gamma274 p, S274 A, S274 A, hSne, hSne, hXB, chi274 p,
      chi274_active274 p, 1 / 4, by norm_num, by norm_num,
      tau_le_relCoeff274 hAne, link274, ρ', hρ'pos, hρ'ge, hρ'le, hreg',
      rfl, hβlo, hβhi, hQ, hBsize,
      packaging274 hsub hpgt hρ'pos.le hρ'lt2⟩
  · -- Weak density `(μ/8)(1 + c₀)` in the `p`-box.
    rw [hdensA'w]
    exact hgainμw

/-- **Record form**: a Sub361 `KmInputs277` record supplies the
sign hypotheses, hence the amended field at the record constants.
The Sub361 field itself is `hRank1Realize277 : Rank1RealizePack273`
(verbatim in the header); this is its dischargeable replacement,
not a proof of that field (see `mismatch281`). -/
theorem realize278_of_KmInputs277281 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : Erdos787Analytic.Sub361Capstone6.KmInputs277 K63 Cprog Csize
      C10 Cd2 Cr Css) :
    Rank1Realize278Amended281 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 _hC10 _hCd2 _hCr Ns A hsub hdens hμgt hμle34 hndiag
  exact hRank1Realize278_discharge281 hd0 h.hC10 h.hCd2 h.hCr hsub hdens
    hμgt hμle34 hndiag

/-- **Exact mismatch vs Sub361 `Rank1RealizePack273`**, for the
prime realisation (`p ∈ (2N,4N]`, `S = X = S274 A`,
`Γ = {0}`, `ρ = 2`):

* β-identification `β = μ` is **false**: `β ≠ μ`, indeed
  `β ≤ μ/4` (Sub345 `beta_ne_mu274` / `beta_bounds274`);
* (iii-Q) is **tight**: it forces `τ₀ = 1/4` and `q = |X|/|S| = 1`
  (Sub345 `tau_eq_quarter_of_Q274`), and the prime realisation
  attains equality `1/32 = 1·(1/4)²/2`. -/
theorem mismatch281 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0)
    (hμpos : 0 < density261 A (box261 Ns)) (hAne : A.Nonempty)
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p) (hple : p ≤ 4 * Ns 0) :
    (((S274 (p := p) A).card : ℝ) /
        ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
      ≠ density261 A (box261 Ns)) ∧
    (((S274 (p := p) A).card : ℝ) /
        ((bohrSet (Finset.univ.image (gamma274 p)) 2).card : ℝ)
      ≤ density261 A (box261 Ns) / 4) ∧
    ((1 / 32 : ℝ) = (((S274 (p := p) A).card : ℝ) /
        ((S274 (p := p) A).card : ℝ)) * (1 / 4 : ℝ) ^ 2 / 2) ∧
    (∀ τ0 q : ℝ, 0 < τ0 → τ0 ≤ 1 / 4 → 0 ≤ q → q ≤ 1 →
      (1 / 32 : ℝ) ≤ q * τ0 ^ 2 / 2 → τ0 = 1 / 4 ∧ q = 1) := by
  refine ⟨beta_ne_mu274 hsub hN hμpos hpgt hple,
    (beta_bounds274 hsub hN hpgt hple).2, ?_,
    fun τ0 q h1 h2 h3 h4 h5 => tau_eq_quarter_of_Q274 h1 h2 h3 h4 h5⟩
  have hSne : (S274 (p := p) A).Nonempty := hAne.image _
  have hc : ((S274 (p := p) A).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hSne).ne'
  rw [div_self hc]
  norm_num

end Erdos787Analytic.Sub374Realize278

#print axioms Erdos787Analytic.Sub374Realize278.hRank1Realize278_discharge281
#print axioms Erdos787Analytic.Sub374Realize278.realize278_of_KmInputs277281
#print axioms Erdos787Analytic.Sub374Realize278.mismatch281
