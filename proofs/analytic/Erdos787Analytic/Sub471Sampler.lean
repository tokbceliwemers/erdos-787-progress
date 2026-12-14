import Erdos787Analytic.Sub458OutSpan
import Erdos787Analytic.Sub465LayerCake
import Erdos787Analytic.Sub443Sampler
import Erdos787Analytic.Sub450RankStep

/-!
# Sub471 — sampler471: (c)(d) / NuHat464 from Sub317/Sub443? No — counterexamples + corrected consumption

Scratch only: `C:\Temp\opencode\sub471_sampler.lean`.
Namespace `Erdos787Analytic.Sub471Sampler`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub471_sampler.lean`. No `lake build`,
no edits under `proofs/`.

## §0. Verbatim quotes (task (1))

* `SamplerDefect455` (Sub456OutSpan.lean:300-326): `∀ s:ℕ, (a) tuple
  LpSampling267 for W,X',T ∧ (b) ∧ (c) ∧ (d)`, where
  (b) (`:309-317`): `∀ h ∈ coordKerSubgroup γ,
   lpAvgPow267 (fun x => ind442 T (x+h) - ind442 T x) 1 ≤ ((2^s)⁻¹)·(|T|/|G|)`
  (and analogously `X'`, `W`);
  (c) (`:318-321`): `∀ χ ∈ spanChars268 γ, χ ≠ 0 →
   ‖relCoeff264 W χ - relCoeff264 (bohrSet (univ.image γ) ρ) χ‖ ≤ ((2:ℝ)^s)⁻¹`;
  (d) (`:322-326`): `‖∑ χ ∈ (spanChars268 γ).erase 0,
   conj(rel_T χ * rel_{X'} χ) * rel_B χ‖ ≤ ((2:ℝ)^s)⁻¹ · (|G|/√(|T||X'|))`,
  `B = bohrSet (univ.image γ) ρ`.
  Quoted verbatim as defs `partB471/partC471/partD471` (§0);
  `samplerDefect458_iff_bcd471` is `Iff.rfl` against Sub458
  `SamplerDefect458` (itself (b)+(c)+(d) at level `s`), and
  `bcd_of_samplerDefect455471` extracts (b)(c)(d) at every `s`.
* `NuHat464` (Sub465LayerCake.lean:196-200), verbatim:
  `def NuHat464 (R W : Finset G) (Spec : Finset (AddChar G ℂ)) (eps_s θ : ℝ) : Prop :=`
  `R.Nonempty ∧ 0 ≤ eps_s ∧ 0 ≤ θ ∧ (∀ χ ∈ Spec, ‖nuHat452 R χ - 1‖ ≤ eps_s) ∧`
  `(∀ χ ∉ Spec, ‖relCoeff264 W χ‖ ≤ θ)`.
  Quoted as `NuHat464471`; `nuHat464471_iff` is `Iff.rfl`.
* `SamplerAssembly.exists_good_shift_set` (SamplerAssembly.lean:82-93)
  conclusion: `∃ b, ∃ T ⊆ B0, (1/2)(|D|/|D+B0|)^m ≤ |T|/|B0| ∧
  ∀ s∈T, (|Bsharp|)⁻¹∑_{x∈Bsharp}(samplerE m u D Q (b-s) x)^p ≤ ζ^p ∧ ∀j, b j - s ∈ D`.
  No measure `ν`, no `ν̂`, no spectrum — confirmed by inspection;
  §3 supplies the missing averaging bridge shape and shows its
  hypothesis is not that conclusion.
* `LpSampling267` (Sub311SsP.lean:375-388) at `C0268=4096001` is proved
  in Sub317 (`lpSampling267_proved268`, Sub317Sampling.lean:1905-1907),
  budget `C0268·p·kk²·log(2K)/epsp²+1 ≤ Dexp`, tuple shifts
  `∑ⱼ(bⱼ-aⱼ)`, `a,b` in a sample `T ⊆ Bohr(Γ₀,ρ)` of density
  `exp(-Dexp)|Bohr|`: exactly Sub458 part (a)
  (`tuple458_of_proved268`). Sub443's proved output is `A5Pair442`
  (pairing `1+ε/2 ≤ μ(B₁)·(smoothed pairing)` + spectrum closeness on a
  sub-Bohr set), modulo the isolated `Pair442` extraction; neither is
  (b), (c) or (d).

## Verdict (tasks (2)-(4))

**(c)(d) at the needed level do NOT follow from the in-tree samplers.**
§2 (all over `ZMod 2`, `γ=gamma455`, replaying/citing Sub458 §5):
(a)+(b) hold but (c) fails at `ρ=2` for every `s≥1`
(`not_c471_zmod2_ge_one`); (a)+(b)+(c) hold but (d) fails at
`ρ=1/2` for every `s≥2` (`not_d471_zmod2_ge_two`), while that datum's
`OutSpanDev452` parameters (`ε=α=δB=1/2,1,1`) need
`2·2^{-s} ≤ (ε/2)√(αδB)=1/4`, i.e. `s≥3`. Hence
`SamplerDefect455` (∀s (c)(d)) is false in general
(`not_samplerDefect455471_zmod2`, Sub456), and `OutSpanDev452` itself
is false unconditionally (`not_outSpanDev471_zmod2`). No derivation
of (c)(d) at `s=O(H)` from Sub317 (a) / plain (b) / Sub443 pairing is
possible without extra hypotheses excluding spanΓ = dual data.

**NuHat464 for the transversal is false in the Bohr regime** (§3):
for `R = trans452 γ` (Sub453, `ν̂=0` on `spanΓ∖{0}` exactly), if
`W ⊆ Bohr(Γ,ρ)`, `γ i ≠ 0`, `θ < 1-ρ`, `eps_s < 1`, then
`¬ NuHat464 R W Spec eps_s θ` for *every* `Spec`
(`not_nuHat464_transversal471`): `γ i ∈ Spec` forces
`‖0-1‖=1 ≤ eps_s`; `γ i ∉ Spec` forces `1-ρ ≤ ‖rel_W(γ i)‖ ≤ θ`.
Conversely NuHat464 holds trivially for `R={0}` with `Spec=univ`
(`nuHat464_singleton_zero471`): as stated it is vacuous — its only
content in Sub465 is coupling `R` to smallness of the smoothed
in-span sum, and that coupling is exactly what fails for the
transversal (`one_sub_le_kappa_trans471`: the product bound of §4
forces `κ ≥ 1-ρ` for `R=trans452 γ`). §3 also proves the task-(3)
averaging shape: an average `ν̂²` bound over candidate singleton
shifts gives a good shift with `NuHat464 {t}` (`exists_good_shift_of_avg_sq471`,
`exists_nuHat464_singleton_of_avg471`); its hypothesis is *not*
`exists_good_shift_set` (physical `samplerE` moments, no Fourier
identification in tree), and Sanders pointwise closeness supplies it
only with a `|Spec|` factor (`eps_s = ν·√|Spec|`-shape; see report).

## Corrected sufficient forms (what still yields OutSpanDev)

Sub458 consumption check (§1): `outspanDev458_at_level` uses
`SamplerDefect458 … s` only through `inSum_norm_le458`, whose proof
reads off `(c)` and `(d)` and never (a)/(b)
(`obtain ⟨_, hdev, hrelB⟩`). So the minimal sufficient input is the
*direct in-sum bound at the chosen level*
`InSumBound471 γ W X' T s : ‖inSum448 γ W X' T‖ ≤ (2·2^{-s})·(|G|/√(|T||X'|))`.
Proved: (c)∧(d) at `s` ⇒ `InSumBound471 s`
(`inSumBound_of_cd471`, = Sub458's proof with (b) dropped);
`InSumBound471` at a level with `2·2^{-s} ≤ (ε/2)√(αδB)` ⇒ the
`OutSpanDev452` conclusion for that datum
(`outspanDev471_at_level_of_inSumBound471`);
`InSumBound471` at every `s` ⇒ `OutSpanDev452` verbatim
(`outspanDev471_of_inSumBound471`, ε=0 case by the ∀s limit);
hence (c)(d) at every `s` (no (a), no (b)) ⇒ `OutSpanDev452`
(`outspanDev471_of_cd471_all`).
Smoothed variant (§4): the pointwise product bound
`ProdBound471 R W κ : ∀χ, ‖ν̂_Rχ-1‖·‖rel_Wχ‖ ≤ κ` (implied by
NuHat464 at `κ=eps_s+2θ`) plus `‖inSumSmooth464‖ ≤ η·M` gives
`‖inSum448‖ ≤ (η+κ)M` (`inSum_norm_le_of_smooth471`), hence
OutSpanDev at level with `η+κ ≤ (ε/2)√(αδB)`
(`outspanDev471_at_level_of_smooth471`). For `R=trans452 γ`, `η=0`
exactly (Sub453 vanishing) but `κ ≥ 1-ρ` — the two factors cannot
both be small for one `R` in the Bohr regime; that is the obstruction.

## Ledger (§5)

Existence of the level at produced parameters with `s ≤ 12000·H`
(`exists_level471_le`: `s = depth448(nu448 ε α δB)+3 ≤ 11000·H+3`,
Sub450 `depth448_nu_le448` at `ε=eps452 k`, `α=exp(-5000H)`,
`δB=deltac452 k`). Sub317 cost at that level:
`log Dexp455 K s ≤ log(C0268·2·log(2K)+1) + 24000·H`
(`log_Dexp455_le471`), and `H ≤ k¹²H⁵` (`H_le_k12H5_471`), so the
log-density cost fits the `vol448` exponent `C448c·k¹²H⁵` (Sub450).
Sub443's `m ≤ 24000000·p·r²/ε+2` must keep its own
`ε⁻¹ ≤ 9216k²` (polynomial); with `r ≤ 11000·H` (the same depth) it
is `RankStep442 C·k⁵H²` (`rankstep471`, Sub450 `rankstep448442`),
absorbed by `vol448`. Setting the A5 `ε := 2^{-s}` instead would
give `m = exp(O(H))`, `log m = O(H)` (still `≪ k¹²H⁵` in log volume)
but break the `RankStep442` polynomial form — see report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub450RankStep
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub458OutSpan
open Erdos787Analytic.Sub465LayerCake

namespace Erdos787Analytic.Sub471Sampler

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Verbatim (b)(c)(d) and NuHat464 -/

/-- **Part (b) verbatim** (Sub456OutSpan.lean:309-317): plain `L¹`
defects for `1_T, 1_{X'}, 1_W` under translates by `h ∈ H`. -/
noncomputable def partB471 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) (s : ℕ) : Prop :=
  (∀ h ∈ coordKerSubgroup γ,
    lpAvgPow267 (fun x => ind442 T (x + h) - ind442 T x) 1 ≤
      (((2 : ℝ) ^ s)⁻¹) * ((T.card : ℝ) / (Fintype.card G : ℝ))) ∧
  (∀ h ∈ coordKerSubgroup γ,
    lpAvgPow267 (fun x => ind442 X' (x + h) - ind442 X' x) 1 ≤
      (((2 : ℝ) ^ s)⁻¹) * ((X'.card : ℝ) / (Fintype.card G : ℝ))) ∧
  (∀ h ∈ coordKerSubgroup γ,
    lpAvgPow267 (fun x => ind442 W (x + h) - ind442 W x) 1 ≤
      (((2 : ℝ) ^ s)⁻¹) * ((W.card : ℝ) / (Fintype.card G : ℝ)))

/-- **Part (c) verbatim** (Sub456OutSpan.lean:318-321):
`‖rel_Wχ − rel_Bχ‖ ≤ 2^{-s}` on `spanΓ∖{0}`, `B = Bohr(Γ,ρ)`. -/
noncomputable def partC471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (W : Finset G) (s : ℕ) : Prop :=
  ∀ χ ∈ spanChars268 γ, χ ≠ 0 →
    ‖relCoeff264 W χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
      (((2 : ℝ) ^ s)⁻¹)

/-- **Part (d) verbatim** (Sub456OutSpan.lean:322-326): the `rel_B`
summand bound at level `2^{-s}`. -/
noncomputable def partD471 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (X' T : Finset G) (s : ℕ) : Prop :=
  ‖∑ χ ∈ (spanChars268 γ).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
    (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- Sub458 `SamplerDefect458` is definitionally (b)∧(c)∧(d) at `s`. -/
theorem samplerDefect458_iff_bcd471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W X' T : Finset G} {s : ℕ} :
    SamplerDefect458 γ ρ W X' T s ↔
      partB471 γ W X' T s ∧ partC471 γ ρ W s ∧ partD471 γ ρ X' T s :=
  Iff.rfl

/-- (b)(c)(d) extraction from Sub456 `SamplerDefect455` (∀s form):
conjuncts 4-6, 7, 8 of its definition at each `s`. -/
theorem bcd_of_samplerDefect455471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W X' T : Finset G} {K : ℝ}
    (hSamp : SamplerDefect455 γ ρ W X' T K) (s : ℕ) :
    partB471 γ W X' T s ∧ partC471 γ ρ W s ∧ partD471 γ ρ X' T s := by
  obtain ⟨_, _, _, hbT, hbX, hbW, hc, hd⟩ := hSamp s
  exact ⟨⟨hbT, hbX, hbW⟩, hc, hd⟩

/-- **`NuHat464471`:** Sub465LayerCake `NuHat464` (Sub465LayerCake.lean:196-200)
verbatim: `R.Nonempty ∧ 0 ≤ eps_s ∧ 0 ≤ θ ∧
(∀ χ ∈ Spec, ‖nuHat452 R χ - 1‖ ≤ eps_s) ∧
(∀ χ ∉ Spec, ‖relCoeff264 W χ‖ ≤ θ)`. -/
def NuHat464471 (R W : Finset G) (Spec : Finset (AddChar G ℂ))
    (eps_s θ : ℝ) : Prop :=
  R.Nonempty ∧ 0 ≤ eps_s ∧ 0 ≤ θ ∧
    (∀ χ ∈ Spec, ‖nuHat452 R χ - 1‖ ≤ eps_s) ∧
    (∀ χ ∉ Spec, ‖relCoeff264 W χ‖ ≤ θ)

theorem nuHat464471_iff {R W : Finset G} {Spec : Finset (AddChar G ℂ)}
    {eps_s θ : ℝ} :
    NuHat464471 R W Spec eps_s θ ↔
      Erdos787Analytic.Sub465LayerCake.NuHat464 R W Spec eps_s θ :=
  Iff.rfl

/-! ## §1. Exact consumption: (c)+(d) at chosen `s`, via the direct in-sum bound -/

/-- **Corrected sufficient input (`InSumBound471`):** the direct
in-span bound `‖inSum448‖ ≤ (2·2^{-s})·(|G|/√(|T||X'|))` at level
`s`. This is exactly the conclusion `inSum_norm_le458` (Sub458) that
`outspanDev458_at_level` consumes; (a) and (b) are never used. -/
noncomputable def InSumBound471 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) (s : ℕ) : Prop :=
  ‖inSum448 γ W X' T‖ ≤
    (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- (c)+(d) at `s` ⇒ `InSumBound471 s` (Sub458 `inSum_norm_le458`
proof with the (b) conjunct dropped: `inSum_decomp452` +
`inSum_coset_dev452` for (c), hypothesis (d) for the `rel_B` part). -/
theorem inSumBound_of_cd471 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty) (s : ℕ)
    (hc : partC471 γ ρ W s) (hd : partD471 γ ρ X' T s) :
    InSumBound471 γ W X' T s := by
  have hdevbound := inSum_coset_dev452 (γ := γ)
    (B := bohrSet (Finset.univ.image γ) ρ) hX' hT
    (η := (((2 : ℝ) ^ s)⁻¹))
    (inv_nonneg.mpr (pow_nonneg (by norm_num) s)) hc
  calc ‖inSum448 γ W X' T‖
      = ‖(∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            (relCoeff264 W χ -
              relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ)) +
        (∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ)‖ := by
        rw [inSum_decomp452]
    _ ≤ ‖∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            (relCoeff264 W χ -
              relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ)‖ +
        ‖∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ :=
        norm_add_le _ _
    _ ≤ (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) +
        (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
        add_le_add hdevbound hd
    _ = (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by ring

/-- **`outspanDev471_at_level_of_inSumBound471`:** `InSumBound471`
at a chosen level `s` with `2·2^{-s} ≤ (ε/2)√(αδB)` gives the
`OutSpanDev452` conclusion `∃η…` for that datum, with
`η = 2·2^{-s}`. This is the exact consumption of
`outspanDev458_at_level` (Sub458 §4), with (b) removed. -/
theorem outspanDev471_at_level_of_inSumBound471 {r : ℕ}
    {γ : Fin r → AddChar G ℂ} {ε α δB : ℝ} {W X' T : Finset G}
    {s : ℕ}
    (hs : 2 * (((2 : ℝ) ^ s)⁻¹) ≤ (ε / 2) * Real.sqrt (α * δB))
    (hIn : InSumBound471 γ W X' T s) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ (ε / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 γ W X' T‖ ≤
        η * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  refine ⟨2 * (((2 : ℝ) ^ s)⁻¹),
    mul_nonneg (by norm_num)
      (inv_nonneg.mpr (pow_nonneg (by norm_num) s)), hs, ?_⟩
  rw [inSum452_eq_inSum448455]
  exact hIn

/-- **Main corrected theorem:** `InSumBound471` at every level `s`
for all step data ⇒ `OutSpanDev452` verbatim. (`ε>0`: choose `s` by
`exists_level458`; `ε=0`: the ∀s bound forces `inSum452 = 0`, the
Sub456 argument.) -/
theorem outspanDev471_of_inSumBound471
    (hIn : ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) (W X' T : Finset G)
      (s : ℕ), InSumBound471 γ W X' T s) :
    @OutSpanDev452 G _ _ _ := by
  intro r γ ρ ε α δB hρ hε hα hδB W X' T hW hX' hT hX'dens hδdens hDev
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    div_pos hNpos (Real.sqrt_pos.mpr (mul_pos hTpos hX'pos))
  have hin452 : ∀ s : ℕ, ‖inSum452 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
    intro s
    rw [inSum452_eq_inSum448455]
    exact hIn γ W X' T s
  rcases hε.eq_or_lt with hε0 | hεpos
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · have hεz : ε = 0 := hε0.symm
      rw [hεz]
      simp
    · have hnorm0 : ‖inSum452 γ W X' T‖ ≤ 0 := by
        by_contra hcon
        have hpos : 0 < ‖inSum452 γ W X' T‖ := not_le.mp hcon
        obtain ⟨s, hs⟩ := exists_pow_inv_lt448
          (show (0 : ℝ) < ‖inSum452 γ W X' T‖ /
            (2 * ((Fintype.card G : ℝ) /
              Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
            from div_pos hpos (mul_pos (by norm_num) hMpos))
        have hlt : (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) <
            ‖inSum452 γ W X' T‖ := by
          have hmul := mul_lt_mul_of_pos_right hs hMpos
          have heq : (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
                Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) =
              2 * ((((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
                Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) := by ring
          rw [heq]
          calc 2 * ((((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
                  Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
              < 2 * ((‖inSum452 γ W X' T‖ /
                    (2 * ((Fintype.card G : ℝ) /
                      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))) *
                    ((Fintype.card G : ℝ) /
                      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) :=
                mul_lt_mul_of_pos_left hmul (by norm_num)
            _ = ‖inSum452 γ W X' T‖ := by
                field_simp [hMpos.ne']
        exact absurd (hin452 s) (not_le_of_gt hlt)
      simpa using hnorm0
  · have htpos : (0 : ℝ) < (ε / 2) * Real.sqrt (α * δB) :=
      mul_pos (half_pos hεpos)
        (Real.sqrt_pos.mpr (mul_pos hα hδB))
    obtain ⟨s, hs⟩ := exists_level458 hεpos hα hδB
    exact outspanDev471_at_level_of_inSumBound471 hs (hIn γ W X' T s)

/-- (c)(d)∀s ⇒ OutSpanDev452 (no (a), no (b)): at each datum use
`inSumBound_of_cd471` at its own `ρ`, then the same ε-case split. -/
theorem outspanDev471_of_cd_all471
    (hCD : ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
      (W X' T : Finset G), W.Nonempty → X'.Nonempty → T.Nonempty →
      ∀ s : ℕ, partC471 γ ρ W s ∧ partD471 γ ρ X' T s) :
    @OutSpanDev452 G _ _ _ := by
  intro r γ ρ ε α δB hρ hε hα hδB W X' T hW hX' hT hX'dens hδdens hDev
  have hMnn : ∀ s : ℕ, ‖inSum452 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
    intro s
    rw [inSum452_eq_inSum448455]
    obtain ⟨hc, hd⟩ := hCD (ρ := ρ) γ W X' T hW hX' hT s
    exact inSumBound_of_cd471 hX' hT s hc hd
  -- Reuse the ε-case split of `outspanDev471_of_inSumBound471`:
  -- at this fixed datum it is the same argument with `hMnn`.
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    div_pos hNpos (Real.sqrt_pos.mpr (mul_pos hTpos hX'pos))
  rcases hε.eq_or_lt with hε0 | hεpos
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · have hεz : ε = 0 := hε0.symm
      rw [hεz]
      simp
    · have hnorm0 : ‖inSum452 γ W X' T‖ ≤ 0 := by
        by_contra hcon
        have hpos : 0 < ‖inSum452 γ W X' T‖ := not_le.mp hcon
        obtain ⟨s, hs⟩ := exists_pow_inv_lt448
          (show (0 : ℝ) < ‖inSum452 γ W X' T‖ /
            (2 * ((Fintype.card G : ℝ) /
              Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
            from div_pos hpos (mul_pos (by norm_num) hMpos))
        have hlt : (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) <
            ‖inSum452 γ W X' T‖ := by
          have hmul := mul_lt_mul_of_pos_right hs hMpos
          have heq : (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
                Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) =
              2 * ((((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
                Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) := by ring
          rw [heq]
          calc 2 * ((((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
                  Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
              < 2 * ((‖inSum452 γ W X' T‖ /
                    (2 * ((Fintype.card G : ℝ) /
                      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))) *
                    ((Fintype.card G : ℝ) /
                      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) :=
                mul_lt_mul_of_pos_left hmul (by norm_num)
            _ = ‖inSum452 γ W X' T‖ := by
                field_simp [hMpos.ne']
        exact absurd (hMnn s) (not_le_of_gt hlt)
      simpa using hnorm0
  · obtain ⟨s, hs⟩ := exists_level458 hεpos hα hδB
    refine ⟨2 * (((2 : ℝ) ^ s)⁻¹),
      mul_nonneg (by norm_num)
        (inv_nonneg.mpr (pow_nonneg (by norm_num) s)), hs, hMnn s⟩

/-! ## §2. Counterexamples: sampler parts (a),(b) ⇏ (c); (a),(b),(c) ⇏ (d) at needed level -/

/-- **(a)+(b) ⇏ (c), at every `s ≥ 1`.** `ZMod 2`, `γ=gamma455`,
`ρ=2` (so `B=G`), `W={0}`: (a) is Sub317's proved tuple part
(`tuple458_of_proved268`), (b) holds (`H={0}`), but
`‖rel_W(ψ)-rel_B(ψ)‖ = ‖1-0‖ = 1 > 2^{-s}`. -/
theorem not_c471_zmod2_ge_one {s : ℕ} (hs : 1 ≤ s) :
    (LpSampling267 (Γ₀ := Finset.univ.image gamma455) (ρ := (2 : ℝ))
        (A := ({0} : Finset (ZMod 2))) (L := {0})
        2 (((2 : ℝ) ^ s)⁻¹) 1 C0268 (Dexp455 1 s) 1) ∧
    partB471 gamma455 {0} {0} {0} s ∧
    ¬ partC471 gamma455 (2 : ℝ) {0} s := by
  refine ⟨tuple458_of_proved268 1 s {0}, plain458_zmod2 s, ?_⟩
  intro hc
  have hmem : psi455 ∈ spanChars268 gamma455 := by
    rw [span_gamma455_eq_univ455]; exact Finset.mem_univ _
  have h := hc psi455 hmem psi455_ne_zero458
  rw [bohr_gamma455_two458, relCoeff_singleton_psi458,
    relCoeff_univ_psi458] at h
  simp only [sub_zero, norm_one] at h
  have hle : (((2 : ℝ) ^ s)⁻¹) ≤ 1 / 2 := by
    have h2s : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) hs
    have h := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 1) h2s
    rw [inv_eq_one_div]
    exact le_trans h (by norm_num)
  linarith [h, hle]

/-- **(a)+(b)+(c) ⇏ (d), at every `s ≥ 2`.** `ZMod 2`, `ρ=1/2`,
`B=W=X'=T={0}`: (a),(b),(c) hold, but the (d) sum is `1` (Sub456
`relBsum_gamma455`) while its bound is `2^{1-s} ≤ 1/2`. For this
datum's `OutSpanDev452` parameters (`ε=1/2`, `α=δB=1`) the needed
level is `s ≥ 3`, so (d) fails at every usable level. -/
theorem not_d471_zmod2_ge_two {s : ℕ} (hs : 2 ≤ s) :
    (LpSampling267 (Γ₀ := Finset.univ.image gamma455) (ρ := (1 / 2 : ℝ))
        (A := ({0} : Finset (ZMod 2))) (L := {0})
        2 (((2 : ℝ) ^ s)⁻¹) 1 C0268 (Dexp455 1 s) 1) ∧
    partB471 gamma455 {0} {0} {0} s ∧
    partC471 gamma455 (1 / 2 : ℝ) {0} s ∧
    ¬ partD471 gamma455 (1 / 2 : ℝ) {0} {0} s := by
  refine ⟨tuple458_of_proved268 1 s {0}, plain458_zmod2 s, ?_, ?_⟩
  · intro χ _ _
    rw [bohr_gamma455]
    have hnn : (0 : ℝ) ≤ (((2 : ℝ) ^ s)⁻¹) :=
      inv_nonneg.mpr (pow_nonneg (by norm_num) s)
    simpa using hnn
  · intro hd
    unfold partD471 at hd
    rw [relBsum_gamma455] at hd
    simp only [norm_one] at hd
    have hle : (((2 : ℝ) ^ s)⁻¹) ≤ 1 / 4 := by
      have h2s : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ s :=
        pow_le_pow_right₀ (by norm_num) hs
      have h := one_div_le_one_div_of_le
        (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2) h2s
      rw [inv_eq_one_div]
      exact le_trans h (by norm_num)
    have hcard : ((Fintype.card (ZMod 2) : ℝ) /
        Real.sqrt ((({0} : Finset (ZMod 2)).card : ℝ) *
          (({0} : Finset (ZMod 2)).card : ℝ))) = 2 := by
      simp [ZMod.card]
    rw [hcard] at hd
    linarith [hd, hle]

/-- Hence Sub456 `SamplerDefect455` (∀s (c)(d)) is false in general
(Sub456 `not_samplerDefect455_zmod2`). -/
theorem not_samplerDefect455471_zmod2 {K : ℝ} :
    ¬ SamplerDefect455 gamma455 (1 / 2) {0} {0} {0} K :=
  not_samplerDefect455_zmod2

/-- And `OutSpanDev452` itself is false unconditionally
(Sub456 `not_outSpanDev455_zmod2`): any corrected form must carry
extra datum hypotheses. -/
theorem not_outSpanDev471_zmod2 :
    ¬ @OutSpanDev452 (ZMod 2) _ _ _ :=
  not_outSpanDev455_zmod2

/-! ## §3. NuHat464: trivial singleton instance, transversal obstruction, good-shift averaging -/

theorem nuHat452_singleton471 (t : G) (χ : AddChar G ℂ) :
    nuHat452 ({t} : Finset G) χ = χ t := by
  simp [nuHat452]

/-- NuHat464 holds trivially for `R={0}` (ν̂ ≡ 1): no content without
coupling `R` to smoothed in-sum smallness (cf. §4). -/
theorem nuHat464_singleton_zero471 {W : Finset G}
    {Spec : Finset (AddChar G ℂ)} {θ : ℝ} (hθ : 0 ≤ θ)
    (hoff : ∀ χ ∉ Spec, ‖relCoeff264 W χ‖ ≤ θ) :
    NuHat464 ({0} : Finset G) W Spec 0 θ := by
  refine ⟨⟨0, by simp⟩, le_rfl, hθ, ?_, hoff⟩
  intro χ _
  rw [nuHat452_singleton471]
  simp

/-- In particular `NuHat464 {0} W univ 0 0` for every `W`. -/
theorem nuHat464_singleton_zero_univ471 {W : Finset G} :
    NuHat464 ({0} : Finset G) W Finset.univ 0 0 :=
  nuHat464_singleton_zero471 le_rfl (fun χ hχ => absurd (Finset.mem_univ χ) hχ)

/-- **Transversal obstruction (general):** `ν̂=0` on span (Sub453)
is the *opposite* of NuHat464's `ν̂≈1` on `Spec` whenever
`Spec` must contain a generator `γ i` with `‖rel_W(γ i)‖ ≥ 1-ρ`
(W ⊆ Bohr). Hence no `Spec` works for `R = trans452 γ` with
`eps_s < 1`, `θ < 1-ρ`. -/
theorem not_nuHat464_transversal471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ eps_s θ : ℝ} {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) (i : Fin r)
    (hγi : γ i ≠ 0) (hθ : θ < 1 - ρ) (heps : eps_s < 1)
    (Spec : Finset (AddChar G ℂ)) :
    ¬ NuHat464 (trans452 γ) W Spec eps_s θ := by
  rintro ⟨hR, -, -, hSpec, hoff⟩
  have hmem : γ i ∈ spanChars268 γ := gamma_mem_spanChars452 γ i
  have hν : nuHat452 (trans452 γ) (γ i) = 0 :=
    nuHat_trans452_eq_zero452 hmem hγi
  have hrel : 1 - ρ ≤ ‖relCoeff264 W (γ i)‖ :=
    one_sub_le_norm_relCoeff_gamma452 hW hWsub i
  by_cases hi : γ i ∈ Spec
  · have h := hSpec (γ i) hi
    rw [hν] at h
    simp only [zero_sub, norm_neg, norm_one] at h
    linarith [h, heps]
  · have h := hoff (γ i) hi
    linarith [h, hrel, hθ]

/-- Corollary form of the obstruction: NuHat464 forces
`‖ν̂_R χ‖ ≥ 1 - eps_s` at every `χ ∈ Spec` — incompatible with
transversal vanishing `ν̂_R χ = 0` when `eps_s < 1`. -/
theorem one_sub_eps_le_norm_nuHat_of_nuHat464471 {R W : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ : ℝ}
    (hNu : NuHat464 R W Spec eps_s θ) {χ : AddChar G ℂ} (hχ : χ ∈ Spec) :
    1 - eps_s ≤ ‖nuHat452 R χ‖ := by
  obtain ⟨_, _, _, hSpec, _⟩ := hNu
  have h := hSpec χ hχ
  have htri : ‖(1 : ℂ)‖ ≤ ‖nuHat452 R χ‖ + ‖(1 : ℂ) - nuHat452 R χ‖ := by
    have hadd := norm_add_le (nuHat452 R χ) ((1 : ℂ) - nuHat452 R χ)
    have heq : nuHat452 R χ + ((1 : ℂ) - nuHat452 R χ) = 1 := by ring
    rw [heq] at hadd
    exact hadd
  rw [norm_sub_rev] at htri
  simp only [norm_one] at htri
  linarith [h, htri]

/-- **Good-shift averaging (task (3) shape):** an average `ν̂²` bound
for singleton shifts over `S × Spec`,
`∑_{t∈S}∑_{χ∈Spec} ‖χ t - 1‖² ≤ |S|·C`, yields a single good shift
`t ∈ S` with `‖χ t - 1‖ ≤ √C` for all `χ ∈ Spec` simultaneously.
(Hypothesis is *not* supplied by `exists_good_shift_set`, whose
conclusion bounds physical `samplerE` moments; see report.) -/
theorem exists_good_shift_of_avg_sq471 {S : Finset G} (hS : S.Nonempty)
    {Spec : Finset (AddChar G ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (havg : (∑ t ∈ S, ∑ χ ∈ Spec, ‖χ t - 1‖ ^ 2) ≤ (S.card : ℝ) * C) :
    ∃ t ∈ S, ∀ χ ∈ Spec, ‖χ t - 1‖ ≤ Real.sqrt C := by
  classical
  by_contra hcon
  push_neg at hcon
  choose f hfmem hfgt using hcon
  have hterm : ∀ t ∈ S, C < ∑ χ ∈ Spec, ‖χ t - 1‖ ^ 2 := by
    intro t ht
    have h1 : (Real.sqrt C) ^ 2 < ‖f t ht t - 1‖ ^ 2 :=
      pow_lt_pow_left₀ (hfgt t ht) (Real.sqrt_nonneg C) (by norm_num)
    rw [Real.sq_sqrt hC] at h1
    refine lt_of_lt_of_le h1 ?_
    exact Finset.single_le_sum (f := fun χ => ‖χ t - 1‖ ^ 2)
      (fun χ _ => sq_nonneg (‖χ t - 1‖)) (hfmem t ht)
  have hlt : (∑ _t ∈ S, C) < ∑ t ∈ S, ∑ χ ∈ Spec, ‖χ t - 1‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hS hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith [havg, hlt]

/-- Good singleton ⇒ NuHat464: `ν̂_{{t}}(χ) = χ t`, so pointwise
closeness `‖χ t - 1‖ ≤ eps_s` on `Spec` is exactly NuHat464's first
Fourier clause for `R = {t}`. -/
theorem nuHat464_of_good_singleton471 {t : G} {W : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ : ℝ}
    (heps : 0 ≤ eps_s) (hθ : 0 ≤ θ)
    (hgood : ∀ χ ∈ Spec, ‖χ t - 1‖ ≤ eps_s)
    (hoff : ∀ χ ∉ Spec, ‖relCoeff264 W χ‖ ≤ θ) :
    NuHat464 ({t} : Finset G) W Spec eps_s θ := by
  refine ⟨⟨t, by simp⟩, heps, hθ, ?_, hoff⟩
  intro χ hχ
  rw [nuHat452_singleton471]
  exact hgood χ hχ

/-- Averaging ⇒ existence of a singleton smoothing finset satisfying
NuHat464 (at `eps_s = √C`). Choosing `Spec` = the `θ`-spectrum of
`W` makes `hoff` definitional; the average hypothesis is the missing
Fourier input (cf. §0 audit of `exists_good_shift_set`). -/
theorem exists_nuHat464_singleton_of_avg471 {S : Finset G}
    (hS : S.Nonempty) {W : Finset G} {Spec : Finset (AddChar G ℂ)}
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hoff : ∀ χ ∉ Spec, ‖relCoeff264 W χ‖ ≤ θ)
    (havg : (∑ t ∈ S, ∑ χ ∈ Spec, ‖χ t - 1‖ ^ 2) ≤ (S.card : ℝ) * C) :
    ∃ t ∈ S, NuHat464 ({t} : Finset G) W Spec (Real.sqrt C) θ := by
  obtain ⟨t, htS, htgood⟩ := exists_good_shift_of_avg_sq471 hS hC havg
  exact ⟨t, htS,
    nuHat464_of_good_singleton471 (Real.sqrt_nonneg C) hθ htgood hoff⟩

/-! ## §4. Smoothed corrected form: product bound + smoothed in-sum bound -/

/-- **Product bound (`ProdBound471`):** the pointwise estimate
Sub465's defect proof actually uses,
`‖ν̂_Rχ - 1‖·‖rel_Wχ‖ ≤ κ` for all `χ`. NuHat464 implies it at
`κ = eps_s + 2θ` (Sub465 `norm_nuHat_sub_one_mul_rel_le464`). -/
noncomputable def ProdBound471 (R W : Finset G) (κ : ℝ) : Prop :=
  ∀ χ : AddChar G ℂ, ‖nuHat452 R χ - 1‖ * ‖relCoeff264 W χ‖ ≤ κ

theorem prodBound_of_nuHat464471 {R W : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ : ℝ} (hW : W.Nonempty)
    (hNu : NuHat464 R W Spec eps_s θ) :
    ProdBound471 R W (eps_s + 2 * θ) :=
  fun χ => norm_nuHat_sub_one_mul_rel_le464 hNu hW χ

/-- Difference bound from the product bound (Sub465 §4 proof with
`ProdBound471` in place of NuHat464's conclusion):
`‖inSumSmooth_R - inSum‖ ≤ κ·(|G|/√(|T||X'|))`. -/
theorem norm_inSumSmooth_sub_inSum_le471 {r : ℕ}
    {γ : Fin r → AddChar G ℂ} {W X' T R : Finset G} {κ : ℝ}
    (hX' : X'.Nonempty) (hT : T.Nonempty) (hκ : 0 ≤ κ)
    (hProd : ProdBound471 R W κ) :
    ‖inSumSmooth464 γ R W X' T - inSum448 γ W X' T‖ ≤
      κ * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  have hdiffEq : inSumSmooth464 γ R W X' T - inSum448 γ W X' T =
      ∑ χ ∈ (spanChars268 γ).erase 0,
        (nuHat452 R χ - 1) * term448 W X' T χ := by
    unfold inSumSmooth464 inSum448
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  rw [hdiffEq]
  calc ‖∑ χ ∈ (spanChars268 γ).erase 0,
          (nuHat452 R χ - 1) * term448 W X' T χ‖
      ≤ ∑ χ ∈ (spanChars268 γ).erase 0,
          ‖(nuHat452 R χ - 1) * term448 W X' T χ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ χ ∈ (spanChars268 γ).erase 0,
          κ * (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul, norm_term448464]
        have heq : ‖nuHat452 R χ - 1‖ *
              (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖ *
                ‖relCoeff264 W χ‖) =
            (‖nuHat452 R χ - 1‖ * ‖relCoeff264 W χ‖) *
              (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (hProd χ)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = κ * (∑ χ ∈ (spanChars268 γ).erase 0,
          ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
        rw [Finset.mul_sum]
    _ ≤ κ * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hκ
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset 0 _).trans (Finset.subset_univ _)) ?_) ?_
        · intro χ _ _
          exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        · exact sum_norm_mul_norm_fourier_le hT hX'

/-- **Smoothed ⇒ unsmoothed in-sum bound:** product bound `κ` plus
smoothed bound `‖inSumSmooth_R‖ ≤ η·M` gives
`‖inSum448‖ ≤ (η+κ)·M`. -/
theorem inSum_norm_le_of_smooth471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {W X' T R : Finset G} {κ η : ℝ}
    (hX' : X'.Nonempty) (hT : T.Nonempty) (hκ : 0 ≤ κ)
    (hProd : ProdBound471 R W κ)
    (hsmooth : ‖inSumSmooth464 γ R W X' T‖ ≤
      η * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) :
    ‖inSum448 γ W X' T‖ ≤
      (η + κ) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  have hdiff := norm_inSumSmooth_sub_inSum_le471 (γ := γ) hX' hT hκ hProd
  have htri : ‖inSum448 γ W X' T‖ ≤
      ‖inSumSmooth464 γ R W X' T‖ +
        ‖inSumSmooth464 γ R W X' T - inSum448 γ W X' T‖ := by
    have heq : inSum448 γ W X' T =
        inSumSmooth464 γ R W X' T -
          (inSumSmooth464 γ R W X' T - inSum448 γ W X' T) := by ring
    calc ‖inSum448 γ W X' T‖
        = ‖inSumSmooth464 γ R W X' T -
            (inSumSmooth464 γ R W X' T - inSum448 γ W X' T)‖ :=
          congrArg Norm.norm heq
      _ ≤ ‖inSumSmooth464 γ R W X' T‖ +
            ‖inSumSmooth464 γ R W X' T - inSum448 γ W X' T‖ :=
          norm_sub_le _ _
  calc ‖inSum448 γ W X' T‖
      ≤ ‖inSumSmooth464 γ R W X' T‖ +
          ‖inSumSmooth464 γ R W X' T - inSum448 γ W X' T‖ := htri
    _ ≤ η * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) +
        κ * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
        add_le_add hsmooth hdiff
    _ = (η + κ) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by ring

/-- **Smoothed at-level OutSpanDev:** product bound `κ` + smoothed
bound `η` with `η+κ ≤ (ε/2)√(αδB)` ⇒ `OutSpanDev452` conclusion
at this datum. -/
theorem outspanDev471_at_level_of_smooth471 {r : ℕ}
    {γ : Fin r → AddChar G ℂ} {ε α δB κ η : ℝ} {W X' T R : Finset G}
    (hX' : X'.Nonempty) (hT : T.Nonempty) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hProd : ProdBound471 R W κ)
    (hsmooth : ‖inSumSmooth464 γ R W X' T‖ ≤
      η * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
    (hlevel : η + κ ≤ (ε / 2) * Real.sqrt (α * δB)) :
    ∃ η' : ℝ, 0 ≤ η' ∧ η' ≤ (ε / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 γ W X' T‖ ≤
        η' * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  refine ⟨η + κ, add_nonneg hη hκ, hlevel, ?_⟩
  rw [inSum452_eq_inSum448455]
  exact inSum_norm_le_of_smooth471 hX' hT hκ hProd hsmooth

/-- **Transversal smoothed sum vanishes exactly** (Sub453
`ν̂=0` on span∖0): `inSumSmooth464 γ (trans452 γ) W X' T = 0`. -/
theorem inSumSmooth_trans471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {W X' T : Finset G} :
    inSumSmooth464 γ (trans452 γ) W X' T = 0 := by
  unfold inSumSmooth464
  refine Finset.sum_eq_zero fun χ hχ => ?_
  have hχ0 : χ ≠ 0 := (Finset.mem_erase.mp hχ).1
  have hχspan : χ ∈ spanChars268 γ := (Finset.mem_erase.mp hχ).2
  rw [nuHat_trans452_eq_zero452 hχspan hχ0, zero_mul]

/-- **Incompatibility quantified:** for `R = trans452 γ` the product
bound forces `κ ≥ 1 - ρ` (`γ i` gives `‖0-1‖·‖rel_W(γ i)‖ =
‖rel_W(γ i)‖ ≥ 1-ρ`). So `inSum_norm_le_of_smooth471` with the
transversal yields only `‖inSum‖ ≤ κ·M` with `κ ≥ 1-ρ` — useless
at the needed level `κ ≪ 1`. The transversal kills the smoothed
sum (`η=0`) at the price of `κ≈1`; a singleton/checker smoothing
keeps `κ≈0` at the price `η = ‖inSum‖`. -/
theorem one_sub_le_kappa_trans471 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ κ : ℝ} {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) (i : Fin r)
    (hγi : γ i ≠ 0)
    (hProd : ProdBound471 (trans452 γ) W κ) :
    1 - ρ ≤ κ := by
  have hmem : γ i ∈ spanChars268 γ := gamma_mem_spanChars452 γ i
  have hν : nuHat452 (trans452 γ) (γ i) = 0 :=
    nuHat_trans452_eq_zero452 hmem hγi
  have h := hProd (γ i)
  rw [hν] at h
  simp only [zero_sub, norm_neg, norm_one, one_mul] at h
  have hrel : 1 - ρ ≤ ‖relCoeff264 W (γ i)‖ :=
    one_sub_le_norm_relCoeff_gamma452 hW hWsub i
  linarith [h, hrel]

/-! ## §5. Ledger: level `s ≤ 12000·H`, `log Dexp455 = O(H)`, RankStep/vol448 -/

theorem eps452_pos471 {k : ℕ} (hk : 2 ≤ k) : 0 < eps452 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold eps452
  exact one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hkposR 2))

theorem deltac452_pos471 {k : ℕ} (hk : 2 ≤ k) : 0 < deltac452 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold deltac452
  exact one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hkposR 3))

theorem eps452_le_one471 {k : ℕ} (hk : 2 ≤ k) : eps452 k ≤ 1 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold eps452
  rw [div_le_one (mul_pos (by norm_num) (pow_pos hkposR 2))]
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  linarith [h1]

theorem deltac452_le_one471 {k : ℕ} (hk : 2 ≤ k) : deltac452 k ≤ 1 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold deltac452
  rw [div_le_one (mul_pos (by norm_num) (pow_pos hkposR 3))]
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  linarith [h1]

theorem eps452_inv_eq471 {k : ℕ} :
    (eps452 k)⁻¹ = 9216 * (k : ℝ) ^ 2 := by
  unfold eps452
  rw [inv_div, div_one]

/-- **Level bound at produced parameters:** there is
`s ≤ 12000·H442 k` with `2·2^{-s} ≤ (eps452 k /2)√(α·δB)` for
`α = exp(-5000·H442 k)`, `δB = deltac452 k` (Sub450 depth:
`s = depth448(nu448 ε α δB) + 3 ≤ 11000·H + 3`). This is the
`s=O(H)` (in fact `s ≤ 12000·H`) level the corrected
`InSumBound471` hypothesis is needed at; it is an existence bound
for the level only — the in-sum bound itself at that `s` remains
the isolated input (§§1-4). -/
theorem exists_level471_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ s : ℕ, (s : ℝ) ≤ 12000 * H442 k ∧
      2 * (((2 : ℝ) ^ s)⁻¹) ≤
        (eps452 k / 2) * Real.sqrt
          (Real.exp (-(5000 * H442 k)) * deltac452 k) := by
  have hε := eps452_pos471 hk
  have hδ := deltac452_pos471 hk
  have hαpos : (0 : ℝ) < Real.exp (-(5000 * H442 k)) := Real.exp_pos _
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith [hH1]
  -- `exp(-5000H) ≤ deltac452 k`: `92160000·k³ ≤ exp(30H) ≤ exp(5000H)`.
  have hexp_le_delta : Real.exp (-(5000 * H442 k)) ≤ deltac452 k := by
    have hk3 : (k : ℝ) ^ 3 ≤ Real.exp (3 * H442 k) := by
      have hlogk : Real.log (k : ℝ) ≤ H442 k :=
        log_le_H442 (by omega : 1 ≤ k)
      have h3 : (3 : ℝ) * Real.log (k : ℝ) ≤ 3 * H442 k :=
        mul_le_mul_of_nonneg_left hlogk (by norm_num)
      have heq : (k : ℝ) ^ 3 = Real.exp (3 * Real.log (k : ℝ)) := by
        have h := Real.exp_log (show (0 : ℝ) < (k : ℝ) ^ 3 by positivity)
        rw [Real.log_pow] at h
        push_cast at h
        exact h.symm
      rw [heq]
      exact Real.exp_le_exp.mpr h3
    have h9216 : (92160000 : ℝ) ≤ Real.exp (27 * H442 k) := by
      have h27 : (27 : ℝ) * Real.log 2 ≤ 27 * H442 k := by
        calc (27 : ℝ) * Real.log 2 ≤ 27 * 1 :=
              mul_le_mul_of_nonneg_left log_two_le_one442 (by norm_num)
          _ = (27 : ℝ) * 1 := by ring
          _ ≤ 27 * H442 k :=
              mul_le_mul_of_nonneg_left hH1 (by norm_num)
          _ = 27 * H442 k := by ring
      have h2le : (2 : ℝ) ^ 27 ≤ Real.exp (27 * H442 k) := by
        have heq : (2 : ℝ) ^ 27 = Real.exp (27 * Real.log 2) := by
          have h := Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 27 by positivity)
          rw [Real.log_pow] at h
          push_cast at h
          exact h.symm
        rw [heq]
        exact Real.exp_le_exp.mpr h27
      have hnum : (92160000 : ℝ) ≤ (2 : ℝ) ^ 27 := by norm_num
      exact le_trans hnum h2le
    have hprod : (92160000 : ℝ) * (k : ℝ) ^ 3 ≤
        Real.exp (5000 * H442 k) := by
      calc (92160000 : ℝ) * (k : ℝ) ^ 3
          ≤ Real.exp (27 * H442 k) * Real.exp (3 * H442 k) :=
            mul_le_mul h9216 hk3 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (30 * H442 k) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (5000 * H442 k) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right (by norm_num) hHnn)
    unfold deltac452
    rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hkposR 3))]
    calc Real.exp (-(5000 * H442 k)) *
          (92160000 * (k : ℝ) ^ 3)
        ≤ Real.exp (-(5000 * H442 k)) * Real.exp (5000 * H442 k) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hdepth := depth448_nu_le448 hk hε (eps452_le_one471 hk)
    (le_of_eq (eps452_inv_eq471)) hαpos hδ
    (by
      rw [Real.exp_le_one_iff]
      linarith [hH1])
    (deltac452_le_one471 hk) le_rfl hexp_le_delta
  have hspec := depth448_spec
    (nu448_pos hε hαpos hδ)
  refine ⟨depth448 (nu448 (eps452 k) (Real.exp (-(5000 * H442 k)))
    (deltac452 k)) + 3, ?_, ?_⟩
  · have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
    push_cast
    linarith [hdepth, hH1]
  · set d := depth448 (nu448 (eps452 k) (Real.exp (-(5000 * H442 k)))
      (deltac452 k)) with hddef
    have heq : 2 * (((2 : ℝ) ^ (d + 3))⁻¹) =
        (2 * (1 / 2 : ℝ) ^ d) / 8 := by
      have hstep : ((2 : ℝ) ^ (d + 3))⁻¹ = (1 / 8) * (((2 : ℝ) ^ d)⁻¹) := by
        rw [pow_add, mul_inv]
        norm_num
        ring
      rw [hstep, div_pow, one_pow, one_div]
      ring
    rw [heq]
    have hnn : (0 : ℝ) ≤ eps452 k *
        Real.sqrt (Real.exp (-(5000 * H442 k)) * deltac452 k) :=
      mul_nonneg hε.le (Real.sqrt_nonneg _)
    have hνeq : nu448 (eps452 k) (Real.exp (-(5000 * H442 k)))
        (deltac452 k) / 8 =
        eps452 k * Real.sqrt (Real.exp (-(5000 * H442 k)) *
          deltac452 k) / 512 := by
      unfold nu448
      ring
    have hle : (2 * (1 / 2 : ℝ) ^ d) / 8 ≤
        eps452 k * Real.sqrt (Real.exp (-(5000 * H442 k)) *
          deltac452 k) / 512 := by
      rw [← hνeq]
      linarith [hspec]
    refine le_trans hle ?_
    linarith [hnn]

/-- **Sub317 log-density cost at level `s`:** for `K ≥ 1`,
`log Dexp455 K s ≤ log(C0268·2·log(2K)+1) + 2·s·log 2`
(`Dexp455 = C0268·2·log(2K)·4^s + 1`; `log` of it is `O(s)`).
At `s ≤ 12000·H` this is `≤ log(C0268·2·log(2K)+1) + 24000·H`
(`log_Dexp455_le471_of_level`). -/
theorem log_Dexp455_le471 {K : ℝ} (hK : 1 ≤ K) (s : ℕ) :
    Real.log (Dexp455 K s) ≤
      Real.log (C0268 * 2 * Real.log (2 * K) + 1) +
        2 * (s : ℝ) * Real.log 2 := by
  have hlognn : (0 : ℝ) ≤ Real.log (2 * K) :=
    Real.log_nonneg (by linarith [hK])
  have hA : (0 : ℝ) ≤ C0268 * 2 * Real.log (2 * K) :=
    mul_nonneg (mul_nonneg C0268_pos268.le (by norm_num)) hlognn
  have hB1 : (1 : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 :=
    one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hDeq : Dexp455 K s =
      (C0268 * 2 * Real.log (2 * K)) * ((2 : ℝ) ^ s) ^ 2 + 1 := by
    unfold Dexp455
    rw [div_eq_mul_inv, inv_pow, inv_inv]
    ring
  have hDpos : (0 : ℝ) < Dexp455 K s := by
    rw [hDeq]
    have := mul_nonneg hA (sq_nonneg ((2 : ℝ) ^ s))
    linarith [this]
  have hle : Dexp455 K s ≤
      (C0268 * 2 * Real.log (2 * K) + 1) * ((2 : ℝ) ^ s) ^ 2 := by
    rw [hDeq]
    nlinarith [hB1]
  have hA1pos : (0 : ℝ) < C0268 * 2 * Real.log (2 * K) + 1 := by linarith [hA]
  have hlogle := Real.log_le_log hDpos hle
  rw [Real.log_mul hA1pos.ne' (pow_ne_zero 2 (by norm_num : ((2 : ℝ) ^ s) ≠ 0))]
    at hlogle
  have hlogB : Real.log (((2 : ℝ) ^ s) ^ 2) =
      2 * (s : ℝ) * Real.log 2 := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlogB] at hlogle
  exact hlogle

/-- At the produced level `s ≤ 12000·H`, `log Dexp455 ≤ log(C0268·2·log(2K)+1) + 24000·H`. -/
theorem log_Dexp455_le471_of_level {k : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {s : ℕ} (hs : (s : ℝ) ≤ 12000 * H442 k) :
    Real.log (Dexp455 K s) ≤
      Real.log (C0268 * 2 * Real.log (2 * K) + 1) + 24000 * H442 k := by
  have h0 := log_Dexp455_le471 hK s
  have hlog2le : Real.log 2 ≤ 1 := log_two_le_one442
  have hHnn : (0 : ℝ) ≤ H442 k := by
    have := H442_ge_one k
    linarith
  have hterm : 2 * (s : ℝ) * Real.log 2 ≤ 24000 * H442 k := by
    have h1 : 2 * (s : ℝ) ≤ 24000 * H442 k := by linarith [hs]
    have h2 := mul_le_mul h1 hlog2le
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (by linarith [hHnn])
    calc 2 * (s : ℝ) * Real.log 2 = (2 * (s : ℝ)) * Real.log 2 := by ring
      _ ≤ (24000 * H442 k) * 1 := h2
      _ = 24000 * H442 k := by ring
  linarith [h0, hterm]

/-- `H442 k ≤ k¹²·H442 k⁵` for `k ≥ 2` (so the `24000·H` log-density
cost is absorbed by the `vol448` exponent `C448c·k¹²H⁵`, Sub450). -/
theorem H_le_k12H5_471 {k : ℕ} (hk : 2 ≤ k) :
    H442 k ≤ (k : ℝ) ^ 12 * (H442 k) ^ 5 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith [hH1]
  calc H442 k ≤ H442 k ^ 5 := by
        conv_lhs => rw [← pow_one (H442 k)]
        exact pow_le_pow_right₀ hH1 (by norm_num)
    _ ≤ (k : ℝ) ^ 12 * (H442 k) ^ 5 :=
        le_mul_of_one_le_left (pow_nonneg hHnn 5) (one_le_pow₀ hk1)

/-- Sub443/Sub450 rank wrapper: at `ε⁻¹ ≤ 9216k²`, `p ≤ 70000kH`,
`r ≤ 11000·H` (the depth of `exists_level471_le`), the A.5 moment
size `m ≤ 24000000·p·r²/ε+2` satisfies `RankStep442 C k (m:ℝ)` with
`C = 24000000·70000·11000²·9216+2` (Sub450 `rankstep448442`),
hence is absorbed by `vol448`'s `k¹²H⁵` exponent (Sub450).
Note the A5 `ε` here is the polynomial C2-scale parameter, *not*
`2^{-s}`: substituting `ε := 2^{-s}` would break `RankStep442`. -/
theorem rankstep471 {k : ℕ} {p : ℕ} {ε : ℝ} {r : ℕ}
    (hk : 2 ≤ k) (hp : 1 ≤ p) (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ))
    (hεinv : ε⁻¹ ≤ 9216 * (k : ℝ) ^ 2)
    (hp_le : (p : ℝ) ≤ 70000 * (k : ℝ) * H442 k)
    (hr_le : (r : ℝ) ≤ 11000 * H442 k) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
      RankStep442 (24000000 * 70000 * 11000 ^ 2 * 9216 + 2) k (m : ℝ) ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  rankstep448442 hk hp hε hr hεinv hp_le hr_le

#print axioms samplerDefect458_iff_bcd471
#print axioms nuHat464471_iff
#print axioms inSumBound_of_cd471
#print axioms outspanDev471_at_level_of_inSumBound471
#print axioms outspanDev471_of_inSumBound471
#print axioms outspanDev471_of_cd_all471
#print axioms not_c471_zmod2_ge_one
#print axioms not_d471_zmod2_ge_two
#print axioms not_nuHat464_transversal471
#print axioms one_sub_eps_le_norm_nuHat_of_nuHat464471
#print axioms exists_good_shift_of_avg_sq471
#print axioms exists_nuHat464_singleton_of_avg471
#print axioms norm_inSumSmooth_sub_inSum_le471
#print axioms inSum_norm_le_of_smooth471
#print axioms outspanDev471_at_level_of_smooth471
#print axioms inSumSmooth_trans471
#print axioms one_sub_le_kappa_trans471
#print axioms exists_level471_le
#print axioms log_Dexp455_le471_of_level
#print axioms H_le_k12H5_471
#print axioms rankstep471

end Erdos787Analytic.Sub471Sampler
