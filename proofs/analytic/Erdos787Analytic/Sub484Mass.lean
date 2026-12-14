import Erdos787Analytic.Sub477Equip
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub471Sampler
import Erdos787Analytic.Sub305L2Sampling
import Erdos787Analytic.BernsteinChang

/-!
# Sub482 — does `LpSampling267` Parseval-convert to out-of-span mass control?

Scratch only: `C:\Temp\opencode\sub482_mass.lean` (+ `.md` report).
Namespace `Erdos787Analytic.Sub484Mass`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub482_mass.lean` (retry once). No placeholders.

## (1) `LpSampling267` quoted exactly

`LpSampling267` (`Sub311SsP.lean:375-388`, copied as `LpSampling267482`
below, `lpSampling267482_iff` is `Iff.rfl`): for `0<C0`, `1≤K`, `2≤p`,
`0<epsp≤1`, `(bohrSet Γ₀ ρ).Nonempty`, `|A+bohrSet Γ₀ ρ|≤K|A|`,
`C0·p·kk²·log(2K)/epsp²+1≤Dexp`, there is a **shift set**
`T ⊆ bohrSet Γ₀ ρ`, nonempty, `exp(-Dexp)·|bohrSet Γ₀ ρ|≤|T|`, with
for all tuples `a b : Fin kk → G` in `T`,
`lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L) (x+∑j,(b j-a j)) -
 convExp (indFun263 A) (indFun263 L) x) p
 ≤ epsp^p·(|A|/|G|)^p·(|L|/|G|)`.
Proved at `C0=C0268=4096001` (`Sub317Sampling.lpSampling267_proved268`).
Role correction: `L` is an *arbitrary input* (no subset/Fourier hypothesis
at all in the statement); the sampler output is the shift set `T`.  There
is no hypothesis or conclusion bounding `rel_L` or `rel_T` pointwise.

## (2) Parseval conversion (proved, §1)

At `p=2, kk=1` the conclusion is the `L²` defect, and Parseval
(`l2sq262_eq_sum`, `fourierCoeff_translate_sub262`, `fourierCoeff_convExp`,
`Sub305.norm_fourierCoeff_ind_eq266`) gives exactly
`𝔼‖τ_t(1_A*1_L)-(1_A*1_L)‖²
 = (|A||L|/|G|²)² · Σ_χ ‖rel_Aχ‖²‖rel_Lχ‖²‖χt-1‖²` (`l2sq_conv482`),
hence the weighted bound `Σ_χ ‖rel_A‖²‖rel_L‖²‖χt-1‖² ≤ epsp²/(|L|/|G|)`
for every tuple shift `t=y-x`, `x,y∈T` (`exists_weighted_sum_le482`).
Weights are `‖χt-1‖²`: they **vanish** at `χt=1` (e.g. `χ∈spanΓ₀` with
`t` in a small Bohr set, but also any out-of-span `χ` constant on the
shift), so a single (or tuple) Parseval identity controls no individual
out-of-span coefficient and not `Σ_out‖rel_T‖‖rel_X'‖`.  In-tree audit
(`BernsteinChang.card_mul_sq_le_two_mul_log_of_dissociated`:
dissociated subsets of large spectrum only;
`SamplerAssembly.exists_good_shift_set`: physical `samplerE` moments only;
`Sub443Sampler.A5Pair442`: characters with `(1/2)≤‖rel_{T-s0}‖` satisfy
`‖γt-1‖≤ε√(α₁α₂)/64` on `Bohr(Γ∪Δ,ρ'')` — closeness, i.e.
`rel_{Bohr'}γ≈1` by `norm_rel_sub_one_le_of_char_close482`, the opposite
of out-of-span smallness) supplies no `‖rel_Lχ‖≤θ` out-of-span bound.
A singleton shift set already refutes it (`not_relClose_singleton482`).

## (3) Conditional theorem and the θ-price (§2)

`SamplerRelClose482 γ ρ L θ` states precisely
`|rel_L(χ) - 1_{spanΓ}(χ)·rel_{Bohr(Γ,ρ)}(χ)| ≤ θ` for all `χ`
(in-span clause + out-of-span clause `‖rel_Lχ‖≤θ`).
Then `sum_out_le482`: `Σ_{χ∉spanΓ}‖rel_Aχ‖‖rel_Lχ‖ ≤ θ·|G|/√|A|`
(Sub477 `sum_out_mul_le_aux476`, `Spec=∅`); with both `X',T` close,
`Σ_out‖rel_T‖‖rel_X'‖ ≤ θ·|G|/√|X'|` (`mass_le_both482`).
Prices (proved iff's): sharp Sub480 target
`Σ_out ≤ 16√(|W|/|X'|)` needs `θ ≤ 16√|W|/|G|`;
Sub477 equip half-budget `θ|G|/√|X'| ≤ (1/2)|G|/|B|` needs
`θ ≤ √|X'|/(2|B|)`, i.e. `θ²≤α_{X'}^B/(4|B|)`;
deviation target `Σ_out ≤ (|G|/|B|)(2/εs)` needs
`θ ≤ 2√|X'|/(|B|εs)`.

## (4) Numeric gap at `s≤12000H` (§3)

With achievable `θ=2^{-s}`, `s≤12000·H442 k` (Sub471
`exists_level471_le`; literal density cost is `Dexp455 K s =
C0268·2·log(2K)·4^s+1`, `log Dexp455 ≤ log(C0268·2·log(2K)+1)+24000H`
by `log_Dexp455_le471_of_level` — see report on the two accountings):
equip-half forces `log|B|≤24000H` (`log_B_le_of_theta_half482`),
sharp forces `log|G|≤24000H+8` (`log_N_le_of_theta_sharp482`), and the
deviation target with `εs=k^{-2}` forces
`log|B|≤24004H+2` (`log_B_le_of_theta_dev482`: the `k²` only adds
`4log k≤4H`).  All are `O(H)`, while the Config budget allows
`log|B|` up to `C·k^13·H^9`; eventually `C·k^13H^9 > A·H+B₀` for every
`C>0,A,B₀` (`eventually_linear_lt_budget482`).  Hence at near-maximal
`|B|` (resp. `|G|`) no `θ=2^{-s}`, `s≤12000H`, meets any of the three
prices — the deviation relaxation does **not** remove the `log|B|=O(H)`
barrier.  Verdict: **No** conversion from `LpSampling267` to the needed
mass control in tree; the conditional θ-assumption is strictly stronger
than anything proved, and even granted, its price is unaffordable at
`s≤12000H` for large Bohr sets.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub305L2Sampling
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub471Sampler
open Erdos787Analytic.Sub477Equip

namespace Erdos787Analytic.Sub484Mass

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/- Audit checks: the in-tree statements quoted in the header. -/
#check @Erdos787Analytic.Sub311SsP.LpSampling267
#check @Erdos787Analytic.Sub317Sampling.lpSampling267_proved268
#check @Erdos787Analytic.card_mul_sq_le_two_mul_log_of_dissociated
#check @Erdos787Analytic.exists_good_shift_set
#check @Erdos787Analytic.Sub443Sampler.A5Pair442
#check @Erdos787Analytic.Sub471Sampler.exists_level471_le
#check @Erdos787Analytic.Sub471Sampler.log_Dexp455_le471_of_level
#check @Erdos787Analytic.Sub477Equip.sum_out_mul_le_aux476
#check @Erdos787Analytic.Sub477Equip.theta_mul_le_half476

/-! ## §0. `LpSampling267` verbatim (Sub311SsP:375-388) -/

/-- **Verbatim copy** of `LpSampling267` (`Sub311SsP.lean:375-388`). -/
def LpSampling267482 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A L : Finset G}
    (p epsp K C0 Dexp : ℝ) (kk : ℕ) : Prop :=
  (0 : ℝ) < C0 → 1 ≤ K → 2 ≤ p → 0 < epsp → epsp ≤ 1 →
  (bohrSet Γ₀ ρ).Nonempty →
  ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ) →
  C0 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1 ≤ Dexp →
  ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
    Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
    ∀ a b : Fin kk → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
      lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L)
          (x + ∑ j, (b j - a j)) -
        convExp (indFun263 A) (indFun263 L) x) p ≤
        epsp ^ p * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ p) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))

/-- The copy is definitionally the in-tree statement. -/
theorem lpSampling267482_iff {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} {p epsp K C0 Dexp : ℝ} {kk : ℕ} :
    LpSampling267482 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
        p epsp K C0 Dexp kk ↔
      LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
        p epsp K C0 Dexp kk :=
  Iff.rfl

/-- **Sampler rel-close hypothesis (precise form):**
`|rel_L(χ) − 1_{spanΓ}(χ)·rel_{Bohr(Γ,ρ)}(χ)| ≤ θ` for all `χ`,
split as the in-span clause and the out-of-span clause `‖rel_Lχ‖≤θ`. -/
def SamplerRelClose482 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (L : Finset G) (θ : ℝ) : Prop :=
  L.Nonempty ∧
  (∀ χ ∈ spanChars268 γ,
    ‖relCoeff264 L χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤ θ) ∧
  (∀ χ : AddChar G ℂ, χ ∉ spanChars268 γ → ‖relCoeff264 L χ‖ ≤ θ)

/-! ## §1. Parseval conversion at `p=2, kk=1` -/

/-- **Parseval identity for the pair-convolution defect** (any shift `t`):
`𝔼‖τ_t(1_A*1_L)-(1_A*1_L)‖²
 = (|A||L|/|G|²)² Σ_χ ‖rel_Aχ‖²‖rel_Lχ‖²‖χt-1‖²`.
Weights are `‖χt-1‖²` — no span indicator appears. -/
theorem l2sq_conv482 {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    (t : G) :
    l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) =
      ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
          ‖ψ t - 1‖ ^ 2 := by
  classical
  rw [l2sq262_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hA' := norm_fourierCoeff_ind_eq266 hA ψ
  have hL' := norm_fourierCoeff_ind_eq266 hL ψ
  unfold relCoeff264
  simp only [fourierCoeff_translate_sub262, fourierCoeff_convExp, norm_mul,
    mul_pow, hA', hL']
  ring

/-- **Weighted bound from `LpSampling267` at `p=2, kk=1`** (proved instance
`lpSampling267_proved268` at `C0268`): there is a shift set
`Ť ⊆ Bohr(Γ₀,ρ)` of density `≥exp(-Dexp)|Bohr|` such that for every
`x y ∈ Ť`, `Σ_χ ‖rel_Aχ‖²‖rel_Lχ‖²‖χ(y-x)-1‖² ≤ epsp²/(|L|/|G|)`.
This is the *entire* Fourier content of the proved sampling theorem:
weights `‖χ(y-x)-1‖²` vanish when `χ(y-x)=1`. -/
theorem exists_weighted_sum_le482 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp K Dexp : ℝ} (hK : 1 ≤ K) (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    (hBne : (bohrSet Γ₀ ρ).Nonempty)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    (hbud : C0268 * 2 * (1 : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1 ≤ Dexp) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ x ∈ T, ∀ y ∈ T,
        (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            ‖ψ (y - x) - 1‖ ^ 2) ≤
          epsp ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha0 : (0 : ℝ) < (A.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hA) hN
  have hl0 : (0 : ℝ) < (L.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hL) hN
  obtain ⟨T, hTsub, hTne, hdens, hbound⟩ :=
    lpSampling267_proved268 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      2 epsp K Dexp 1 C0268_pos268 hK (by norm_num) he0 he1 hBne hdbl
      (by simpa using hbud)
  refine ⟨T, hTsub, hTne, hdens, fun x hx y hy => ?_⟩
  have hlp := hbound (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy)
  simp only [Fin.sum_univ_one] at hlp
  rw [lpAvgPow267_two267] at hlp
  simp only [Real.rpow_two] at hlp
  rw [l2sq_conv482 hA hL (y - x)] at hlp
  have hpos : (0 : ℝ) < ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
      ((L.card : ℝ) / (Fintype.card G : ℝ)))) ^ 2 := by positivity
  have heq : epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) /
        ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) =
      epsp ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
    field_simp [ha0.ne', hl0.ne']
  have hS : (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 *
        ‖relCoeff264 L ψ‖ ^ 2 * ‖ψ (y - x) - 1‖ ^ 2) ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) /
        ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) := by
    rw [le_div_iff₀ hpos, mul_comm]
    exact hlp
  exact le_trans hS (le_of_eq heq)

/-- A5Pair442 closeness direction (formalised): if `‖χt-1‖≤δ` on `B'` then
`‖rel_{B'}χ-1‖≤δ` — characters close to `1` on a set have relative
coefficient close to `1` there, the opposite of out-of-span smallness. -/
theorem norm_rel_sub_one_le_of_char_close482 {B' : Finset G} (hB' : B'.Nonempty)
    {χ : AddChar G ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ t ∈ B', ‖χ t - 1‖ ≤ δ) :
    ‖relCoeff264 B' χ - 1‖ ≤ δ := by
  classical
  have hB0 : (0 : ℝ) < (B'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB'
  have hBc : ((B'.card : ℂ)) ≠ 0 := by exact_mod_cast hB0.ne'
  have hBeq : relCoeff264 B' χ - 1 =
      ((B'.card : ℂ))⁻¹ * ∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1) := by
    have hsum1 : (∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1)) =
        (∑ t ∈ B', (starRingEnd ℂ) (χ t)) - (B'.card : ℂ) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [relCoeff264_apply442 hB', hsum1, mul_sub, inv_mul_cancel₀ hBc]
  rw [hBeq, norm_mul]
  have hnorminv : ‖((B'.card : ℂ))⁻¹‖ = ((B'.card : ℝ))⁻¹ := by simp
  rw [hnorminv]
  calc ((B'.card : ℝ))⁻¹ * ‖∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1)‖
      ≤ ((B'.card : ℝ))⁻¹ * ∑ t ∈ B', ‖(starRingEnd ℂ) (χ t) - 1‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hB0.le)
    _ ≤ ((B'.card : ℝ))⁻¹ * ∑ _t ∈ B', δ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hB0.le)
        refine Finset.sum_le_sum fun t ht => ?_
        have h1 : ‖(starRingEnd ℂ) (χ t) - 1‖ = ‖χ t - 1‖ := by
          have he : (starRingEnd ℂ) (χ t) - 1 =
              (starRingEnd ℂ) (χ t - 1) := by simp [map_sub]
          rw [he, Complex.norm_conj]
        rw [h1]; exact hclose t ht
    _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hB0.ne', one_mul]

/-- **Singleton obstruction:** `{0}` (allowed as a shift set once
`Dexp ≥ log|Bohr|`) has `rel_{{0}} ≡ 1`, so `SamplerRelClose482` at any
`θ<1` fails whenever an out-of-span character exists.  Density of a
sampler set alone gives no out-of-span θ. -/
theorem not_relClose_singleton482 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ θ : ℝ}
    (hout : ∃ χ : AddChar G ℂ, χ ∉ spanChars268 γ) (hθ : θ < 1) :
    ¬ SamplerRelClose482 γ ρ ({0} : Finset G) θ := by
  obtain ⟨χ, hχ⟩ := hout
  intro hclose
  have h1 := hclose.2.2 χ hχ
  rw [Erdos787Analytic.Sub473Coset.relCoeff_singleton471 χ] at h1
  simp only [norm_one] at h1
  linarith

/-! ## §2. Conditional mass bound from a sampler rel-close hypothesis -/

/-- **One-sided mass bound:** if `L` is rel-close at `θ` out-of-span, then
`Σ_{χ∉spanΓ}‖rel_Aχ‖‖rel_Lχ‖ ≤ θ·|G|/√|A|` (Sub477 aux, `Spec=∅, S=0`). -/
theorem sum_out_le482 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hclose : SamplerRelClose482 γ ρ L θ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 A χ‖ * ‖relCoeff264 L χ‖) ≤
      θ * ((Fintype.card G : ℝ) / Real.sqrt (A.card : ℝ)) := by
  classical
  have h := sum_out_mul_le_aux476 (A := A) (B := L)
    (Spec := (∅ : Finset (AddChar G ℂ))) (S := 0) hA hL hθ (by simp)
    (fun χ hχout _ => hclose.2.2 χ hχout)
  simpa using h

/-- **Both-orientations mass bound** (both produced sets rel-close):
`Σ_out‖rel_T‖‖rel_X'‖ ≤ θ·|G|/√|X'|` and `≤ θ·|G|/√|T|`. -/
theorem mass_le_both482 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {X' T : Finset G} {θ : ℝ} (hθ : 0 ≤ θ)
    (hX' : SamplerRelClose482 γ ρ X' θ) (hT : SamplerRelClose482 γ ρ T θ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
        θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ)) ∧
      (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
        θ * ((Fintype.card G : ℝ) / Real.sqrt (T.card : ℝ)) := by
  classical
  have h1 := sum_out_le482 (A := X') (L := T) hX'.1 hT.1 hθ hT
  have h2 := sum_out_le482 (A := T) (L := X') hT.1 hX'.1 hθ hX'
  have hcomm : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) =
      (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 X' χ‖ * ‖relCoeff264 T χ‖) :=
    Finset.sum_congr rfl fun χ _ => mul_comm _ _
  exact ⟨by rwa [hcomm], h2⟩

/-- **Sharp (Sub480) price, scalar iff:** for positive `N,W,Xc`,
`θ·(N/√Xc) ≤ 16√(W/Xc) ↔ θ ≤ 16√W/N`
(note `√(W/Xc)=√(α_W/α_X')` for `α_W=W/B, α_X'=Xc/B`). -/
theorem theta_le_sharp482 {θ N W Xc : ℝ} (hN : 0 < N) (hW : 0 ≤ W)
    (hX : 0 < Xc) :
    θ * (N / Real.sqrt Xc) ≤ 16 * Real.sqrt (W / Xc) ↔
      θ ≤ 16 * Real.sqrt W / N := by
  have hs : (0 : ℝ) < Real.sqrt Xc := Real.sqrt_pos.mpr hX
  rw [Real.sqrt_div hW]
  have e1 : θ * (N / Real.sqrt Xc) = (θ * N) / Real.sqrt Xc := by ring
  have e2 : (16 : ℝ) * (Real.sqrt W / Real.sqrt Xc) =
      (16 * Real.sqrt W) / Real.sqrt Xc := by ring
  rw [e1, e2, div_le_div_iff_of_pos_right hs, le_div_iff₀ hN]

/-- **Equip (Sub477) full price, scalar iff:** `θ·(N/√Xc) ≤ N/B ↔ θ≤√Xc/B`
(half-budget version is Sub477 `theta_mul_le_half476`). -/
theorem theta_le_equip482 {θ N B Xc : ℝ} (hN : 0 < N) (hB : 0 < B)
    (hX : 0 < Xc) :
    θ * (N / Real.sqrt Xc) ≤ N / B ↔ θ ≤ Real.sqrt Xc / B := by
  have hs : (0 : ℝ) < Real.sqrt Xc := Real.sqrt_pos.mpr hX
  have hpos : (0 : ℝ) < N / Real.sqrt Xc := div_pos hN hs
  have e2 : N / B = (Real.sqrt Xc / B) * (N / Real.sqrt Xc) := by
    field_simp [hs.ne']
  rw [e2, mul_le_mul_iff_left₀ hpos]

/-- **Deviation price, scalar iff:**
`θ·(N/√Xc) ≤ (N/B)(2/εs) ↔ θ≤2√Xc/(B·εs)`. -/
theorem theta_le_dev482 {θ N B Xc εs : ℝ} (hN : 0 < N) (hB : 0 < B)
    (hX : 0 < Xc) (hε : 0 < εs) :
    θ * (N / Real.sqrt Xc) ≤ (N / B) * (2 / εs) ↔
      θ ≤ 2 * Real.sqrt Xc / (B * εs) := by
  have hs : (0 : ℝ) < Real.sqrt Xc := Real.sqrt_pos.mpr hX
  have hpos : (0 : ℝ) < N / Real.sqrt Xc := div_pos hN hs
  have e2 : (N / B) * (2 / εs) =
      (2 * Real.sqrt Xc / (B * εs)) * (N / Real.sqrt Xc) := by
    field_simp [hs.ne', hB.ne', hε.ne']
  rw [e2, mul_le_mul_iff_left₀ hpos]

/-- **Sharp target from rel-close + price:** both sets rel-close at `θ`
and `θ≤16√|W|/|G|` give `Σ_out‖rel_T‖‖rel_X'‖ ≤ 16√(|W|/|X'|)`
(the `C=16` Sub480 target, `√(|W|/|X'|)=√(α_W/α_X')`). -/
theorem mass_sharp_of_relClose482 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} (hW : W.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ)
    (hX' : SamplerRelClose482 γ ρ X' θ) (hT : SamplerRelClose482 γ ρ T θ)
    (hprice : θ ≤ 16 * Real.sqrt (W.card : ℝ) / (Fintype.card G : ℝ)) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      16 * Real.sqrt ((W.card : ℝ) / (X'.card : ℝ)) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hX0 : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'.1
  have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have hmass := (mass_le_both482 hθ hX' hT).1
  refine le_trans hmass ?_
  exact (theta_le_sharp482 hN hW0 hX0).mpr hprice

/-- **Equip target from rel-close + half price:** `θ≤√|X'|/(2|B|)` gives
`Σ_out ≤ (1/2)(|G|/|B|) ≤ |G|/|B|` (Sub477 `D≤|G|/|B|`). -/
theorem mass_equip_of_relClose482 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {X' T : Finset G} {θ : ℝ} (hθ : 0 ≤ θ)
    (hBne : (bohrSet (Finset.univ.image γ) ρ).Nonempty)
    (hX' : SamplerRelClose482 γ ρ X' θ) (hT : SamplerRelClose482 γ ρ T θ)
    (hprice : θ ≤ Real.sqrt (X'.card : ℝ) /
      (2 * (bohrSet (Finset.univ.image γ) ρ).card : ℝ)) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hX0 : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'.1
  have hB0 : (0 : ℝ) < ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hmass := (mass_le_both482 hθ hX' hT).1
  have hhalf : θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ)) ≤
      (1 / 2) * ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) :=
    (theta_mul_le_half476 hN hB0 hX0).mpr hprice
  refine le_trans hmass (le_trans hhalf ?_)
  have hpos : (0 : ℝ) ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hN.le hB0.le
  linarith [hpos]

/-- **Deviation mass target from rel-close + price** (general `εs>0`):
`θ≤2√|X'|/(|B|εs)` gives `Σ_out ≤ (|G|/|B|)·(2/εs)`.  At
`εs=(k²)⁻¹` the price is `θ≤2k²√|X'|/|B|` (cf. gap `dev_gap482`). -/
theorem mass_dev_of_relClose482 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {X' T : Finset G} {θ εs : ℝ} (hθ : 0 ≤ θ) (hε : 0 < εs)
    (hBne : (bohrSet (Finset.univ.image γ) ρ).Nonempty)
    (hX' : SamplerRelClose482 γ ρ X' θ) (hT : SamplerRelClose482 γ ρ T θ)
    (hprice : θ ≤ 2 * Real.sqrt (X'.card : ℝ) /
      (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) * εs)) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (2 / εs) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hX0 : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'.1
  have hB0 : (0 : ℝ) < ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hmass := (mass_le_both482 hθ hX' hT).1
  refine le_trans hmass ?_
  exact (theta_le_dev482 hN hB0 hX0 hε).mpr hprice

/-! ## §3. Numeric gap at `s ≤ 12000·H` -/

theorem pow_two_inv_ge_exp482 {k : ℕ} {s : ℕ}
    (hs : (s : ℝ) ≤ 12000 * H442 k) :
    Real.exp (-(12000 * H442 k)) ≤ (((2 : ℝ) ^ s)⁻¹) := by
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one442
  have hsnn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hle : (s : ℝ) * Real.log 2 ≤ 12000 * H442 k := by
    calc (s : ℝ) * Real.log 2 ≤ (s : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2 hsnn
      _ = (s : ℝ) := mul_one _
      _ ≤ 12000 * H442 k := hs
  have h2s : (2 : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log 2) := by
    have h := Real.exp_nat_mul (Real.log 2) s
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    exact h.symm
  rw [h2s, Real.exp_neg]
  have hinv := one_div_le_one_div_of_le (Real.exp_pos ((s : ℝ) * Real.log 2))
    (Real.exp_le_exp.mpr hle)
  simpa [one_div] using hinv

/-- Equip-half gap: `θ=2^{-s}`, `s≤12000H`, `θ≤√Xc/(2B)`, `Xc≤B`
force `log B ≤ 24000·H`. -/
theorem log_B_le_of_theta_half482 {k : ℕ} {B Xc θ : ℝ} {s : ℕ}
    (hB : 0 < B) (hX : 0 < Xc) (hXB : Xc ≤ B)
    (hs : (s : ℝ) ≤ 12000 * H442 k) (hθdef : θ = (((2 : ℝ) ^ s)⁻¹))
    (hθ : θ ≤ Real.sqrt Xc / (2 * B)) :
    Real.log B ≤ 24000 * H442 k := by
  have hsB : (0 : ℝ) < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hsqrt : Real.sqrt Xc ≤ Real.sqrt B := Real.sqrt_le_sqrt hXB
  have hhalf : Real.sqrt Xc / (2 * B) ≤ 1 / (2 * Real.sqrt B) := by
    have e : Real.sqrt B / (2 * B) = 1 / (2 * Real.sqrt B) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc Real.sqrt B * (2 * Real.sqrt B) = 2 * (Real.sqrt B * Real.sqrt B) := by ring
        _ = 1 * (2 * B) := by rw [Real.mul_self_sqrt hB.le]; ring
    calc Real.sqrt Xc / (2 * B) ≤ Real.sqrt B / (2 * B) :=
          div_le_div_of_nonneg_right hsqrt (mul_nonneg (by norm_num) hB.le)
      _ = 1 / (2 * Real.sqrt B) := e
  have hge := pow_two_inv_ge_exp482 (k := k) hs
  rw [← hθdef] at hge
  have hle : Real.exp (-(12000 * H442 k)) ≤ 1 / (2 * Real.sqrt B) :=
    le_trans hge (le_trans hθ hhalf)
  have hsqrtle : Real.sqrt B ≤ Real.exp (12000 * H442 k) := by
    have hpos2 : (0 : ℝ) < 2 * Real.sqrt B := by positivity
    have h1 : Real.exp (-(12000 * H442 k)) * (2 * Real.sqrt B) ≤ 1 :=
      (le_div_iff₀ hpos2).mp hle
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (12000 * H442 k)).le
    rw [Real.exp_neg] at hmul
    have heq : (Real.exp (12000 * H442 k))⁻¹ * (2 * Real.sqrt B) *
        Real.exp (12000 * H442 k) = 2 * Real.sqrt B := by
      field_simp [(Real.exp_pos _).ne']
    rw [heq, one_mul] at hmul
    have hexp := Real.exp_pos (12000 * H442 k)
    linarith [hmul, hexp]
  have hBle : B ≤ Real.exp (24000 * H442 k) := by
    have hsq : B = (Real.sqrt B) ^ 2 := (Real.sq_sqrt hB.le).symm
    rw [hsq]
    calc (Real.sqrt B) ^ 2 ≤ (Real.exp (12000 * H442 k)) ^ 2 :=
          pow_le_pow_left₀ hsB.le hsqrtle 2
      _ = Real.exp (24000 * H442 k) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc Real.log B ≤ Real.log (Real.exp (24000 * H442 k)) :=
        Real.log_le_log hB hBle
    _ = 24000 * H442 k := Real.log_exp _

/-- Sharp gap: `θ=2^{-s}`, `s≤12000H`, `θ≤16√W/N`, `W≤N` force
`log N ≤ 24000·H+8`. -/
theorem log_N_le_of_theta_sharp482 {k : ℕ} {N W θ : ℝ} {s : ℕ}
    (hN : 0 < N) (hW : 0 < W) (hWN : W ≤ N)
    (hs : (s : ℝ) ≤ 12000 * H442 k) (hθdef : θ = (((2 : ℝ) ^ s)⁻¹))
    (hθ : θ ≤ 16 * Real.sqrt W / N) :
    Real.log N ≤ 24000 * H442 k + 8 := by
  have hsN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsqrt : Real.sqrt W ≤ Real.sqrt N := Real.sqrt_le_sqrt hWN
  have hle16 : 16 * Real.sqrt W / N ≤ 16 / Real.sqrt N := by
    have e : 16 * Real.sqrt N / N = 16 / Real.sqrt N := by
      rw [div_eq_div_iff hN.ne' hsN.ne']
      calc 16 * Real.sqrt N * Real.sqrt N = 16 * (Real.sqrt N * Real.sqrt N) := by ring
        _ = 16 * N := by rw [Real.mul_self_sqrt hN.le]
    calc 16 * Real.sqrt W / N ≤ 16 * Real.sqrt N / N :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hN.le
      _ = 16 / Real.sqrt N := e
  have hge := pow_two_inv_ge_exp482 (k := k) hs
  rw [← hθdef] at hge
  have hle : Real.exp (-(12000 * H442 k)) ≤ 16 / Real.sqrt N :=
    le_trans hge (le_trans hθ hle16)
  have hsqrtle : Real.sqrt N ≤ 16 * Real.exp (12000 * H442 k) := by
    have h1 : Real.exp (-(12000 * H442 k)) * Real.sqrt N ≤ 16 :=
      (le_div_iff₀ hsN).mp hle
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (12000 * H442 k)).le
    rw [Real.exp_neg] at hmul
    have heq : (Real.exp (12000 * H442 k))⁻¹ * Real.sqrt N *
        Real.exp (12000 * H442 k) = Real.sqrt N := by
      field_simp [(Real.exp_pos _).ne']
    rw [heq] at hmul
    exact hmul
  have hNle : N ≤ 256 * Real.exp (24000 * H442 k) := by
    have hsq : N = (Real.sqrt N) ^ 2 := (Real.sq_sqrt hN.le).symm
    rw [hsq]
    calc (Real.sqrt N) ^ 2 ≤ (16 * Real.exp (12000 * H442 k)) ^ 2 :=
          pow_le_pow_left₀ hsN.le hsqrtle 2
      _ = 256 * Real.exp (24000 * H442 k) := by
          have hexp2 : (Real.exp (12000 * H442 k)) ^ 2 =
              Real.exp (24000 * H442 k) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [mul_pow, hexp2]; ring
  have hlog256 : Real.log (256 : ℝ) ≤ 8 := by
    have e : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    rw [e, Real.log_pow]
    have h2 := log_two_le_one442
    push_cast; linarith
  calc Real.log N ≤ Real.log (256 * Real.exp (24000 * H442 k)) :=
        Real.log_le_log hN hNle
    _ = Real.log 256 + 24000 * H442 k := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 24000 * H442 k + 8 := by linarith [hlog256]

/-- Deviation gap (`εs=k⁻²`): `θ=2^{-s}`, `s≤12000H`,
`θ≤2k²√Xc/B`, `Xc≤B`, `k≥1` force `log B ≤ 24004·H+2`
(the `k²` costs only `4log k ≤ 4H`). -/
theorem log_B_le_of_theta_dev482 {k : ℕ} (hk : 1 ≤ k) {B Xc θ : ℝ} {s : ℕ}
    (hB : 0 < B) (hX : 0 < Xc) (hXB : Xc ≤ B)
    (hs : (s : ℝ) ≤ 12000 * H442 k) (hθdef : θ = (((2 : ℝ) ^ s)⁻¹))
    (hθ : θ ≤ 2 * (k : ℝ) ^ 2 * Real.sqrt Xc / B) :
    Real.log B ≤ 24004 * H442 k + 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsB : (0 : ℝ) < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hsqrt : Real.sqrt Xc ≤ Real.sqrt B := Real.sqrt_le_sqrt hXB
  have hle2 : 2 * (k : ℝ) ^ 2 * Real.sqrt Xc / B ≤
      2 * (k : ℝ) ^ 2 / Real.sqrt B := by
    have e : (2 * (k : ℝ) ^ 2 * Real.sqrt B) / B = 2 * (k : ℝ) ^ 2 / Real.sqrt B := by
      rw [div_eq_div_iff hB.ne' hsB.ne']
      calc 2 * (k : ℝ) ^ 2 * Real.sqrt B * Real.sqrt B =
            2 * (k : ℝ) ^ 2 * (Real.sqrt B * Real.sqrt B) := by ring
        _ = 2 * (k : ℝ) ^ 2 * B := by rw [Real.mul_self_sqrt hB.le]
    calc 2 * (k : ℝ) ^ 2 * Real.sqrt Xc / B ≤ 2 * (k : ℝ) ^ 2 * Real.sqrt B / B :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hB.le
      _ = 2 * (k : ℝ) ^ 2 / Real.sqrt B := e
  have hge := pow_two_inv_ge_exp482 (k := k) hs
  rw [← hθdef] at hge
  have hle : Real.exp (-(12000 * H442 k)) ≤ 2 * (k : ℝ) ^ 2 / Real.sqrt B :=
    le_trans hge (le_trans hθ hle2)
  have hsqrtle : Real.sqrt B ≤ 2 * (k : ℝ) ^ 2 * Real.exp (12000 * H442 k) := by
    have h1 : Real.exp (-(12000 * H442 k)) * Real.sqrt B ≤ 2 * (k : ℝ) ^ 2 :=
      (le_div_iff₀ hsB).mp hle
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (12000 * H442 k)).le
    rw [Real.exp_neg] at hmul
    have heq : (Real.exp (12000 * H442 k))⁻¹ * Real.sqrt B *
        Real.exp (12000 * H442 k) = Real.sqrt B := by
      field_simp [(Real.exp_pos _).ne']
    rw [heq] at hmul
    calc Real.sqrt B ≤ (2 * (k : ℝ) ^ 2) * Real.exp (12000 * H442 k) := hmul
      _ = 2 * (k : ℝ) ^ 2 * Real.exp (12000 * H442 k) := by ring
  have hBle : B ≤ (4 * (k : ℝ) ^ 4) * Real.exp (24000 * H442 k) := by
    have hsq : B = (Real.sqrt B) ^ 2 := (Real.sq_sqrt hB.le).symm
    rw [hsq]
    calc (Real.sqrt B) ^ 2 ≤ (2 * (k : ℝ) ^ 2 * Real.exp (12000 * H442 k)) ^ 2 :=
          pow_le_pow_left₀ hsB.le hsqrtle 2
      _ = (4 * (k : ℝ) ^ 4) * Real.exp (24000 * H442 k) := by
          have hexp2 : (Real.exp (12000 * H442 k)) ^ 2 =
              Real.exp (24000 * H442 k) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [mul_pow, mul_pow, hexp2]; ring
  have hlogk : Real.log (k : ℝ) ≤ H442 k := log_le_H442 hk
  have hlog4k : Real.log (4 * (k : ℝ) ^ 4) ≤ 4 * H442 k + 2 := by
    have e : Real.log (4 * (k : ℝ) ^ 4) = Real.log 4 + 4 * Real.log (k : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hkpos.ne'), Real.log_pow]
      push_cast; ring
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have e4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [e4, Real.log_pow]
      have h2 := log_two_le_one442
      push_cast; linarith
    rw [e]; linarith [hlogk, hlog4]
  calc Real.log B ≤ Real.log ((4 * (k : ℝ) ^ 4) * Real.exp (24000 * H442 k)) :=
        Real.log_le_log hB hBle
    _ = Real.log (4 * (k : ℝ) ^ 4) + 24000 * H442 k := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 24004 * H442 k + 2 := by linarith [hlog4k]

/-- **Eventual domination:** for every `C>0` and reals `A,B₀`,
`A·H+B₀ < C·k¹³·H⁹` eventually (`H=H442 k ≥ 1`, `k¹³≥k`, `H⁹≥H`). -/
theorem eventually_linear_lt_budget482 {C A B₀ : ℝ} (hC : 0 < C) :
    ∃ k0 : ℕ, ∀ k ≥ k0, A * H442 k + B₀ < C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|A| + |B₀| + 1) / C)
  refine ⟨max n 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right n 1) hk
  have hkn : n ≤ k := le_trans (le_max_left n 1) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hCk : |A| + |B₀| + 1 < C * (k : ℝ) := by
    have h1 : ((|A| + |B₀| + 1) / C) < (k : ℝ) := by
      refine lt_of_lt_of_le hn ?_
      exact_mod_cast hkn
    have h2 := (div_lt_iff₀ hC).mp h1
    linarith [h2]
  have hk13 : (k : ℝ) ≤ (k : ℝ) ^ 13 := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ 13 := pow_le_pow_right₀ hk1R (by norm_num)
  have hH9 : H442 k ≤ (H442 k) ^ 9 := by
    calc H442 k = (H442 k) ^ 1 := (pow_one _).symm
      _ ≤ (H442 k) ^ 9 := pow_le_pow_right₀ hH1 (by norm_num)
  have hRhs : C * (k : ℝ) * H442 k ≤ C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
    calc C * (k : ℝ) * H442 k ≤ C * (k : ℝ) ^ 13 * H442 k := by
          apply mul_le_mul_of_nonneg_right _ hHnn
          exact mul_le_mul_of_nonneg_left hk13 hC.le
      _ ≤ C * (k : ℝ) ^ 13 * (H442 k) ^ 9 :=
          mul_le_mul_of_nonneg_left hH9 (by positivity)
  have hLhs : A * H442 k + B₀ ≤ (|A| + |B₀|) * H442 k := by
    have hA1 : A * H442 k ≤ |A| * H442 k :=
      mul_le_mul_of_nonneg_right (le_abs_self A) hHnn
    have hB1 : B₀ ≤ |B₀| * H442 k := by
      calc B₀ ≤ |B₀| := le_abs_self B₀
        _ ≤ |B₀| * H442 k := le_mul_of_one_le_right (abs_nonneg B₀) hH1
    calc A * H442 k + B₀ ≤ |A| * H442 k + |B₀| * H442 k := add_le_add hA1 hB1
      _ = (|A| + |B₀|) * H442 k := by ring
  have hmid : (|A| + |B₀|) * H442 k < C * (k : ℝ) * H442 k := by
    have hlt : |A| + |B₀| < C * (k : ℝ) := by linarith [hCk]
    exact mul_lt_mul_of_pos_right hlt (H442_pos k)
  linarith [hLhs, hmid, hRhs]

/-- **Combined gap (equip-half):** eventually in `k`, any
`θ=2^{-s}` with `s≤12000H` meeting the Sub477 half-price forces
`log|B| < C·k¹³H⁹` for the given `C>0` — so at saturation
`log|B| ≥ C·k¹³H⁹` the price is unattainable at that level. -/
theorem equip_half_gap482 {C : ℝ} (hC : 0 < C) :
    ∃ k0 : ℕ, ∀ k ≥ k0, ∀ {B Xc θ : ℝ} {s : ℕ},
      0 < B → 0 < Xc → Xc ≤ B → (s : ℝ) ≤ 12000 * H442 k →
      θ = (((2 : ℝ) ^ s)⁻¹) → θ ≤ Real.sqrt Xc / (2 * B) →
      Real.log B < C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
  obtain ⟨k0, hk0⟩ := eventually_linear_lt_budget482 (C := C) (A := 24000) (B₀ := 0) hC
  refine ⟨k0, fun k hk B Xc θ s hB hX hXB hs hθdef hθ => ?_⟩
  have hlog := log_B_le_of_theta_half482 hB hX hXB hs hθdef hθ
  have hbud := hk0 k hk
  simp only [mul_zero, add_zero] at hbud
  linarith [hlog, hbud]

/-- **Combined gap (deviation, `εs=k⁻²`):** eventually, any
`θ=2^{-s}`, `s≤12000H`, meeting the deviation price
`θ≤2k²√Xc/B` forces `log|B| < C·k¹³H⁹`.  The `εs=k⁻²` relaxation
adds only `O(H)` to the log-barrier. -/
theorem dev_gap482 {C : ℝ} (hC : 0 < C) :
    ∃ k0 : ℕ, ∀ k ≥ max k0 1, ∀ {B Xc θ : ℝ} {s : ℕ},
      0 < B → 0 < Xc → Xc ≤ B → (s : ℝ) ≤ 12000 * H442 k →
      θ = (((2 : ℝ) ^ s)⁻¹) → θ ≤ 2 * (k : ℝ) ^ 2 * Real.sqrt Xc / B →
      Real.log B < C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
  obtain ⟨k0, hk0⟩ := eventually_linear_lt_budget482 (C := C) (A := 24004) (B₀ := 2) hC
  refine ⟨k0, fun k hk B Xc θ s hB hX hXB hs hθdef hθ => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have hlog := log_B_le_of_theta_dev482 hk1 hB hX hXB hs hθdef hθ
  have hbud := hk0 k (le_trans (le_max_left k0 1) hk)
  linarith [hlog, hbud]

/-- **Combined gap (sharp):** eventually, any `θ=2^{-s}`, `s≤12000H`,
meeting the sharp price `θ≤16√W/N` forces `log N < C·k¹³H⁹`. -/
theorem sharp_gap482 {C : ℝ} (hC : 0 < C) :
    ∃ k0 : ℕ, ∀ k ≥ k0, ∀ {N W θ : ℝ} {s : ℕ},
      0 < N → 0 < W → W ≤ N → (s : ℝ) ≤ 12000 * H442 k →
      θ = (((2 : ℝ) ^ s)⁻¹) → θ ≤ 16 * Real.sqrt W / N →
      Real.log N < C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
  obtain ⟨k0, hk0⟩ := eventually_linear_lt_budget482 (C := C) (A := 24000) (B₀ := 8) hC
  refine ⟨k0, fun k hk N W θ s hN hW hWN hs hθdef hθ => ?_⟩
  have hlog := log_N_le_of_theta_sharp482 hN hW hWN hs hθdef hθ
  have hbud := hk0 k hk
  linarith [hlog, hbud]

#print axioms l2sq_conv482
#print axioms exists_weighted_sum_le482
#print axioms norm_rel_sub_one_le_of_char_close482
#print axioms not_relClose_singleton482
#print axioms sum_out_le482
#print axioms mass_le_both482
#print axioms theta_le_sharp482
#print axioms theta_le_equip482
#print axioms theta_le_dev482
#print axioms mass_sharp_of_relClose482
#print axioms mass_equip_of_relClose482
#print axioms mass_dev_of_relClose482
#print axioms pow_two_inv_ge_exp482
#print axioms log_B_le_of_theta_half482
#print axioms log_N_le_of_theta_sharp482
#print axioms log_B_le_of_theta_dev482
#print axioms eventually_linear_lt_budget482
#print axioms equip_half_gap482
#print axioms dev_gap482
#print axioms sharp_gap482

end Erdos787Analytic.Sub484Mass
