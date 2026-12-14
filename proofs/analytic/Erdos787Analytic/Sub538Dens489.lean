import Erdos787Analytic.Sub536Moment
import Erdos787Analytic.Sub511Defect

/-!
# Sub493 — Dens490 impossible at produced tuples; Dens489 audit

Scratch only: `C:\Temp\opencode\sub493_dens489.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub538Dens489`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub493_dens489.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## (A) Dens490 impossible at produced tuples

Chain (all steps in-tree, see `.md` for line references):
`Dens490` + budget `εeq ≤ 1/(10000·9216k²)` gives Row489
(Sub527 `row489_of_dens490490`) and, from its tuple clause alone,
`MomentKM492` (Sub536 `momentKM492_iff_tuple492`, reproved as
`momentKM492_of_dens490493`); Sub536
`gamma0_mul_ge_of_momentKM492_row` (constant tuple `Gram₂ = rowMean/γ0`)
then gives `1 - 1/(9216k²) ≤ γ0(1+εeq)`
(`gamma0_mul_ge_of_dens490493`).  Independently, the constant tuple at
order 2 directly: row lower bound (Sub527 `rowCount490_ge_of_dens490`)
`γ0(1-εeq)²|X0| ≤ rowCount(x)` and tuple upper bound
`rowCount(x) ≤ (1+εeq)γ0²|X0|` give `(1-εeq)² ≤ γ0(1+εeq)`
(`gamma0_mul_ge_of_dens490_const493`), which under the budget is the
same `1 - 1/(9216k²) ≤ γ0(1+εeq)`.  Hence `γ0 ≥ 1 - 2/(9216k²)`
(`gamma0_ge_of_gamma0_mul_ge493`, since `εeq ≤ 1/(9216k²)`), and
`2/(9216k²) < 1/(16k·log(2k))` for `k ≥ 2` because
`log(2k) ≤ 2k - 1 < 288k` (`log_two_mul_lt_288_mul493`,
`two_mul_one_div_9216_lt493`).  So `1 - γ0 < 1/(16k·log(2k))`.

With `γ0 = gamma0of B0 X0 = |X0|/|B0|` (odd `N`, Sub519
`gamma0of`/`W0of_card489`), `X0 = piece488 S B0 c0 ⊆ c0 + B0 =: P`, the
holes `P \ X0` have real card `(1-γ0)|P| ≤ |P|/(16k·log(2k))`
(`holes_card_eq493` + main proof).  Sub535 `holes_count_lt492` is the
`P0 = P` case of the conversion
`holes_mul_two_lt_of_ratio493` (holes `< |P|/(16k·log)`, card ratio
`|P| ≤ |P0|·8·log(2k)` ⇒ `holes·(2k) < |P0|`).  Feeding this to
Sub535 `densePiece_of_bohr492` (Bohr AP family: starts
`c0+Bohr(Γ,ρ1)`, landing `c0+Bohr(Γ,ρbig)`, differences `Bohr(Γ,ρ2)`,
`ρ1 + 2kρ2 ≤ ρbig`, nonzero difference) gives
`DensePiece492 X0`, and Sub536 `false_of_densePiece492_subset`
(Meshalkin + Freiman transfer + evens) gives `False` when
`X0 ⊆ X''.image f` at a produced tuple.  That is
`not_dens490_produced493`: hypotheses are exactly Sub535's produced
pair `(hprod, hf)` + `Dens490` + `εeq` budget, plus the Bohr
AP/card data that `densePiece_of_bohr492` itself takes
(`ρ1,ρ2,ρbig,hrho2,hrad,hDne,hratio`) and the identifications
`B0 = Bohr(Γ,ρbig)`, `X0 = piece488 S B0 c0`, `X0.Nonempty`,
`X0 ⊆ X''.image f`.  The special case `ρ1 = ρbig`, `ρ2 = 0` (differences
`= Bohr(Γ,0) = ker Φ`, starts = landing piece, ratio trivial) is
`not_dens490_produced493_ker`, whose only extra hypothesis is
`hker : (Bohr(Γ,0) \ {0}).Nonempty`.  If `ker Φ` is trivial, the
general form is the one to use (regular-radius Bohr data:
in-tree `IsRegularBohr`/`card_bohrSet_dilate_le_of_ratio_max` for the
ratio, `pow_card_mul_le_card_bohrSet` + threshold for `hDne`).

## (B) Dens489 audit

Definitions are Sub519 `Dens489` (marg: `∀c∈C2`,
`γ0(1-ε)|P| ≤ #{t∈P : c+t∈W0}`; corr: `∀x∈X0`,
`Σ_{t∈P}rowCount(x+t) ≤ |P|(rowCount(x)+εγ0|X0|)`);
`hits493 P W0 c` is the marg count.

(i) marg `∀c`: **false as a universal statement; the exact obstruction
is a Bohr-card ratio.**  Averaging marg over `c∈C2` gives
`|C2|·γ0(1-ε) ≤ |W0|` (`marg_implies_card_le493`, double counting:
`Σ_c hits(c) ≤ |P||W0|`), i.e. with `γ0 = |W0|/|B|`,
`|C2| ≤ |B|/(1-ε)` (`card_le_of_marg493`).  At the intended
`C2 = 2x0+Bohr(Γ,2ρ)`, `B = Bohr(Γ,ρ)` this forces the doubling ratio
`|Bohr(2ρ)|/|Bohr(ρ)| ≤ 1/(1-ε) ≈ 1`, whereas the standard Bohr volume
heuristic is `≈ 2^{|Γ|}`.  Formally: `exists_not_marg_of_card_gt493`
— if `|B|/(1-ε) < |C2|` then some `c∈C2` violates marg.  The in-tree
lower bound `|P| ≥ (ρ/20)^{|Γ|}N` (`bohr_half_card_ge493`) satisfies
`exp(-(8000·log k+24000)(10·log k+log 20)) ≤ exp(-724·log k)`
(`exp_bohr_lower_le_alpha493`): the guaranteed lower bound is
`o(αN)` at `α ≳ k^{-724}`, so it cannot certify `|P| ≳ |S|`; proving
`|P|/|S| → 0` (or the doubling ratio `> 1/(1-ε)`) needs an upper bound
`|Bohr(Γ,ρ)| ≤ (Cρ)^{|Γ|}N` / doubling lower bound, which is **not**
in-tree (only `|Bohr(2ρ)| ≤ 10^{|Γ|}|Bohr(ρ)|` and the lower bound
are).  What first moment does give is the averaged/existential form
for `S` over the whole group: `#{c : (α/2)|B| ≤ hits_B(c,S)} ≥ |S|/2`
(`good488_hits_card493`, from Sub515 `good488_card_ge`), hence some
good shift exists (`exists_good_hits493`).  That is centres in
`univ`, set `S`, piece `B=Bohr(Γ,ρ)` — not `∀c∈C2` for `W0`, `P=Bohr(Γ,ρ/2)`.

(ii) corr: **not derivable from Sub511/Sub317 as stated; it is
equivalent (given marg) to pointwise RowCount lower bound, and it
follows from an upper marg + RowCountGe with summed errors.**
Proved here: the double-counting identity
`Σ_{t∈P}rowCount(x+t) = Σ_{y∈X0}hits_P(x+y,W0)`
(`sum_rowCount_translate_eq493`); hence upper marg
`hits_P(c,W0) ≤ γ0(1+εu)|P|` on `C2` + coverage + row lower bound
`rowCount(x) ≥ γ0(1-εr)|X0|` give corr with error `εu+εr`
(`corr_of_margUpper493`).  Conversely Dens489 (marg+corr) gives
`rowCount(x) ≥ γ0(1-2ε)|X0|` (`rowCount_ge_of_dens489493`, the count
core of Sub519 `row489_of_dens489`), so corr is false at any `x`
below that threshold when marg holds.  Halving (`N` odd):
`hits_P(c,W0of X0) = #{z∈X0 : z+z-c∈P}` (`hits_W0of_eq493`), so the
needed upper marg is `MargUpperHalf493` — density of `X0` in halved
pieces `(c+P)/2`, not density of `S` in `c+P`.  Sub519
`DefectAvg489` is the `∀c` two-sided `S`-density package
(projection to upper hits: `margUpperS_of_defectAvg489493`); even
that gives the `W0` upper bound only with constant `α/γ0`
(`γ0 ≥ α/2` at a good shift, so factor `≤2`, not `1+εu`, unless the
shift is near-average `γ0 ≈ α`).  Sub511 proves `DefectAvg486`
(`avgDefect486 ≤ epsp²α_A²α_L`, an `L²`-averaged convolution defect
over a *spectral sub-Bohr* `Bohr(Γ∪Spec_{epsp/4}, min ρ (epsp/2))`),
and Sub317 `LpSampling267` gives the analogous bound only for shifts
in a thin set `T` (density `exp(-Dexp)` in a Bohr set) — neither is
`∀c∈C2` density on the prescribed `P=Bohr(Γ,ρ/2)`, and `L²`-over-`x`
control is not `∀x∈X0` pointwise.  Exact remaining interfaces:
`MargUpper493` (or `MargUpperHalf493`) and `RowCountGe493`, with
`ε_corr = εu+εr` (Dens489's single `ε` is recovered only by
shrinking errors; Sub519 needs `2εcorr ≤ 1/(9216k²)` anyway).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub536Moment
open Erdos787Analytic.Sub515Dom

namespace Erdos787Analytic.Sub538Dens489

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

#check @Erdos787Analytic.Sub511Defect.avgDefect_spectralBohr487
#check @Erdos787Analytic.Sub511Defect.defectAvg486_of_lpSampling487
#check @Erdos787Analytic.Sub317Sampling.lpSampling267_proved268
#check @Erdos787Analytic.Sub535Dens490km.holes_count_lt492

/-! ## §A0. Numerics: `log(2k) < 288k`, and `2/(9216k²) < 1/(16k·log(2k))` -/

/-- `log(2k) < 288k` for `k ≥ 1`, from `log x ≤ x - 1` (`x = 2k`). -/
theorem log_two_mul_lt_288_mul493 {k : ℕ} (hk : 0 < k) :
    Real.log (2 * (k : ℝ)) < 288 * (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  linarith

/-- `2/(9216k²) < 1/(16k·log(2k))` for `k ≥ 2` (equivalent to
`log(2k) < 288k` after clearing denominators). -/
theorem two_mul_one_div_9216_lt493 {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 / (9216 * (k : ℝ) ^ 2)) <
      1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hDpos : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
  have hlog1 : (1 : ℝ) < Real.log (2 * (k : ℝ)) := one_lt_log492 hk
  have hlogpos : (0 : ℝ) < Real.log (2 * (k : ℝ)) := by linarith
  have hdenpos : (0 : ℝ) < 16 * (k : ℝ) * Real.log (2 * (k : ℝ)) :=
    mul_pos (mul_pos (by norm_num) hkR) hlogpos
  rw [mul_one_div, div_lt_div_iff₀ hDpos hdenpos]
  have hloglt : Real.log (2 * (k : ℝ)) < 288 * (k : ℝ) :=
    log_two_mul_lt_288_mul493 (by omega)
  have hmul := mul_lt_mul_of_pos_left hloglt
    (show (0 : ℝ) < 32 * (k : ℝ) by positivity)
  nlinarith [hmul]

/-- From `1 - 1/(9216k²) ≤ γ0(1+ε)` and the budget
`ε ≤ 1/(10000·9216k²)` (hence `ε ≤ 1/(9216k²)`): `γ0 ≥ 1 - 2/(9216k²)`. -/
theorem gamma0_ge_of_gamma0_mul_ge493 {k : ℕ} (hk : 0 < k)
    {γ0 ε : ℝ} (hε0 : 0 ≤ ε)
    (hεbudget : ε ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hγ : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ γ0 * (1 + ε)) :
    1 - 2 * (1 / (9216 * (k : ℝ) ^ 2)) ≤ γ0 := by
  have hDpos : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hδpos : (0 : ℝ) < 1 / (9216 * (k : ℝ) ^ 2) := by positivity
  have hεleδ : ε ≤ 1 / (9216 * (k : ℝ) ^ 2) :=
    le_trans hεbudget (one_div_le_one_div_of_le hDpos (by linarith [hDpos.le]))
  have hfac : (1 - 2 * (1 / (9216 * (k : ℝ) ^ 2))) * (1 + ε) ≤
      1 - 1 / (9216 * (k : ℝ) ^ 2) := by
    nlinarith [hεleδ, mul_nonneg hε0 hδpos.le]
  have hle : (1 - 2 * (1 / (9216 * (k : ℝ) ^ 2))) * (1 + ε) ≤ γ0 * (1 + ε) :=
    le_trans hfac hγ
  by_contra hc
  push_neg at hc
  have hlt := mul_lt_mul_of_pos_right hc (show (0 : ℝ) < 1 + ε by linarith)
  linarith [hle, hlt]

/-- Combined: `1 - γ0 < 1/(16k·log(2k))`. -/
theorem one_sub_gamma0_lt493 {k : ℕ} (hk : 2 ≤ k) {γ0 ε : ℝ}
    (hε0 : 0 ≤ ε) (hεbudget : ε ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hγ : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ γ0 * (1 + ε)) :
    1 - γ0 < 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) := by
  have hge := gamma0_ge_of_gamma0_mul_ge493 (by omega) hε0 hεbudget hγ
  have hlt := two_mul_one_div_9216_lt493 hk
  linarith [hge, hlt]

/-! ## §A1. `γ0(1+εeq) ≥ 1 - 1/(9216k²)` from Dens490, two ways -/

/-- **Constant tuple at order 2 (direct):** Dens490's corr clause gives
`γ0(1-εeq)²|X0| ≤ rowCount(x)` for every `x∈X0` (Sub527), and its
tuple clause at the constant tuple `m=2`, `xs ≡ x` gives
`rowCount(x) ≤ (1+εeq)γ0²|X0|` (both counts are
`#{y∈X0 : mid x y ∈ X0}`); cancelling `γ0|X0| > 0` gives
`(1-εeq)² ≤ γ0(1+εeq)`, i.e. `γ0 ≥ (1-εeq)²/(1+εeq)`. -/
theorem gamma0_mul_ge_of_dens490_const493 {k r N : ℕ} [NeZero N]
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε1 : εeq ≤ 1)
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    (1 - εeq) ^ 2 ≤ γ0 * (1 + εeq) := by
  classical
  obtain ⟨x, hx⟩ := hX0
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have hlow := rowCount490_ge_of_dens490 hNodd hε1 hDens x hx
  have hup := hDens.2.2 2 (Or.inl rfl) (fun _ => x) (fun _ => hx)
  have hfilter : (X0.filter (fun y => ∀ i : Fin 2,
        midZ490 hNodd ((fun _ : Fin 2 => x) i) y ∈ X0)) =
      X0.filter (fun y => x + y ∈ W0of X0) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hmid⟩
      exact ⟨hy, (mem_W0of_iff_mid490 hNodd X0 x y).mpr (hmid ⟨0, by norm_num⟩)⟩
    · rintro ⟨hy, hsum⟩
      exact ⟨hy, fun i => (mem_W0of_iff_mid490 hNodd X0 x y).mp hsum⟩
  have hrow_eq : (rowCount489 X0 (W0of X0) x : ℝ) =
      (((X0.filter (fun y => ∀ i : Fin 2,
        midZ490 hNodd ((fun _ : Fin 2 => x) i) y ∈ X0)).card : ℝ)) := by
    unfold rowCount489
    rw [← hfilter]
  have hup2 : (rowCount489 X0 (W0of X0) x : ℝ) ≤
      (1 + εeq) * γ0 ^ 2 * (X0.card : ℝ) := by
    rw [hrow_eq]; exact hup
  have hcomb : γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ) ≤
      (1 + εeq) * γ0 ^ 2 * (X0.card : ℝ) := le_trans hlow hup2
  have hprod : (1 - εeq) ^ 2 * (γ0 * (X0.card : ℝ)) ≤
      (γ0 * (1 + εeq)) * (γ0 * (X0.card : ℝ)) := by
    have e1 : (1 - εeq) ^ 2 * (γ0 * (X0.card : ℝ)) =
        γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ) := by ring
    have e2 : (γ0 * (1 + εeq)) * (γ0 * (X0.card : ℝ)) =
        (1 + εeq) * γ0 ^ 2 * (X0.card : ℝ) := by ring
    rw [e1, e2]; exact hcomb
  by_contra hc
  push_neg at hc
  have hlt := mul_lt_mul_of_pos_right hc (mul_pos hγ0 hcardposR)
  linarith [hprod, hlt]

/-- **Dens490.tuple is Sub536 `MomentKM492`** (via
`momentKM492_iff_tuple492`). -/
theorem momentKM492_of_dens490493 {k r N : ℕ} [NeZero N] (hNodd : Odd N)
    {γ : Fin r → AddChar (ZMod N) ℂ} {S B0 X0 : Finset (ZMod N)}
    {γ0 εeq : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    MomentKM492 (k := k) X0 (W0of X0) γ0 εeq := by
  rw [momentKM492_iff_tuple492 hNodd hγ0 hX0]
  intro m hm xs
  unfold tupleCount492
  exact hDens.2.2 m hm (fun i => ((xs i) : ZMod N)) (fun i => (xs i).2)

/-- **Via Row489 + Sub536 constant-tuple Gram**
(`Gram₂(x,x) = rowMean(x)/γ0`): Dens490 ⇒ Row489 (Sub527) and
MomentKM492 (tuple clause), hence `1 - 1/(9216k²) ≤ γ0(1+εeq)`. -/
theorem gamma0_mul_ge_of_dens490493 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ γ0 * (1 + εeq) := by
  have hRow : Row489 k X0 (W0of X0) γ0 :=
    row489_of_dens490490 hk hNodd hX0 hγ0 hε0 hεbudget hDens
  have hKM : MomentKM492 (k := k) X0 (W0of X0) γ0 εeq :=
    momentKM492_of_dens490493 hNodd hγ0 hX0 hDens
  exact gamma0_mul_ge_of_momentKM492_row hNodd hX0 hγ0 hRow hKM

/-- **Constant-tuple version of the same bound under the budget:**
`(1-εeq)² ≥ 1 - 2εeq ≥ 1 - 1/(9216k²)` (budget `2εeq ≤ 1/(9216k²)`,
Sub527 `eps_budget490`). -/
theorem gamma0_mul_ge_of_dens490_const_budget493 {k r N : ℕ} [NeZero N]
    (hk : 0 < k) (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ γ0 * (1 + εeq) := by
  obtain ⟨hε1, h2ε, _⟩ := eps_budget490 hk hε0 hεbudget
  have hsq : (1 - εeq) ^ 2 ≤ γ0 * (1 + εeq) :=
    gamma0_mul_ge_of_dens490_const493 hNodd hX0 hγ0 hε1 hDens
  have hfac : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ (1 - εeq) ^ 2 := by
    nlinarith [sq_nonneg εeq, h2ε]
  linarith [hfac, hsq]

/-! ## §A2. Holes in the Bohr piece, and the Meshalkin conversion with a start piece -/

/-- Holes card when `X0 ⊆ P`: `|P \ X0| = |P| - |X0|` (real). -/
theorem holes_card_eq493 {N : ℕ} {X0 P : Finset (ZMod N)} (hsub : X0 ⊆ P) :
    ((P \ (X0 ∩ P)).card : ℝ) = (P.card : ℝ) - (X0.card : ℝ) := by
  have hEq : P \ (X0 ∩ P) = P \ X0 := by
    rw [Finset.inter_eq_left.mpr hsub]
  rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]

/-- A `piece488` lies in the translate of its Bohr carrier. -/
theorem piece_subset_translate_bohr493 {N : ℕ} {S Bc : Finset (ZMod N)}
    {c0 : ZMod N} :
    piece488 S Bc c0 ⊆ Bc.image (fun w => c0 + w) := by
  intro s hs
  have hsB : s - c0 ∈ Bc := (mem_piece488.mp hs).2
  refine Finset.mem_image.mpr ⟨s - c0, hsB, ?_⟩
  show c0 + (s - c0) = s
  abel

/-- **Meshalkin conversion with start piece `P0`:** holes
`< |P|/(16k·log(2k))` (strict) and card ratio
`|P| ≤ |P0|·(8·log(2k))` give `holes·(2k) < |P0|`.  This is
Sub535 `holes_count_lt492` with `|P|` replaced by `|P0|` at the cost
of the ratio hypothesis (regular Bohr dilates supply ratio `≤ 2`;
`8·log(2k) > 8` for `k ≥ 2`). -/
theorem holes_mul_two_lt_of_ratio493 {k N : ℕ} [NeZero N]
    {P P0 A : Finset (ZMod N)} (hk : 2 ≤ k)
    (hLpos : 0 < Real.log (2 * (k : ℝ)))
    (hholes : ((P \ A).card : ℝ) <
      (P.card : ℝ) / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))))
    (hratio : (P.card : ℝ) ≤ (P0.card : ℝ) * (8 * Real.log (2 * (k : ℝ)))) :
    (P \ A).card * (2 * k) < P0.card := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2pos : (0 : ℝ) < 2 * (k : ℝ) := mul_pos (by norm_num) hkR
  have hstep1 : ((P \ A).card : ℝ) * (2 * (k : ℝ)) <
      (P.card : ℝ) / (8 * Real.log (2 * (k : ℝ))) := by
    have hmul := mul_lt_mul_of_pos_right hholes hk2pos
    have heq : ((P.card : ℝ) / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))) *
        (2 * (k : ℝ)) = (P.card : ℝ) / (8 * Real.log (2 * (k : ℝ))) := by
      have e1 : (16 : ℝ) * (k : ℝ) * Real.log (2 * (k : ℝ)) =
          (8 * Real.log (2 * (k : ℝ))) * (2 * (k : ℝ)) := by ring
      calc ((P.card : ℝ) / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))) *
            (2 * (k : ℝ))
          = ((P.card : ℝ) * (2 * (k : ℝ))) /
              ((8 * Real.log (2 * (k : ℝ))) * (2 * (k : ℝ))) := by
            rw [div_mul_eq_mul_div, e1]
        _ = (P.card : ℝ) / (8 * Real.log (2 * (k : ℝ))) :=
            mul_div_mul_right _ _ hk2pos.ne'
    rwa [heq] at hmul
  have hstep2 : (P.card : ℝ) / (8 * Real.log (2 * (k : ℝ))) ≤
      (P0.card : ℝ) := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hLpos)]
    exact hratio
  have hltR : ((P \ A).card : ℝ) * (2 * (k : ℝ)) < (P0.card : ℝ) :=
    lt_of_lt_of_le hstep1 hstep2
  have hcast : (((P \ A).card * (2 * k) : ℕ) : ℝ) < (P0.card : ℝ) := by
    push_cast
    exact hltR
  exact_mod_cast hcast

/-! ## §A3. Main theorem: Dens490 is impossible at a produced tuple -/

/-- **Dens490 impossible at a produced tuple** (`k = kf ≥ 2`, `N` odd):
produced pair `(hprod, hf)` exactly as in Sub535
`false_of_densePiece492`, plus `Dens490` and the `εeq` budget, plus
the Bohr AP/card data of Sub535 `densePiece_of_bohr492`
(`ρ1,ρ2,ρbig`, `0 ≤ ρ2`, `ρ1 + 2kf·ρ2 ≤ ρbig`, nonzero difference in
`Bohr(Γ,ρ2)`, start-card ratio `hratio`) and the identifications
`B0 = Bohr(Γ,ρbig)`, `X0 = piece488 S B0 c0` nonempty and
`X0 ⊆ X''.image f`.  Proof: §A1 gives `1-γ0 < 1/(16kf·log(2kf))`;
with `γ0 = |X0|/|B0|` the holes in `P = c0+B0` are `< |P|/(16kf·log)`;
§A2 + `densePiece_of_bohr492` give `DensePiece492 X0`; Sub536
`false_of_densePiece492_subset` (Meshalkin + transfer + evens) closes. -/
theorem not_dens490_produced493 {kf r N0 : ℕ} [NeZero N0] (hkf : 2 ≤ kf)
    (hNodd : Odd N0)
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N0}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N0)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N0)) f)
    {γ : Fin r → AddChar (ZMod N0) ℂ} {S : Finset (ZMod N0)}
    {ρ1 ρ2 ρbig : ℝ} (hρbig : 0 ≤ ρbig) (hρ2 : 0 ≤ ρ2)
    (hrad : ρ1 + (2 * (kf : ℝ)) * ρ2 ≤ ρbig)
    (hDne : ((bohrSet (Finset.univ.image γ) ρ2) \ {0}).Nonempty)
    {c0 : ZMod N0}
    (hX0ne : (piece488 S (bohrSet (Finset.univ.image γ) ρbig) c0).Nonempty)
    (hX0sub : piece488 S (bohrSet (Finset.univ.image γ) ρbig) c0 ⊆
      X''.image f)
    (hratio : (((bohrSet (Finset.univ.image γ) ρbig).image
        (fun w => c0 + w)).card : ℝ) ≤
      (((bohrSet (Finset.univ.image γ) ρ1).image (fun w => c0 + w)).card : ℝ) *
        (8 * Real.log (2 * (kf : ℝ))))
    {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (kf : ℝ) ^ 2))) :
    ¬ Dens490 (k := kf) hNodd γ S (bohrSet (Finset.univ.image γ) ρbig)
      (piece488 S (bohrSet (Finset.univ.image γ) ρbig) c0)
      (gamma0of (bohrSet (Finset.univ.image γ) ρbig)
        (piece488 S (bohrSet (Finset.univ.image γ) ρbig) c0)) εeq := by
  classical
  set Bc : Finset (ZMod N0) := bohrSet (Finset.univ.image γ) ρbig with hBcdef
  set X0 : Finset (ZMod N0) := piece488 S Bc c0 with hX0def
  set γ0 : ℝ := gamma0of Bc X0 with hγ0def
  set P : Finset (ZMod N0) := Bc.image (fun w => c0 + w) with hPdef
  set P0 : Finset (ZMod N0) :=
    (bohrSet (Finset.univ.image γ) ρ1).image (fun w => c0 + w) with hP0def
  intro hDens
  have hk : 0 < kf := by omega
  have hBcne : Bc.Nonempty := ⟨0, zero_mem_bohrSet hρbig⟩
  have hBcposR : (0 : ℝ) < (Bc.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBcne
  have hX0posR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0ne
  have hγ0eq : γ0 = (X0.card : ℝ) / (Bc.card : ℝ) := by
    rw [hγ0def]
    unfold gamma0of
    rw [W0of_card489 hNodd X0]
  have hγ0pos : 0 < γ0 := by
    rw [hγ0eq]; exact div_pos hX0posR hBcposR
  have hγge : 1 - 1 / (9216 * (kf : ℝ) ^ 2) ≤ γ0 * (1 + εeq) :=
    gamma0_mul_ge_of_dens490493 hk hNodd hX0ne hγ0pos hε0 hεbudget hDens
  have h1mγ : 1 - γ0 < 1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ))) :=
    one_sub_gamma0_lt493 hkf hε0 hεbudget hγge
  have hX0subP : X0 ⊆ P := piece_subset_translate_bohr493
  have hPcard : P.card = Bc.card := by
    rw [hPdef]
    exact Finset.card_image_of_injective _
      (fun a b h => add_left_cancel h)
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by
    rw [hPcard]; exact hBcposR
  have hX0card_eq : (X0.card : ℝ) = γ0 * (P.card : ℝ) := by
    rw [hPcard, hγ0eq, div_mul_cancel₀ _ hBcposR.ne']
  have hholes_lt : ((P \ (X0 ∩ P)).card : ℝ) <
      (P.card : ℝ) / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ))) := by
    rw [holes_card_eq493 hX0subP, hX0card_eq]
    have hmul := mul_lt_mul_of_pos_right h1mγ hPposR
    have e1 : (P.card : ℝ) - γ0 * (P.card : ℝ) =
        (1 - γ0) * (P.card : ℝ) := by ring
    have e2 : (P.card : ℝ) / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ))) =
        (1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)))) * (P.card : ℝ) := by
      rw [div_eq_mul_inv, one_div, mul_comm]
    rw [e1, e2]; exact hmul
  have hlogpos : (0 : ℝ) < Real.log (2 * (kf : ℝ)) := by
    have h := one_lt_log492 hkf; linarith
  have hMeshNat : (P \ (X0 ∩ P)).card * (2 * kf) < P0.card :=
    holes_mul_two_lt_of_ratio493 hkf hlogpos hholes_lt hratio
  have hDensePiece : DensePiece492 (k := kf) X0 :=
    densePiece_of_bohr492 (Γ := Finset.univ.image γ) (x0 := c0)
      (ρ1 := ρ1) (ρ2 := ρ2) (ρbig := ρbig) hρ2 hrad hDne hMeshNat
  exact false_of_densePiece492_subset hprod hf hX0sub hDensePiece

/-- **Kernel special case** (`ρ1 = ρbig`, `ρ2 = 0`): differences are
`Bohr(Γ,0) = ker Φ`, starts = landing piece `P`, card ratio trivial
(`8·log(2kf) > 1`).  Sole extra hypothesis beyond the produced pair,
Dens490 and the budget: `hker : (Bohr(Γ,0) \ {0}).Nonempty`.  This is
the `P0 = P` case, i.e. Sub535 `holes_count_lt492` verbatim. -/
theorem not_dens490_produced493_ker {kf r N0 : ℕ} [NeZero N0] (hkf : 2 ≤ kf)
    (hNodd : Odd N0)
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N0}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N0)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N0)) f)
    {γ : Fin r → AddChar (ZMod N0) ℂ} {S : Finset (ZMod N0)}
    {ρB : ℝ} (hρB : 0 ≤ ρB) {c0 : ZMod N0}
    (hX0ne : (piece488 S (bohrSet (Finset.univ.image γ) ρB) c0).Nonempty)
    (hX0sub : piece488 S (bohrSet (Finset.univ.image γ) ρB) c0 ⊆
      X''.image f)
    (hker : ((bohrSet (Finset.univ.image γ) 0) \ {0}).Nonempty)
    {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (kf : ℝ) ^ 2))) :
    ¬ Dens490 (k := kf) hNodd γ S (bohrSet (Finset.univ.image γ) ρB)
      (piece488 S (bohrSet (Finset.univ.image γ) ρB) c0)
      (gamma0of (bohrSet (Finset.univ.image γ) ρB)
        (piece488 S (bohrSet (Finset.univ.image γ) ρB) c0)) εeq := by
  refine not_dens490_produced493 (ρ1 := ρB) (ρ2 := 0) (ρbig := ρB)
    hkf hNodd hprod hf hρB le_rfl ?_ hker hX0ne hX0sub ?_ hε0 hεbudget
  · simp
  · have hL1 : (1 : ℝ) < Real.log (2 * (kf : ℝ)) := one_lt_log492 hkf
    have h8 : (1 : ℝ) ≤ 8 * Real.log (2 * (kf : ℝ)) := by linarith
    calc (((bohrSet (Finset.univ.image γ) ρB).image
          (fun w => c0 + w)).card : ℝ)
        = (((bohrSet (Finset.univ.image γ) ρB).image
          (fun w => c0 + w)).card : ℝ) * 1 := by ring
      _ ≤ (((bohrSet (Finset.univ.image γ) ρB).image
          (fun w => c0 + w)).card : ℝ) *
          (8 * Real.log (2 * (kf : ℝ))) :=
        mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)

/-! ## §B0. Hit counts -/

/-- Hit count `#{t∈P : c+t∈W0}` (real cast), the Dens489 marg quantity. -/
noncomputable def hits493 {N : ℕ} (P W0 : Finset (ZMod N)) (c : ZMod N) : ℝ :=
  ((P.filter (fun t => c + t ∈ W0)).card : ℝ)

/-! ## §B(i). Marg `∀c`: averaging obstruction and the existential form -/

/-- **Marg averaging:** if marg holds at every `c∈C2`, then
`|C2|·γ0(1-ε) ≤ |W0|`.  Proof: `Σ_{c∈C2}hits(c) ≤ |P||W0|` (swap sums;
inner count `#{c∈C2 : c+t∈W0} ≤ |W0|` via `c ↦ c+t`), marg gives the
reverse `≥ |C2|γ0(1-ε)|P|`; cancel `|P| > 0`. -/
theorem marg_implies_card_le493 {N : ℕ} [NeZero N]
    {W0 P C2 : Finset (ZMod N)} {γ0 ε : ℝ} (hP : P.Nonempty)
    (hmarg : ∀ c ∈ C2, γ0 * (1 - ε) * (P.card : ℝ) ≤ hits493 P W0 c) :
    (C2.card : ℝ) * (γ0 * (1 - ε)) ≤ (W0.card : ℝ) := by
  classical
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have hstep : ∀ c ∈ C2, hits493 P W0 c =
      ∑ t ∈ P, (if c + t ∈ W0 then (1 : ℝ) else 0) := by
    intro c _
    unfold hits493
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : c + t ∈ W0 <;> simp [h]
  have hswap : (∑ c ∈ C2, hits493 P W0 c) =
      ∑ t ∈ P, ((C2.filter (fun c => c + t ∈ W0)).card : ℝ) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : c + t ∈ W0 <;> simp [h]
  have hbound_sum : (∑ c ∈ C2, hits493 P W0 c) ≤
      (P.card : ℝ) * (W0.card : ℝ) := by
    rw [hswap]
    calc (∑ t ∈ P, ((C2.filter (fun c => c + t ∈ W0)).card : ℝ))
        ≤ ∑ _t ∈ P, (W0.card : ℝ) :=
          Finset.sum_le_sum fun t _ => by
            exact_mod_cast Finset.card_le_card_of_injOn (fun c => c + t)
              (fun c hc => (Finset.mem_filter.mp hc).2)
              (fun a _ b _ hab => add_right_cancel hab)
      _ = (P.card : ℝ) * (W0.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hge_sum : (C2.card : ℝ) * (γ0 * (1 - ε) * (P.card : ℝ)) ≤
      ∑ c ∈ C2, hits493 P W0 c := by
    calc (C2.card : ℝ) * (γ0 * (1 - ε) * (P.card : ℝ))
        = ∑ _c ∈ C2, γ0 * (1 - ε) * (P.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ C2, hits493 P W0 c := Finset.sum_le_sum hmarg
  by_contra hc
  push_neg at hc
  have hlt := mul_lt_mul_of_pos_right hc hPposR
  have e1 : (W0.card : ℝ) * (P.card : ℝ) = (P.card : ℝ) * (W0.card : ℝ) := by
    ring
  have e2 : ((C2.card : ℝ) * (γ0 * (1 - ε))) * (P.card : ℝ) =
      (C2.card : ℝ) * (γ0 * (1 - ε) * (P.card : ℝ)) := by ring
  rw [e1, e2] at hlt
  linarith [hbound_sum, hge_sum, hlt]

/-- **Marg forces the Bohr card ratio:** with `γ0 = |W0|/|B|`,
marg `∀c∈C2` implies `|C2| ≤ |B|/(1-ε)`.  At the intended
`C2 = 2x0+Bohr(Γ,2ρ)`, `B = Bohr(Γ,ρ)` this is doubling ratio `≈ 1`. -/
theorem card_le_of_marg493 {N : ℕ} [NeZero N]
    {B W0 P C2 : Finset (ZMod N)} {γ0 ε : ℝ} (hP : P.Nonempty)
    (hmarg : ∀ c ∈ C2, γ0 * (1 - ε) * (P.card : ℝ) ≤ hits493 P W0 c)
    (hγ0eq : γ0 = (W0.card : ℝ) / (B.card : ℝ)) (hγ0 : 0 < γ0)
    (hB : B.Nonempty) (hε1 : ε < 1) :
    (C2.card : ℝ) ≤ (B.card : ℝ) / (1 - ε) := by
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB
  have hBneR : (B.card : ℝ) ≠ 0 := hBposR.ne'
  have hle := marg_implies_card_le493 hP hmarg
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have hprod : (C2.card : ℝ) * (1 - ε) ≤ (B.card : ℝ) := by
    by_contra hc
    push_neg at hc
    have hlt := mul_lt_mul_of_pos_left hc hγ0
    have e1 : γ0 * (B.card : ℝ) = (W0.card : ℝ) := by
      rw [hγ0eq]; exact div_mul_cancel₀ _ hBneR
    have e2 : γ0 * ((C2.card : ℝ) * (1 - ε)) =
        (C2.card : ℝ) * (γ0 * (1 - ε)) := by ring
    rw [e1, e2] at hlt
    linarith [hle, hlt]
  rw [le_div_iff₀ h1ε]
  exact hprod

/-- **Refutation of marg `∀c` under the card-ratio hypothesis:** if
`|B|/(1-ε) < |C2|` then some `c∈C2` has
`hits_P(c,W0) < γ0(1-ε)|P|`.  The hypothesis is the exact obstruction:
at intended parameters it is `|Bohr(Γ,2ρ)| > |Bohr(Γ,ρ)|/(1-ε)`
(heuristic ratio `≈2^{|Γ|}`; formal proof needs a Bohr upper bound
`|Bohr(Γ,ρ)| ≤ (Cρ)^{|Γ|}N`, not in-tree — see `.md`). -/
theorem exists_not_marg_of_card_gt493 {N : ℕ} [NeZero N]
    {B W0 P C2 : Finset (ZMod N)} {γ0 ε : ℝ} (hP : P.Nonempty)
    (hγ0eq : γ0 = (W0.card : ℝ) / (B.card : ℝ)) (hγ0 : 0 < γ0)
    (hB : B.Nonempty) (hε1 : ε < 1)
    (hcard : (B.card : ℝ) / (1 - ε) < (C2.card : ℝ)) :
    ∃ c ∈ C2, hits493 P W0 c < γ0 * (1 - ε) * (P.card : ℝ) := by
  by_contra hcon
  push_neg at hcon
  have hle := card_le_of_marg493 hP hcon hγ0eq hγ0 hB hε1
  linarith [hle, hcard]

/-- Hit count at `c` for `S` in piece `B` is the `piece488` card
(bijection `t ↦ c+t`). -/
theorem hits493_piece488493 {N : ℕ} {S B : Finset (ZMod N)} {c : ZMod N} :
    hits493 B S c = ((piece488 S B c).card : ℝ) := by
  classical
  have hcard : ((B.filter (fun t => c + t ∈ S)).card) =
      (piece488 S B c).card := by
    apply Finset.card_bij (fun t _ => c + t)
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [mem_piece488]
      exact ⟨ht.2, by simpa using ht.1⟩
    · intro a _ b _ hab
      exact add_left_cancel hab
    · intro z hz
      rw [mem_piece488] at hz
      refine ⟨z - c, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hz.2, ?_⟩
        have e : c + (z - c) = z := by abel
        rw [e]; exact hz.1
      · show c + (z - c) = z
        abel
  unfold hits493
  rw [hcard]

/-- **Averaged/existential form (first moment, Sub515 `good488`):**
at least `|S|/2` centres `c` (in the whole group) satisfy
`(α/2)|B| ≤ hits_B(c,S)`.  This is density of `S` in `c+B` for many
`c` — not `∀c∈C2` for `W0` in `P=Bohr(Γ,ρ/2)`. -/
theorem good488_hits_card493 {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hSne : S.Nonempty) (hBne : B.Nonempty) :
    ((S.card : ℝ)) / 2 ≤
      ((Finset.univ.filter
        (fun c => alpha488 S / 2 * (B.card : ℝ) ≤ hits493 B S c)).card : ℝ) := by
  classical
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hset : (Finset.univ.filter
      (fun c => alpha488 S / 2 * (B.card : ℝ) ≤ hits493 B S c)) =
      good488 S B := by
    ext c
    unfold good488
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hits493_piece488493]
    unfold dens488
    exact (le_div_iff₀ hBposR).symm
  rw [hset]
  exact good488_card_ge hSne hBne

/-- Existential corollary: some centre is good in the above sense
(Sub515 `exists_good_shift489` restated in hit-count form). -/
theorem exists_good_hits493 {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hSne : S.Nonempty) (hBne : B.Nonempty) :
    ∃ c : ZMod N, alpha488 S / 2 * (B.card : ℝ) ≤ hits493 B S c := by
  have hcard := good488_hits_card493 hSne hBne
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hposN : 0 < (Finset.univ.filter
      (fun c => alpha488 S / 2 * (B.card : ℝ) ≤ hits493 B S c)).card := by
    have hposR : (0 : ℝ) < ((Finset.univ.filter
        (fun c => alpha488 S / 2 * (B.card : ℝ) ≤
          hits493 B S c)).card : ℝ) := by linarith [hcard, hSposR]
    exact_mod_cast hposR
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hposN
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

/-- Bohr lower bound at half radius: `|Bohr(Γ,ρ/2)| ≥ (ρ/20)^{|Γ|}N`
(Sub515 `bohr488_card_ge` shape, quoted from
`pow_card_mul_le_card_bohrSet`). -/
theorem bohr_half_card_ge493 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    ((ρ / 20) ^ Γ.card) * (N : ℝ) ≤ ((bohrSet Γ (ρ / 2)).card : ℝ) := by
  have h := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := ρ / 2)
    (by linarith) (by linarith)
  rw [ZMod.card N] at h
  have e : (ρ / 2) / 10 = ρ / 20 := by ring
  rwa [e] at h

/-- **Numeric comparison:** the guaranteed lower-bound scale
`exp(-(8000·log k+24000)(10·log k+log 20))` (i.e.
`(ρ/20)^{|Γ|}` at `ρ=k^{-10}`, `|Γ| ≤ 8000·log k+24000`) is
`≤ exp(-724·log k) = k^{-724} ≲ α`: the in-tree lower bound is
`o(αN)` and cannot certify `|P| ≳ |S|`.  (Whether `|P|/|S| → 0`
itself needs a Bohr upper bound — not in-tree.) -/
theorem exp_bohr_lower_le_alpha493 {kf : ℕ} (hk : 1 ≤ kf) :
    Real.exp (-((8000 * Real.log (kf : ℝ) + 24000) *
      (10 * Real.log (kf : ℝ) + Real.log 20))) ≤
      Real.exp (-(724 * Real.log (kf : ℝ))) := by
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk
  have hLnn : (0 : ℝ) ≤ Real.log (kf : ℝ) := Real.log_nonneg hk1R
  have hlog20 : (0 : ℝ) < Real.log 20 := Real.log_pos (by norm_num)
  have hprod : 724 * Real.log (kf : ℝ) ≤
      (8000 * Real.log (kf : ℝ) + 24000) *
        (10 * Real.log (kf : ℝ) + Real.log 20) := by
    nlinarith [mul_nonneg hLnn hLnn, mul_nonneg hLnn hlog20.le,
      hlog20.le, hLnn]
  apply Real.exp_le_exp.mpr
  linarith [hprod]

/-! ## §B(ii). Corr: identity, upper-marg ⇒ corr, and the converse obstruction -/

/-- **Double-counting identity:** `Σ_{t∈P}rowCount(x+t)` is the sum over
`y∈X0` of the marg hit counts at centres `x+y`.  (The swap step of
Sub519 `avg_rowCount489`, as an equality with named hits.) -/
theorem sum_rowCount_translate_eq493 {N : ℕ} {X0 W0 P : Finset (ZMod N)}
    {x : ZMod N} :
    (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) =
      ∑ y ∈ X0, hits493 P W0 (x + y) := by
  classical
  have hswap : (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) =
      ∑ y ∈ X0, ((P.filter (fun t => (x + y) + t ∈ W0)).card : ℝ) := by
    have step1 : ∀ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ) =
        ∑ y ∈ X0, (if x + t + y ∈ W0 then (1 : ℝ) else 0) := by
      intro t _
      unfold rowCount489
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    rw [show x + t + y = (x + y) + t from by abel]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro y _
  rfl

/-- **Upper marg interface** (the side of marg Dens489 does not state):
`hits_P(c,W0) ≤ γ0(1+εu)|P|` for all `c∈C2`. -/
def MargUpper493 {N : ℕ} (W0 P C2 : Finset (ZMod N)) (γ0 εu : ℝ) : Prop :=
  ∀ c ∈ C2, hits493 P W0 c ≤ γ0 * (1 + εu) * (P.card : ℝ)

/-- **Row-count lower-bound interface:** `rowCount(x) ≥ γ0(1-εr)|X0|`
for all `x∈X0` (Row489 with defect `εr`, in count form). -/
def RowCountGe493 {N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 εr : ℝ) : Prop :=
  ∀ x ∈ X0, γ0 * (1 - εr) * (X0.card : ℝ) ≤ (rowCount489 X0 W0 x : ℝ)

/-- **Corr from upper marg + RowCountGe, with summed errors:**
`Σ_{t∈P}rowCount(x+t) ≤ |P|(rowCount(x) + (εu+εr)γ0|X0|)`.
Proof: identity + upper marg at centres `x+y∈C2` bounds the sum by
`γ0(1+εu)|P||X0|`, and RowCountGe at `x` bounds the right side below
by the same quantity.  Dens489 corr wants error `ε` (its marg
error); here the error is `εu+εr` — the exact constant loss. -/
theorem corr_of_margUpper493 {N : ℕ} {X0 W0 P C2 : Finset (ZMod N)}
    {γ0 εu εr : ℝ}
    (hMargUp : MargUpper493 W0 P C2 γ0 εu)
    (hcov : ∀ x ∈ X0, ∀ y ∈ X0, x + y ∈ C2)
    (hRowGe : RowCountGe493 X0 W0 γ0 εr) :
    ∀ x ∈ X0, (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) ≤
      (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
        (εu + εr) * γ0 * (X0.card : ℝ)) := by
  intro x hx
  rw [sum_rowCount_translate_eq493]
  calc (∑ y ∈ X0, hits493 P W0 (x + y))
      ≤ ∑ _y ∈ X0, γ0 * (1 + εu) * (P.card : ℝ) :=
        Finset.sum_le_sum fun y hy => hMargUp (x + y) (hcov x hx y hy)
    _ = γ0 * (1 + εu) * (P.card : ℝ) * (X0.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
          (εu + εr) * γ0 * (X0.card : ℝ)) := by
        have hrow := hRowGe x hx
        have hinner : γ0 * (1 - εr) * (X0.card : ℝ) +
            (εu + εr) * γ0 * (X0.card : ℝ) ≤
            (rowCount489 X0 W0 x : ℝ) +
              (εu + εr) * γ0 * (X0.card : ℝ) := by linarith [hrow]
        have hge : (P.card : ℝ) *
            (γ0 * (1 - εr) * (X0.card : ℝ) +
              (εu + εr) * γ0 * (X0.card : ℝ)) ≤
            (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
              (εu + εr) * γ0 * (X0.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
        have heq : (P.card : ℝ) *
            (γ0 * (1 - εr) * (X0.card : ℝ) +
              (εu + εr) * γ0 * (X0.card : ℝ)) =
            γ0 * (1 + εu) * (P.card : ℝ) * (X0.card : ℝ) := by ring
        rwa [heq] at hge

/-- **Converse obstruction:** Dens489 (marg lower + corr) forces
`rowCount(x) ≥ γ0(1-2ε)|X0|` at every `x∈X0`.  Hence corr is false
at any `x` below this threshold whenever marg lower holds: corr is
(at that `x`) equivalent to pointwise RowCount lower bound, not a
consequence of averaged (`L²`/first-moment) smoothness alone.
(The count core of Sub519 `row489_of_dens489`.) -/
theorem rowCount_ge_of_dens489493 {N : ℕ} {X0 W0 P C2 : Finset (ZMod N)}
    {γ0 ε : ℝ} (hDens : Dens489 X0 W0 P C2 γ0 ε) (hP : P.Nonempty)
    (hcov : ∀ x ∈ X0, ∀ y ∈ X0, x + y ∈ C2) :
    RowCountGe493 X0 W0 γ0 (2 * ε) := by
  intro x hx
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have havg := avg_rowCount489 hDens.1 (x := x) (fun y hy => hcov x hx y hy)
  have hcorr := hDens.2 x hx
  by_contra hc
  push_neg at hc
  have hstep : (rowCount489 X0 W0 x : ℝ) + ε * γ0 * (X0.card : ℝ) <
      γ0 * (1 - ε) * (X0.card : ℝ) := by
    have e : γ0 * (1 - ε) * (X0.card : ℝ) - ε * γ0 * (X0.card : ℝ) =
        γ0 * (1 - 2 * ε) * (X0.card : ℝ) := by ring
    linarith [hc, e]
  have hlt : (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) +
        ε * γ0 * (X0.card : ℝ)) <
      γ0 * (1 - ε) * (X0.card : ℝ) * (P.card : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hstep hPposR
    have e2 : (P.card : ℝ) * (γ0 * (1 - ε) * (X0.card : ℝ)) =
        γ0 * (1 - ε) * (X0.card : ℝ) * (P.card : ℝ) := by ring
    rwa [e2] at hmul
  linarith [havg, hcorr, hlt]

/-- **Halving identity for W0 hits:** `hits_P(c,2X0)` counts
`z∈X0` with `2z-c∈P` (bijection `t ↦ (c+t)/2`, `N` odd).  So the
upper marg needed for corr is density of `X0` in the *halved* pieces
`(c+P)/2`, `MargUpperHalf493` below — not density of `S` in `c+P`. -/
theorem hits_W0of_eq493 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 P : Finset (ZMod N)} {c : ZMod N} :
    hits493 P (W0of X0) c =
      ((X0.filter (fun z => z + z - c ∈ P)).card : ℝ) := by
  classical
  have hcard : ((P.filter (fun t => c + t ∈ W0of X0)).card) =
      ((X0.filter (fun z => z + z - c ∈ P)).card) := by
    apply Finset.card_bij (fun t _ => midZ490 hNodd c t)
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · exact (mem_W0of_iff_mid490 hNodd X0 c t).mp ht.2
      · have hzz := midZ490_add_self hNodd c t
        have e : midZ490 hNodd c t + midZ490 hNodd c t - c = t := by
          rw [hzz]; abel
        rw [e]; exact ht.1
    · intro a _ b _ hab
      have ha := midZ490_add_self hNodd c a
      have hb := midZ490_add_self hNodd c b
      have hsum : c + a = c + b := by rw [← ha, ← hb, hab]
      exact add_left_cancel hsum
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z + z - c, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hz.2, ?_⟩
        have e : c + (z + z - c) = z + z := by abel
        rw [e]
        exact Finset.mem_image.mpr ⟨z, hz.1, rfl⟩
      · exact (eq_midZ490_of_add_self hNodd (x := c) (y := z + z - c)
          (z := z) (by abel)).symm
  unfold hits493
  rw [hcard]

/-- **Halved-piece upper-density interface:** `X0` has density
`≤ γ0(1+εu)` in every halved piece `{z : z+z-c∈P}`, `c∈C2`. -/
def MargUpperHalf493 {N : ℕ} (X0 P C2 : Finset (ZMod N)) (γ0 εu : ℝ) : Prop :=
  ∀ c ∈ C2, ((X0.filter (fun z => z + z - c ∈ P)).card : ℝ) ≤
    γ0 * (1 + εu) * (P.card : ℝ)

/-- Halved-piece upper density ⇒ upper marg for `W0of X0`
(by `hits_W0of_eq493`).  Combined with `corr_of_margUpper493` this is
the exact route `DefectAvg489`-style input would have to take. -/
theorem margUpper_of_margUpperHalf493 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 P C2 : Finset (ZMod N)} {γ0 εu : ℝ}
    (h : MargUpperHalf493 X0 P C2 γ0 εu) :
    MargUpper493 (W0of X0) P C2 γ0 εu := by
  intro c hc
  rw [hits_W0of_eq493 hNodd]
  exact h c hc

/-- Sub519 `DefectAvg489` projects to the upper `S`-hit bound
(the `≅ α(1+ε)` side).  Note this is for `S` in `c+P` at density `α`,
whereas corr needs `W0of X0` in `c+P` at density `γ0` — via halving,
`S`-density in halved pieces, with constant `α/γ0` (only `≤ 2` at a
good shift `γ0 ≥ α/2`, not `1+εu` unless `γ0 ≈ α`). -/
theorem margUpperS_of_defectAvg489493 {N : ℕ} {S P C : Finset (ZMod N)}
    {α ε : ℝ} (hDef : DefectAvg489 S P C α ε) :
    ∀ c ∈ C, hits493 P S c ≤ α * (1 + ε) * (P.card : ℝ) :=
  fun c hc => (hDef c hc).2

#print axioms log_two_mul_lt_288_mul493
#print axioms two_mul_one_div_9216_lt493
#print axioms gamma0_mul_ge_of_dens490493
#print axioms gamma0_mul_ge_of_dens490_const_budget493
#print axioms not_dens490_produced493
#print axioms not_dens490_produced493_ker
#print axioms marg_implies_card_le493
#print axioms card_le_of_marg493
#print axioms exists_not_marg_of_card_gt493
#print axioms good488_hits_card493
#print axioms exp_bohr_lower_le_alpha493
#print axioms sum_rowCount_translate_eq493
#print axioms corr_of_margUpper493
#print axioms rowCount_ge_of_dens489493
#print axioms hits_W0of_eq493
#print axioms margUpper_of_margUpperHalf493

end
end Erdos787Analytic.Sub538Dens489
