import Erdos787Analytic.Sub553Ledger
import Erdos787Analytic.Sub556C2gain
import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub447Scales

/-!
# Sub497 — Iter452 geometric package + Config from successor gains

Scratch only: `C:\Temp\opencode\sub497_iter.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub559Iter`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub497_iter.lean` (retry once).
Never edit `proofs/`.

## Assembly (all in-tree inputs read verbatim)

* `config452_final` (Sub454Final:1564): conclusion shape
  `∃ C > 0, ∃ k0, ∀ k ≥ k0, Config C k`, hypotheses
  `OutSpanDev452 / PairCap452 / SamplerTransfer452 / Init452 /
  VolStep452 / Iter452`.  Discharge status in tree: `PairCap452`
  proved in-file (`pairCap452_proved452`, Sub454:603, via Sub446
  `cor442_proved`); `Init452` verbatim is **false**
  (`Sub455Init.not_init452`, missing density link), and its
  density-linked weakening is proved by the whole-group witness
  `init452_proof455` (Sub455:121, `Γplus = ∅`, `σ ≡ 1`);
  `VolStep452` (ratio `/10` plus radius conjunct `ρ' ≥ 1/(10|Γ'|`,
  Sub454:243-255) is **false as stated**: Sub474 proves only the
  corrected `/2` shrink (`volStep471_proved`, Sub474:677:
  `VolStep471` = same antecedents + active `χ`, conclusion
  `|Bohr(insert χ Γ, ρ')| ≤ |Bohr(Γ,ρ)|/2`, no radius conjunct;
  `/10` refuted by `not_volStep460_zmod4_471`, Sub474:465).
  `OutSpanDev452` / `SamplerTransfer452` are not discharged
  unconditionally in tree (Row route needs them via
  `row_gain452`; C2/G2k route bypasses the sampler, Sub556).
  `Iter452` itself is derived from `Terminal455` with vacuous
  sequences (`iter452_construction455`, Sub457:648;
  `iter460_construction`, Sub461:1053, same proof), so its
  numeric fields carry no content beyond the terminal tuple.
* `ledger496` (Sub553:744) is a **finite tape** statement, not
  terminal existence: given sequences with product gains on
  failure steps `s < n0`, KM rank increments and exp-form size
  steps at cost `loss d0 (rankseq s)`, it concludes the step
  bound, the summed-loss bound, `Vol438 C1_496`, and
  `Gain438 k 288` (from `GainKM496`, the assumed uniform
  `1+1/32` gain, Sub553:185).  Terminal existence there is the
  separate wrapper `exists_terminal496` (Sub553:324, Sub457
  machine at `δ = 1/32`) modulo a geometric step spec.
* `two_sided438` (Sub441:865) unconditional: Row/C2/G2k passes
  for `kernel455` (Sub457:289) give
  `((2:ℝ)^I.card)⁻¹ ≤ Zval438 Fij I`; bridged to
  `1/2^k ≤ Z438 X' W γ` by `Z438_eq_Zval455` + `terminal_Z455`
  (Sub457:390).  Trim dichotomy (`trim438_spec438`, Sub438:320)
  is absorbed into the fail predicates below (negations of the
  `two_sided438` passes at canonical parameters).
* Successors: C2/G2k via the high row, **no sampler, no KM**
  (`c2_gain496`/`g2k_gain496`, Sub556:336/484): gain
  `γ_j(1 + c496/(9216k²))` resp. `γ_j(1 + c496/k)`,
  `c496 = log 2/16`, successor `B''_j = P = x₀ + T` (thin
  translate, not a regular Bohr set), `γ'_j = |W''_j|/|P|`,
  volume `γ_j² ≤ |P|/|X'_j|` resp. `γ_j^{2k} ≤ |P|/|X'_j|`.
  Row via disc deviation (`row_gain496`, Sub555:821): only the
  weak gain `1 + δ496`, `δ496 = min((εdev/2)²αδB, 1/16)/2`,
  under `hDev` + `OutSpanDev452`, with no `|X''_j|` lower bound.

## What is proved here

State `State497` = `(X', W, B, gam, m)` with invariant
`Inv497` (Sub440 floor `gam_j ≥ α²/2`, ratio
`gam_j = |W_j|/|B_j|`, `X' ⊆ S`, `W` doubled-from-`S`,
common floor `m ≤ |X'_i|`).  Terminal = the three
`two_sided438` passes at canonical `(BOf497 gam, pOf497 gam)`.

* `succC2_497` / `succG2k_497`: Sub556 successors repackaged as
  `SuccBundle497` (update shape, ratio preserved, card-volume
  in `γ^e · |X'_j|` form for both `X''_j` and `B''_j`).
  Hence `Successor497` (the C2/G2k package) is **proved**, not
  assumed (`successor497_proved`).
* `RowGain497`: the named Row interface — RowFail (kernel form)
  ⇒ `SuccBundle497` with gain `1 + dR497 k`,
  `dR497 k = c496/(9216k²)²`, volume exponent `2`.  This is an
  **assumption** of `config497_of_gains`; it is strictly
  stronger than Sub555's `row_gain496` (trigger, gain, and
  volume all strengthened; see `.md` verdict).
* `config497_of_gains`: for `k ≥ k0_496 = 9216` (Sub553),
  modulo `RowGain497`, `Config (C438Of C1_496) k` with
  `C1_497 := C1_496 = 10^130` (**not enlarged**: §loss_bound497
  shows the `δR`-driven step count closes with ~10^112 margin;
  threshold analysis in `.md`).  Proof: Sub457 dependent-choice
  machine (`exists_terminal_seq455`) at uniform
  `dmin497 k = dR497 k` on the product potential `Φ = ∏ gam_j`
  (Sub440 `prod_gain_single438` per step; `ledger438` is the
  same product argument); initial whole-group state
  (`X'_i = S`, `W_j = S.image (·+·)`, `B_j = univ`,
  `gam_j = α`, `m = |S|`); volume tape
  `exp(-LossMax)·msize_s ≤ msize_{s+1}` closed by
  `iter_exp442` (Sub447); terminal `Z438 ≥ 2^{-k}` by
  `terminalZ497` (= Sub457 `terminal_Z455`); tuple by
  `config438_of_count` + `dom438_arith` (Sub440), as in
  `config452_final`'s final steps.  (`config438_of_gains`'s
  `hStep` is not used: it carries no `Odd N`, which the
  doubling-injectivity initial card needs.)
-/

open Erdos787Analytic
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub556C2gain
open Erdos787Analytic.Sub553Ledger
open Erdos787Analytic.Sub439C2Audit
open Classical

namespace Erdos787Analytic.Sub559Iter

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Constants -/

/-- Volume constant: `C1_497 := C1_496 = 10^130` (Sub553).
Not enlarged; see `loss_bound497` and the `.md` threshold
computation. -/
noncomputable def C1_497 : ℝ := C1_496

/-- Step threshold: `k0_497 := k0_496 = 9216` (Sub553). -/
def k0_497 : ℕ := k0_496

theorem C1_497_eq : C1_497 = C1_496 := rfl

theorem C1_497_nonneg : 0 ≤ C1_497 := C1_496_nonneg

/-- Row gain (interface): `δR = c496 / (9216k²)²`, the
`(1 + c/(9216k²)²)` shape. -/
noncomputable def dR497 (k : ℕ) : ℝ := c496 / (9216 * (k : ℝ) ^ 2) ^ 2

/-- C2 gain (Sub556 `c2_gain496`): `c496 / (9216k²)`. -/
noncomputable def dC497 (k : ℕ) : ℝ := c496 / (9216 * (k : ℝ) ^ 2)

/-- G2k gain (Sub556 `g2k_gain496`): `c496 / k`. -/
noncomputable def dG497 (k : ℕ) : ℝ := c496 / (k : ℝ)

/-- Uniform gain for the product potential: `min` of the three
mode gains (= `dR497 k`, `dR497_le_dC497`/`dC497_le_dG497`). -/
noncomputable def dmin497 (k : ℕ) : ℝ :=
  min (dR497 k) (min (dC497 k) (dG497 k))

/-- Log floor loss: `Lα = log (α²/2)⁻¹ = log 2 + 2 log α⁻¹`. -/
noncomputable def Lα497 (α : ℝ) : ℝ := Real.log (α ^ 2 / 2)⁻¹

/-- Per-step log-volume loss bound: worst mode exponent `2k`
(G2k, Sub556) times `Lα`. -/
noncomputable def LossMax497 (k : ℕ) (α : ℝ) : ℝ :=
  (2 * (k : ℝ)) * Lα497 α

theorem LossMax497_nonneg {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ LossMax497 k α := by
  unfold LossMax497
  have hLa : 0 ≤ Lα497 α := by
    unfold Lα497
    rw [Real.log_inv]
    have h1 : (0 : ℝ) < α ^ 2 / 2 :=
      div_pos (pow_pos hα0 2) (by norm_num)
    have h2 : α ^ 2 / 2 ≤ 1 := by
      have hsq : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
      linarith
    have h3 := Real.log_nonpos h1.le h2
    linarith
  exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hLa

theorem La497_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ Lα497 α := by
  unfold Lα497
  rw [Real.log_inv]
  have h1 : (0 : ℝ) < α ^ 2 / 2 :=
    div_pos (pow_pos hα0 2) (by norm_num)
  have h2 : α ^ 2 / 2 ≤ 1 := by
    have hsq : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
    linarith
  have h3 := Real.log_nonpos h1.le h2
  linarith

theorem half_sq_le497 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α ^ 2 / 2 ≤ α := by
  have hαsq : α ^ 2 ≤ α := by
    calc α ^ 2 = α * α := by ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hα1 hα0.le
      _ = α := mul_one _
  linarith

/-! ## §1. State, invariant, canonical terminal parameters -/

/-- Iteration state: parts `X'`, targets `W`, carriers `B`,
densities `gam_j = |W_j|/|B_j|`, common part-size floor `m`. -/
structure State497 (k N : ℕ) where
  X' : Fin k → Finset (ZMod N)
  W : Fin k → Finset (ZMod N)
  B : Fin k → Finset (ZMod N)
  gam : Fin k → ℝ
  m : ℕ

/-- State invariant (Sub440 `config438_of_gains` tuple shape,
plus the ratio form `gam_j = |W_j|/|B_j|` and `B` nonempty).
Recentre note: no regularity of `B`, no `X' ⊆ B` is required —
Sub556's thin translate `P` is admissible as `B''`. -/
def Inv497 {k N : ℕ} (S : Finset (ZMod N)) (α : ℝ)
    (s : State497 k N) : Prop :=
  0 < s.m ∧ (∀ i, s.m ≤ (s.X' i).card) ∧ (∀ i, s.X' i ⊆ S) ∧
  (∀ j, ∀ w ∈ s.W j, ∃ z ∈ S, w = z + z) ∧
  (∀ j, 0 < s.gam j) ∧ (∀ j, s.gam j ≤ 1) ∧
  (∀ j, α ^ 2 / 2 ≤ s.gam j) ∧
  (∀ j, s.gam j = ((s.W j).card : ℝ) / ((s.B j).card : ℝ)) ∧
  (∀ j, (s.B j).Nonempty)

/-- Canonical kernel bound `B = 1 + ∑ γ_j⁻¹`
(Sub457 `exists_kernel_bound455` witness). -/
noncomputable def BOf497 {k : ℕ} (gam : Fin k → ℝ) : ℝ :=
  1 + ∑ j, (gam j)⁻¹

theorem BOf497_ge_one {k : ℕ} {gam : Fin k → ℝ}
    (hgam : ∀ j, 0 < gam j) : 1 ≤ BOf497 gam := by
  have hnn : 0 ≤ ∑ j, (gam j)⁻¹ :=
    Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hgam j).le
  unfold BOf497
  linarith

theorem inv_le_BOf497 {k : ℕ} {gam : Fin k → ℝ}
    (hgam : ∀ j, 0 < gam j) (j : Fin k) : (gam j)⁻¹ ≤ BOf497 gam := by
  have hle : (gam j)⁻¹ ≤ ∑ i, (gam i)⁻¹ :=
    Finset.single_le_sum (fun i _ => inv_nonneg.mpr (hgam i).le)
      (Finset.mem_univ j)
  unfold BOf497
  linarith

/-- An even moment exponent `p ≥ 16` with
`((4B)^k)^3 ≤ 2^p` (Sub441/457 `hpL` shape). -/
theorem exists_p497 {k : ℕ} {B : ℝ} :
    ∃ p : ℕ, 16 ≤ p ∧ Even p ∧ ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p := by
  obtain ⟨t, ht⟩ :=
    pow_unbounded_of_one_lt (((4 * B) ^ k) ^ 3 : ℝ)
      (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 * t + 18, by omega, ⟨t + 9, by ring⟩, le_trans ht.le ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Canonical even exponent attached to a density vector. -/
noncomputable def pOf497 {k : ℕ} (gam : Fin k → ℝ) : ℕ :=
  if h : ∃ p : ℕ, 16 ≤ p ∧ Even p ∧
      ((4 * BOf497 gam) ^ k) ^ 3 ≤ (2 : ℝ) ^ p
  then Classical.choose h else 0

theorem pOf497_spec {k : ℕ} {gam : Fin k → ℝ}
    (hgam : ∀ j, 0 < gam j) :
    16 ≤ pOf497 gam ∧ Even (pOf497 gam) ∧
      ((4 * BOf497 gam) ^ k) ^ 3 ≤ (2 : ℝ) ^ (pOf497 gam) := by
  have hex : ∃ p : ℕ, 16 ≤ p ∧ Even p ∧
      ((4 * BOf497 gam) ^ k) ^ 3 ≤ (2 : ℝ) ^ p := exists_p497
  unfold pOf497
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-! ## §2. Terminal tests (`two_sided438` passes) and failures -/

/-- Row pass: negation-free form of Sub441 `two_sided438`'s
Row hypothesis for `kernel455` (Sub457). -/
def RowPass497 {k N : ℕ} (s : State497 k N) : Prop :=
  ∀ i j : Fin k, i < j → ∀ x : ↥(s.X' i),
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
      weightedExpect uniformWeight (kernel455 s.X' s.W s.gam i j x)

/-- Row failure at a pair `(i,j)` and row `x ∈ X'_i`
(kernel form; cf. Sub555 `disc_singleton496`: for the ratio
`gam_j = |W_j|/|B_j|` this row mean is
`discNorm442 B_j W_j X'_j {x}`). -/
def RowFail497 {k N : ℕ} (s : State497 k N) : Prop :=
  ∃ i j : Fin k, i < j ∧ ∃ x : ↥(s.X' i),
    weightedExpect uniformWeight (kernel455 s.X' s.W s.gam i j x) <
      1 - 1 / (9216 * (k : ℝ) ^ 2)

/-- C2 pass at the canonical exponent `pOf497 gam`
(Sub441 `two_sided438` C2 hypothesis, verbatim). -/
def C2Pass497 {k N : ℕ} (s : State497 k N) : Prop :=
  ∀ i j : Fin k, i < j →
    uniformGridRawMoment 2 ((9216 * k ^ 2) * (pOf497 s.gam + 1))
        (kernel455 s.X' s.W s.gam i j) ≤
      (2 : ℝ) ^ (pOf497 s.gam + 1)

/-- C2 failure (exact `two_sided438` negation; Sub556
`c2_gain496` trigger form). -/
def C2Fail497 {k N : ℕ} (s : State497 k N) : Prop :=
  ∃ i j : Fin k, i < j ∧
    (2 : ℝ) ^ (pOf497 s.gam + 1) <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (pOf497 s.gam + 1))
        (kernel455 s.X' s.W s.gam i j)

/-- G2k pass (Sub441 `two_sided438` G2k hypothesis, verbatim). -/
def G2kPass497 {k N : ℕ} (s : State497 k N) : Prop :=
  ∀ i j : Fin k, i < j →
    uniformGridRawMoment (2 * k) (k * pOf497 s.gam)
        (kernel455 s.X' s.W s.gam i j) ≤
      (2 : ℝ) ^ (k * pOf497 s.gam)

/-- G2k failure (Sub556 `g2k_gain496` trigger form). -/
def G2kFail497 {k N : ℕ} (s : State497 k N) : Prop :=
  ∃ i j : Fin k, i < j ∧
    (2 : ℝ) ^ (k * pOf497 s.gam) <
      uniformGridRawMoment (2 * k) (k * pOf497 s.gam)
        (kernel455 s.X' s.W s.gam i j)

/-- Terminal: all three tests pass. -/
def Term497 {k N : ℕ} (s : State497 k N) : Prop :=
  RowPass497 s ∧ C2Pass497 s ∧ G2kPass497 s

theorem fail497_of_not_term {k N : ℕ} {s : State497 k N}
    (h : ¬ Term497 s) :
    RowFail497 s ∨ C2Fail497 s ∨ G2kFail497 s := by
  by_contra hcon
  unfold RowFail497 C2Fail497 G2kFail497 at hcon
  push_neg at hcon
  obtain ⟨hR, hC, hG⟩ := hcon
  apply h
  show RowPass497 s ∧ C2Pass497 s ∧ G2kPass497 s
  refine ⟨fun i j hij x => hR i j hij x,
    fun i j hij => hC i j hij, fun i j hij => hG i j hij⟩

/-- **Terminal Z bound.** Term497 + Inv ⇒
`1/2^k ≤ Z438 X' W gam`, via Sub457 `terminal_Z455`
(= Sub441 `two_sided438` + `Z438_eq_Zval455` bridge) at the
canonical `(BOf497, pOf497)`. -/
theorem terminalZ497 {k N : ℕ} {S : Finset (ZMod N)} {α : ℝ}
    {s : State497 k N} (hInv : Inv497 S α s) (hTerm : Term497 s) :
    1 / (2 : ℝ) ^ k ≤ Z438 s.X' s.W s.gam := by
  obtain ⟨hmpos, hm, _hXS, _hWS, hgpos, _hg1, _hgf, _hr, _hB⟩ := hInv
  obtain ⟨hrow, hC2, hG2k⟩ := hTerm
  have hXne : ∀ i, (s.X' i).Nonempty :=
    fun i => Finset.card_pos.mp (lt_of_lt_of_le hmpos (hm i))
  have hp := pOf497_spec hgpos
  have hFB := kernel455_bounds455 (X' := s.X') (W := s.W)
    (B := BOf497 s.gam)
    (BOf497_ge_one hgpos) (fun j => inv_le_BOf497 hgpos j) hgpos
  exact terminal_Z455 hXne (BOf497_ge_one hgpos)
    (le_trans (by norm_num) hp.1) hp.2.1 hp.2.2
    hFB hrow hC2 hG2k

/-! ## §3. Successor bundle, Row interface, C2/G2k package -/

/-- Successor data package at fail coordinate `j` with gain
`δ` and volume exponent `e`: monotone densities, gain
`gam_j(1+δ) ≤ gam'_j`, ratio form preserved, update shape
(Sub556 verbatim: only coordinate `j` moves), `X'' ⊆ S`,
`W''` doubled from `S`, card-volume
`gam_j^e·|X'_j| ≤ |X''_j|` and `≤ |B''_j|`. -/
def SuccBundle497 {k N : ℕ} (S : Finset (ZMod N)) (s : State497 k N)
    (j : Fin k) (X'' W'' B'' : Fin k → Finset (ZMod N))
    (gam'' : Fin k → ℝ) (δ : ℝ) (e : ℕ) : Prop :=
  (∀ ℓ, s.gam ℓ ≤ gam'' ℓ) ∧ s.gam j * (1 + δ) ≤ gam'' j ∧
  (∀ ℓ, 0 < gam'' ℓ) ∧ (∀ ℓ, gam'' ℓ ≤ 1) ∧
  (∀ ℓ, gam'' ℓ = ((W'' ℓ).card : ℝ) / ((B'' ℓ).card : ℝ)) ∧
  X'' = Function.update s.X' j (X'' j) ∧
  W'' = Function.update s.W j (W'' j) ∧
  B'' = Function.update s.B j (B'' j) ∧
  gam'' = Function.update s.gam j (gam'' j) ∧
  (∀ ℓ, X'' ℓ ⊆ S) ∧ (∀ ℓ, ∀ w ∈ W'' ℓ, ∃ z ∈ S, w = z + z) ∧
  (s.gam j) ^ e * ((s.X' j).card : ℝ) ≤ ((X'' j).card : ℝ) ∧
  (s.gam j) ^ e * ((s.X' j).card : ℝ) ≤ ((B'' j).card : ℝ) ∧
  (∀ ℓ, (B'' ℓ).Nonempty)

/-- **Row interface (assumed).** RowFail (kernel form) ⇒ a
`SuccBundle497` successor with gain `1 + dR497 k` and volume
exponent `2`.  Strictly stronger than Sub555 `row_gain496`
(see `.md`): trigger without `hDev`/`OutSpanDev452`, gain at
the `c/(9216k²)²` scale, and `|X''_j|`, `|B''_j|` lower bounds. -/
def RowGain497 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ)
    (s : State497 k N), Inv497 S α s → RowFail497 s →
    ∃ j X'' W'' B'' gam'',
      SuccBundle497 S s j X'' W'' B'' gam'' (dR497 k) 2

/-- **Successor package (C2/G2k).** Stated to match Sub556
`c2_gain496`/`g2k_gain496` outputs verbatim (gain factors
`dC497`/`dG497`, `B'' = P` thin translate, volume exponents
`2` resp. `2k`).  Proved below (`successor497_proved`). -/
def Successor497 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ), 0 < k →
    ∀ s : State497 k N, Inv497 S α s →
    ((h : C2Fail497 s) →
      ∃ j X'' W'' B'' gam'',
        SuccBundle497 S s j X'' W'' B'' gam'' (dC497 k) 2) ∧
    ((h : G2kFail497 s) →
      ∃ j X'' W'' B'' gam'',
        SuccBundle497 S s j X'' W'' B'' gam'' (dG497 k) (2 * k))

/-- C2 successor package from Sub556 `c2_gain496`
(`B'' := update B j P`, `P = x₀ + T`). -/
theorem succC2_497 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {S : Finset (ZMod N)} {α : ℝ} {s : State497 k N}
    (hInv : Inv497 S α s) (hfail : C2Fail497 s) :
    ∃ j X'' W'' B'' gam'',
      SuccBundle497 S s j X'' W'' B'' gam'' (dC497 k) 2 := by
  obtain ⟨hmpos, hm, hXS, hWS, hgpos, hg1, _hgf, hratio, hBne⟩ := hInv
  obtain ⟨i, j, hij, hgt⟩ := hfail
  have hXne : ∀ i, (s.X' i).Nonempty :=
    fun i => Finset.card_pos.mp (lt_of_lt_of_le hmpos (hm i))
  have hp16 : 16 ≤ pOf497 s.gam := (pOf497_spec hgpos).1
  obtain ⟨i₀, j₀, _hij₀, _r, _hr, _xs, _x₀, _hx₀, T, P, gam', X'', W'',
    _hTeq, _hTsub, _hTne, _hTprop, _hPdef, hPne, hPcard,
    hgam'def, hX''def, hW''def, hgainfac, hmono, hgam'pos, hgam'1,
    hX''S, hW''dbl, hgam'jW, _hgam'jT, hvolP, _hvolpr, _hmom,
    _hraw⟩ :=
    c2_gain496 (p := pOf497 s.gam) hk hp16 hXne hgpos hg1 hXS hWS
      ⟨i, j, hij, hgt⟩
  have hXjposR : (0 : ℝ) < ((s.X' j₀).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hXne j₀)
  have hvol : (s.gam j₀) ^ 2 * ((s.X' j₀).card : ℝ) ≤ (P.card : ℝ) :=
    (le_div_iff₀ hXjposR).mp hvolP
  have hXj : X'' j₀ = T := by rw [hX''def, Function.update_self]
  have hWj : W'' j₀ = s.W j₀ ∩ P := by rw [hW''def, Function.update_self]
  have hgamj : gam' j₀ = density438 (s.W j₀) P := by
    rw [hgam'def, Function.update_self]
  refine ⟨j₀, X'', W'', Function.update s.B j₀ P, gam', hmono, hgainfac,
    hgam'pos, hgam'1, ?_, ?_, ?_, ?_, ?_, hX''S, hW''dbl, ?_, ?_, ?_⟩
  · intro ℓ
    by_cases hℓ : ℓ = j₀
    · subst hℓ
      rw [Function.update_self]
      exact hgam'jW
    · have hg1 : gam' ℓ = s.gam ℓ := by
        rw [hgam'def, Function.update_of_ne hℓ]
      have hW1 : W'' ℓ = s.W ℓ := by
        rw [hW''def, Function.update_of_ne hℓ]
      have hB1 : (Function.update s.B j₀ P) ℓ = s.B ℓ :=
        Function.update_of_ne hℓ _ _
      rw [hg1, hW1, hB1]
      exact hratio ℓ
  · rw [hXj]
    exact hX''def
  · rw [hWj]
    exact hW''def
  · rw [Function.update_self]
  · rw [hgamj]
    exact hgam'def
  · rw [hXj]
    have hcardXT : ((T.card : ℝ)) = (P.card : ℝ) := by
      exact_mod_cast hPcard.symm
    rw [hcardXT]
    exact hvol
  · rw [Function.update_self]
    exact hvol
  · intro ℓ
    by_cases hℓ : ℓ = j₀
    · subst hℓ
      rw [Function.update_self]
      exact hPne
    · rw [Function.update_of_ne hℓ]
      exact hBne ℓ

/-- G2k successor package from Sub556 `g2k_gain496`
(volume exponent `2k`, gain `dG497`). -/
theorem succG2k_497 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {S : Finset (ZMod N)} {α : ℝ} {s : State497 k N}
    (hInv : Inv497 S α s) (hfail : G2kFail497 s) :
    ∃ j X'' W'' B'' gam'',
      SuccBundle497 S s j X'' W'' B'' gam'' (dG497 k) (2 * k) := by
  obtain ⟨hmpos, hm, hXS, hWS, hgpos, hg1, _hgf, hratio, hBne⟩ := hInv
  obtain ⟨i, j, hij, hgt⟩ := hfail
  have hXne : ∀ i, (s.X' i).Nonempty :=
    fun i => Finset.card_pos.mp (lt_of_lt_of_le hmpos (hm i))
  have hp16 : 16 ≤ pOf497 s.gam := (pOf497_spec hgpos).1
  obtain ⟨i₀, j₀, _hij₀, _r, _hr, _xs, _x₀, _hx₀, T, P, gam', X'', W'',
    _hTeq, _hTsub, _hTne, _hTprop, _hPdef, hPne, hPcard,
    hgam'def, hX''def, hW''def, hgainfac, hmono, hgam'pos, hgam'1,
    hX''S, hW''dbl, hgam'jW, _hgam'jT, hvolP, _hvolpr, _hmom,
    _hraw⟩ :=
    g2k_gain496 (p := pOf497 s.gam) hk hp16 hXne hgpos hg1 hXS hWS
      ⟨i, j, hij, hgt⟩
  have hXjposR : (0 : ℝ) < ((s.X' j₀).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hXne j₀)
  have hvol : (s.gam j₀) ^ (2 * k) * ((s.X' j₀).card : ℝ) ≤ (P.card : ℝ) :=
    (le_div_iff₀ hXjposR).mp hvolP
  have hXj : X'' j₀ = T := by rw [hX''def, Function.update_self]
  have hWj : W'' j₀ = s.W j₀ ∩ P := by rw [hW''def, Function.update_self]
  have hgamj : gam' j₀ = density438 (s.W j₀) P := by
    rw [hgam'def, Function.update_self]
  refine ⟨j₀, X'', W'', Function.update s.B j₀ P, gam', hmono, hgainfac,
    hgam'pos, hgam'1, ?_, ?_, ?_, ?_, ?_, hX''S, hW''dbl, ?_, ?_, ?_⟩
  · intro ℓ
    by_cases hℓ : ℓ = j₀
    · subst hℓ
      rw [Function.update_self]
      exact hgam'jW
    · have hg1 : gam' ℓ = s.gam ℓ := by
        rw [hgam'def, Function.update_of_ne hℓ]
      have hW1 : W'' ℓ = s.W ℓ := by
        rw [hW''def, Function.update_of_ne hℓ]
      have hB1 : (Function.update s.B j₀ P) ℓ = s.B ℓ :=
        Function.update_of_ne hℓ _ _
      rw [hg1, hW1, hB1]
      exact hratio ℓ
  · rw [hXj]
    exact hX''def
  · rw [hWj]
    exact hW''def
  · rw [Function.update_self]
  · rw [hgamj]
    exact hgam'def
  · rw [hXj]
    have hcardXT : ((T.card : ℝ)) = (P.card : ℝ) := by
      exact_mod_cast hPcard.symm
    rw [hcardXT]
    exact hvol
  · rw [Function.update_self]
    exact hvol
  · intro ℓ
    by_cases hℓ : ℓ = j₀
    · subst hℓ
      rw [Function.update_self]
      exact hPne
    · rw [Function.update_of_ne hℓ]
      exact hBne ℓ

/-- The C2/G2k successor package is **proved** in tree form
(Sub556 `c2_gain496`/`g2k_gain496`, repackaged above). -/
theorem successor497_proved : Successor497 := by
  intro k N _inst S α hk s hInv
  exact ⟨fun hf => succC2_497 hk hInv hf,
    fun hf => succG2k_497 hk hInv hf⟩

/-! ## §4. Gain comparisons and the uniform product gain -/

theorem dR497_pos {k : ℕ} (hk : 0 < k) : 0 < dR497 k := by
  unfold dR497
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_pos c496_pos496
    (pow_pos (mul_pos (by norm_num) (pow_pos hkR 2)) 2)

theorem dR497_le_dC497 {k : ℕ} (hk : 0 < k) :
    dR497 k ≤ dC497 k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast hk)
    nlinarith
  have hle : 9216 * (k : ℝ) ^ 2 ≤ (9216 * (k : ℝ) ^ 2) ^ 2 := by
    nlinarith [hk1, sq_nonneg (9216 * (k : ℝ) ^ 2 - 1)]
  unfold dR497 dC497
  exact div_le_div_of_nonneg_left c496_pos496.le
    (mul_pos (by norm_num) (pow_pos hkR 2)) hle

theorem dC497_le_dG497 {k : ℕ} (hk : 0 < k) :
    dC497 k ≤ dG497 k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (k : ℝ) * (9216 * (k : ℝ) - 1) :=
      mul_nonneg hkR.le (by linarith)
    nlinarith [hnn]
  unfold dC497 dG497
  exact div_le_div_of_nonneg_left c496_pos496.le hkR hle

theorem dmin497_eq_dR {k : ℕ} (hk : 0 < k) :
    dmin497 k = dR497 k := by
  unfold dmin497
  exact min_eq_left (le_min (dR497_le_dC497 hk)
    (le_trans (dR497_le_dC497 hk) (dC497_le_dG497 hk)))

theorem dmin497_pos {k : ℕ} (hk : 0 < k) : 0 < dmin497 k := by
  rw [dmin497_eq_dR hk]
  exact dR497_pos hk

theorem dR497_le_one {k : ℕ} (hk : 0 < k) : dR497 k ≤ 1 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold dR497
  rw [div_le_one (pow_pos (mul_pos (by norm_num) (pow_pos hkR 2)) 2)]
  refine le_trans c496_le_one496 ?_
  have h1 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast hk)
    nlinarith
  exact one_le_pow₀ h1

theorem dmin497_le_one {k : ℕ} (hk : 0 < k) : dmin497 k ≤ 1 := by
  rw [dmin497_eq_dR hk]
  exact dR497_le_one hk

theorem dmin497_le_dC {k : ℕ} (hk : 0 < k) :
    dmin497 k ≤ dC497 k := by
  rw [dmin497_eq_dR hk]
  exact dR497_le_dC497 hk

theorem dmin497_le_dG {k : ℕ} (hk : 0 < k) :
    dmin497 k ≤ dG497 k := by
  rw [dmin497_eq_dR hk]
  exact le_trans (dR497_le_dC497 hk) (dC497_le_dG497 hk)

/-- `γ^e ≥ exp(-LossMax)` from the floor `γ ≥ α²/2` and
`e ≤ 2k` (the volume ratio behind every successor). -/
theorem pow_gam_ge_exp_neg497 {k : ℕ} {α gamj : ℝ} {e : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hgpos : 0 < gamj)
    (hgfloor : α ^ 2 / 2 ≤ gamj) (he : e ≤ 2 * k) :
    Real.exp (-(LossMax497 k α)) ≤ gamj ^ e := by
  have hLa := La497_nonneg hα0 hα1
  have hfloorpos : (0 : ℝ) < α ^ 2 / 2 :=
    div_pos (pow_pos hα0 2) (by norm_num)
  have hlogge : Real.log (α ^ 2 / 2) ≤ Real.log gamj :=
    Real.log_le_log hfloorpos hgfloor
  have hLaeq : Lα497 α = -Real.log (α ^ 2 / 2) := by
    unfold Lα497
    rw [Real.log_inv]
  have hexp_eq : gamj ^ e = Real.exp ((e : ℝ) * Real.log gamj) := by
    rw [Real.exp_nat_mul, Real.exp_log hgpos]
  rw [hexp_eq]
  apply Real.exp_le_exp.mpr
  have heR : (e : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast he
  have hLa2 : (e : ℝ) * Lα497 α ≤ (2 * (k : ℝ)) * Lα497 α :=
    mul_le_mul_of_nonneg_right heR hLa
  have h1 : (e : ℝ) * Real.log (α ^ 2 / 2) ≤
      (e : ℝ) * Real.log gamj :=
    mul_le_mul_of_nonneg_left hlogge (Nat.cast_nonneg e)
  unfold LossMax497
  rw [hLaeq] at hLa2 ⊢
  linarith [hLa2, h1]

/-- Assemble the next state from a successor bundle:
`m' := min m |X''_j|`, exp-loss tape step, uniform product
gain at `dmin497`. -/
theorem step_of_bundle497 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : State497 k N}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hInv : Inv497 S α s)
    {j : Fin k} {X'' W'' B'' : Fin k → Finset (ZMod N)}
    {gam'' : Fin k → ℝ} {δ : ℝ} {e : ℕ}
    (hb : SuccBundle497 S s j X'' W'' B'' gam'' δ e)
    (hdmin : dmin497 k ≤ δ) (he : e ≤ 2 * k) :
    ∃ t : State497 k N, Inv497 S α t ∧
      Real.exp (-(LossMax497 k α)) * (s.m : ℝ) ≤ (t.m : ℝ) ∧
      (∀ ℓ, s.gam ℓ ≤ t.gam ℓ) ∧
      (∃ j', s.gam j' * (1 + dmin497 k) ≤ t.gam j') := by
  obtain ⟨hmpos, hm, _hXSs, _hWSs, hgpos, _hg1, hgfloor, _hr, _hBs⟩ := hInv
  obtain ⟨hmono, hgain, hgampos, hgam1, hgratio, hXupd, _hWupd,
    _hBupd, _hgamupd, hX''S, hW''dbl, hvolX, _hvolB, hB''ne⟩ := hb
  have hXjne : (s.X' j).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hmpos (hm j))
  have hXjposR : (0 : ℝ) < ((s.X' j).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXjne
  have hX''jposR : (0 : ℝ) < ((X'' j).card : ℝ) :=
    lt_of_lt_of_le
      (mul_pos (pow_pos (hgpos j) e) hXjposR) hvolX
  have hm'pos : 0 < min s.m (X'' j).card :=
    lt_min hmpos (Nat.cast_pos.mp hX''jposR)
  refine ⟨⟨X'', W'', B'', gam'', min s.m (X'' j).card⟩, ?_, ?_, hmono,
    ⟨j, ?_⟩⟩
  · refine ⟨hm'pos, ?_, hX''S, hW''dbl, hgampos, hgam1, ?_, hgratio,
      hB''ne⟩
    · intro i
      dsimp only
      by_cases hi : i = j
      · subst hi
        exact Nat.min_le_right _ _
      · have hXi : X'' i = s.X' i := by
          rw [hXupd, Function.update_of_ne hi]
        rw [hXi]
        exact le_trans (Nat.min_le_left _ _) (hm i)
    · intro ℓ
      exact le_trans (hgfloor ℓ) (hmono ℓ)
  · have hγe := pow_gam_ge_exp_neg497 hα0 hα1 (hgpos j) (hgfloor j) he
    have hLossnn : 0 ≤ LossMax497 k α := LossMax497_nonneg hα0 hα1
    have hexp1 : Real.exp (-(LossMax497 k α)) ≤ (1 : ℝ) := by
      have h := Real.exp_le_exp.mpr
        (show -(LossMax497 k α) ≤ (0 : ℝ) by linarith [hLossnn])
      simpa using h
    have hcast : ((min s.m (X'' j).card : ℕ) : ℝ) =
        min (s.m : ℝ) ((X'' j).card : ℝ) := Nat.cast_min _ _
    dsimp only
    rw [hcast]
    apply le_min
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) hexp1
    · calc Real.exp (-(LossMax497 k α)) * (s.m : ℝ)
          ≤ (s.gam j) ^ e * (s.m : ℝ) :=
            mul_le_mul_of_nonneg_right hγe (Nat.cast_nonneg _)
        _ ≤ (s.gam j) ^ e * ((s.X' j).card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hm j)
              (pow_nonneg (hgpos j).le e)
        _ ≤ ((X'' j).card : ℝ) := hvolX
  · exact le_trans
      (mul_le_mul_of_nonneg_left
        (show (1 : ℝ) + dmin497 k ≤ 1 + δ by linarith [hdmin])
        (hgpos j).le) hgain

/-- One nonterminal step: fail dichotomy (`fail497_of_not_term`)
cases into `RowGain497` / `succC2_497` / `succG2k_497`, then
`step_of_bundle497`. -/
theorem step497_of_not_term {k N : ℕ} [NeZero N] (hk : 0 < k)
    {S : Finset (ZMod N)} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hRow : RowGain497) {s : State497 k N}
    (hInv : Inv497 S α s) (hnt : ¬ Term497 s) :
    ∃ t : State497 k N, Inv497 S α t ∧
      Real.exp (-(LossMax497 k α)) * (s.m : ℝ) ≤ (t.m : ℝ) ∧
      (∀ ℓ, s.gam ℓ ≤ t.gam ℓ) ∧
      (∃ j', s.gam j' * (1 + dmin497 k) ≤ t.gam j') := by
  rcases fail497_of_not_term hnt with hf | hf | hf
  · obtain ⟨j, X'', W'', B'', gam'', hb⟩ := hRow S α s hInv hf
    exact step_of_bundle497 hα0 hα1 hInv hb
      (le_of_eq (dmin497_eq_dR hk)) (by omega)
  · obtain ⟨j, X'', W'', B'', gam'', hb⟩ := succC2_497 hk hInv hf
    exact step_of_bundle497 hα0 hα1 hInv hb
      (dmin497_le_dC hk) (by omega)
  · obtain ⟨j, X'', W'', B'', gam'', hb⟩ := succG2k_497 hk hInv hf
    exact step_of_bundle497 hα0 hα1 hInv hb
      (dmin497_le_dG hk) (le_refl _)

/-! ## §5. Ledger numerics: `Lα ≤ 9000H`, total loss, steps -/

/-- `Lα = log 2 + 2 log α⁻¹ ≤ 9000·H442 k` from the Config
floor (Sub447 `log_alpha_inv_le442`: `log α⁻¹ ≤ 4000H`). -/
theorem La497_le {k : ℕ} (hk2 : 2 ≤ k) {α : ℝ}
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) :
    Lα497 α ≤ 9000 * H442 k := by
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd (by omega))
  have hα0 : 0 < α :=
    lt_of_lt_of_le
      (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hDdpos 4))) hαlow
  have hlog := log_alpha_inv_le442 hk2 hαlow
  have heq : Lα497 α = Real.log 2 + 2 * Real.log α⁻¹ := by
    have hαne : α ≠ 0 := hα0.ne'
    have h2 : (α ^ 2 / 2)⁻¹ = 2 * (α⁻¹) ^ 2 := by
      field_simp
    unfold Lα497
    rw [h2, Real.log_mul (by norm_num) (pow_ne_zero 2 (inv_ne_zero hαne)),
      Real.log_pow]
    push_cast
    ring
  rw [heq]
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one442
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  linarith [hlog, hlog2, hH1]

/-- Initial product log: `log (∏_j α)⁻¹ ≤ k·Lα`. -/
theorem log_inv_prod_const497 {k : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.log (∏ _j : Fin k, α)⁻¹ ≤ (k : ℝ) * Lα497 α := by
  have hprod : (∏ _j : Fin k, α) = α ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  have hfloorpos : (0 : ℝ) < α ^ 2 / 2 :=
    div_pos (pow_pos hα0 2) (by norm_num)
  have hle : (α ^ k)⁻¹ ≤ ((α ^ 2 / 2) ^ k)⁻¹ :=
    inv_anti₀ (pow_pos hfloorpos k)
      (pow_le_pow_left₀ hfloorpos.le (half_sq_le497 hα0 hα1) k)
  have hlog := Real.log_le_log (inv_pos.mpr (pow_pos hα0 k)) hle
  have heq : Real.log ((α ^ 2 / 2) ^ k)⁻¹ = (k : ℝ) * Lα497 α := by
    rw [Real.log_inv, Real.log_pow]
    unfold Lα497
    rw [Real.log_inv]
    push_cast
    ring
  rwa [heq] at hlog

/-- **Total-loss bound.** At `C1_497 = 10^130` (Sub553's
`C1_496`, not enlarged): with `dmin = dR497`
(`2/dmin ≤ 10^10·k⁴` via `c496 ≥ 1/24`),
`n0·LossMax ≤ C1_497·k^10·H^7`.  Numerics: steps
`≤ 10^10·k⁵·Lα ≤ 9×10^13·k⁵H`, loss/step `≤ 18000·kH`,
total `≤ 1.62×10^18·k⁶H² ≤ 10^130·k^10·H^7` (`k,H ≥ 1`). -/
theorem loss_bound497 {k n0 : ℕ} (hk : 9216 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α)
    (hn0 : (n0 : ℝ) ≤ (2 / dmin497 k) * ((k : ℝ) * Lα497 α)) :
    (n0 : ℝ) * LossMax497 k α ≤
      C1_497 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hk0 : 0 < k := by omega
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hLa0 := La497_nonneg hα0 hα1
  have hLale := La497_le (show 2 ≤ k by omega) hαlow
  have hLossnn : 0 ≤ LossMax497 k α := LossMax497_nonneg hα0 hα1
  have hc496ge : (1 : ℝ) / 24 ≤ c496 := by
    unfold c496
    have h := Real.log_two_gt_d9
    linarith
  have hc496pos : 0 < c496 := c496_pos496
  have hdenspos : (0 : ℝ) < (9216 * (k : ℝ) ^ 2) ^ 2 :=
    pow_pos (mul_pos (by norm_num) (pow_pos hkposR 2)) 2
  have h2d : (2 : ℝ) / dmin497 k ≤ (10 : ℝ) ^ 10 * (k : ℝ) ^ 4 := by
    rw [dmin497_eq_dR hk0]
    have heq : (2 : ℝ) / dR497 k =
        2 * (9216 * (k : ℝ) ^ 2) ^ 2 / c496 := by
      unfold dR497
      field_simp [hc496pos.ne', hdenspos.ne']
    rw [heq]
    calc 2 * (9216 * (k : ℝ) ^ 2) ^ 2 / c496
        ≤ 2 * (9216 * (k : ℝ) ^ 2) ^ 2 / (1 / 24) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hc496ge
      _ = 48 * (9216 * (k : ℝ) ^ 2) ^ 2 := by ring
      _ = (48 * 9216 ^ 2) * (k : ℝ) ^ 4 := by ring
      _ ≤ (10 : ℝ) ^ 10 * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (pow_nonneg hkposR.le 4)
  have hmono : (k : ℝ) ^ 6 * (H442 k) ^ 2 ≤
      (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (by norm_num))
      (pow_le_pow_right₀ hH1 (by norm_num))
      (pow_nonneg (H442_pos k).le 2) (pow_nonneg hkposR.le 10)
  have hcoeff : (2 * (10 : ℝ) ^ 10) * 9000 ^ 2 ≤ C1_497 := by
    rw [C1_497_eq]
    calc (2 * (10 : ℝ) ^ 10) * 9000 ^ 2 ≤ (10 : ℝ) ^ 19 := by norm_num
      _ ≤ C1_496 := by
          unfold C1_496
          exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc (n0 : ℝ) * LossMax497 k α
      ≤ ((2 / dmin497 k) * ((k : ℝ) * Lα497 α)) * LossMax497 k α :=
        mul_le_mul_of_nonneg_right hn0 hLossnn
    _ = (2 / dmin497 k) * (2 * (k : ℝ) ^ 2 * (Lα497 α) ^ 2) := by
        unfold LossMax497
        ring
    _ ≤ ((10 : ℝ) ^ 10 * (k : ℝ) ^ 4) *
          (2 * (k : ℝ) ^ 2 * (Lα497 α) ^ 2) :=
        mul_le_mul_of_nonneg_right h2d (by positivity)
    _ = (2 * (10 : ℝ) ^ 10) * ((k : ℝ) ^ 6 * (Lα497 α) ^ 2) := by ring
    _ ≤ (2 * (10 : ℝ) ^ 10) * ((k : ℝ) ^ 6 * (9000 * H442 k) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLa0 hLale 2)
            (pow_nonneg hkposR.le 6)) (by positivity)
    _ = ((2 * (10 : ℝ) ^ 10) * 9000 ^ 2) *
          ((k : ℝ) ^ 6 * (H442 k) ^ 2) := by ring
    _ ≤ C1_497 * ((k : ℝ) ^ 6 * (H442 k) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff
          (mul_nonneg (pow_nonneg hkposR.le 6)
            (pow_nonneg (H442_pos k).le 2))
    _ ≤ C1_497 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_left hmono C1_497_nonneg
    _ = C1_497 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring

/-! ## §6. Main theorem -/

/-- **Config from successor gains.** For `k ≥ k0_496 = 9216`
(Sub553), modulo the Row interface `RowGain497` (C2/G2k
discharged by Sub556 via `successor497_proved`):
`Config (C438Of C1_496) k`, `C1_496 = 10^130`.

Initial step (whole group, Sub455 density-linked form):
`X'_i = S`, `W_j = S.image (·+·)` (diagonal doubles;
card `= |S|` by `injective_add_self_of_odd`, `N` odd),
`B_j = univ`, `gam_j = α = |S|/N ≥ α²/2`, `m = |S|`.
Terminal step: `Term497` (all `two_sided438` passes) ⇒
`Z438 ≥ 2^{-k}` (`terminalZ497`), volume
`Vol438 C1_496` by the exp-loss tape, tuple by
`config438_of_count` + `dom438_arith` (Sub440). -/
theorem config497_of_gains {k : ℕ} (hk : k0_496 ≤ k)
    (hRow : RowGain497) :
    Sub437Scaled435.Config (C438Of C1_496) k := by
  have hk9216 : 9216 ≤ k := hk
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  intro N _instN hNodd S hdensity hthr
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set α : ℝ := (S.card : ℝ) / (N : ℝ) with hαdef
  have hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α := by
    rw [hαdef, le_div_iff₀ hNpos]
    exact hdensity
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one hNpos]
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd (by omega))
  have hα0 : (0 : ℝ) < α :=
    lt_of_lt_of_le
      (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hDdpos 4))) hαlow
  have hαneq : (N : ℝ) * α = (S.card : ℝ) := by
    rw [hαdef, mul_div_cancel₀ _ hNpos.ne']
  have hScardpos : 0 < S.card := by
    have h : (0 : ℝ) < (S.card : ℝ) := by
      rw [← hαneq]
      exact mul_pos hNpos hα0
    exact_mod_cast h
  -- Initial whole-group state.
  set s0 : State497 k N :=
    ⟨fun _ => S, fun _ => S.image (fun z => z + z), fun _ => Finset.univ,
      fun _ => α, S.card⟩ with hs0def
  have hinj : Function.Injective (fun z : ZMod N => z + z) :=
    injective_add_self_of_odd (N := N) hNodd
  have hInv0 : Inv497 S α s0 := by
    refine ⟨hScardpos, fun i => le_refl _, fun i => Finset.Subset.refl _,
      ?_, fun j => hα0, fun j => hα1, ?_, ?_,
      fun j => ⟨0, Finset.mem_univ 0⟩⟩
    · intro j w hw
      have hw' : w ∈ S.image (fun z => z + z) := hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw'
      exact ⟨z, hz, rfl⟩
    · intro j
      exact half_sq_le497 hα0 hα1
    · intro j
      have hcard : (S.image (fun z => z + z)).card = S.card :=
        Finset.card_image_of_injective S hinj
      have huniv : (Finset.univ : Finset (ZMod N)).card = N := by
        rw [Finset.card_univ, ZMod.card N]
      show α = ((S.image (fun z => z + z)).card : ℝ) /
        ((Finset.univ : Finset (ZMod N)).card : ℝ)
      rw [hcard, huniv]
  -- Dependent-choice step spec (Sub457 machine).
  have hstep497 : ∀ s : State497 k N, Inv497 S α s →
      ∃ t, Real.exp (-(LossMax497 k α)) * (s.m : ℝ) ≤ (t.m : ℝ) ∧
        Inv497 S α t ∧ (Term497 s → t = s) ∧
        (¬ Term497 s →
          (∏ j, s.gam j) * (1 + dmin497 k) ≤ ∏ j, t.gam j) := by
    intro s hInv
    by_cases hTerm : Term497 s
    · refine ⟨s, ?_, hInv, fun _ => rfl, fun hnt => (hnt hTerm).elim⟩
      have hexp1 : Real.exp (-(LossMax497 k α)) ≤ (1 : ℝ) := by
        have h := Real.exp_le_exp.mpr
          (show -(LossMax497 k α) ≤ (0 : ℝ) by
            have hnn : 0 ≤ LossMax497 k α := LossMax497_nonneg hα0 hα1
            linarith)
        simpa using h
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hexp1
    · obtain ⟨t, hIt, hStepM, hmono, hgainj⟩ :=
        step497_of_not_term hk0 hα0 hα1 hRow hInv hTerm
      refine ⟨t, hStepM, hIt, fun ht => (hTerm ht).elim, fun _ => ?_⟩
      obtain ⟨-, -, -, -, hgpos, -, -, -, -⟩ := hInv
      exact prod_gain_single438 hgpos hmono hgainj
  obtain ⟨seq, n0, hseq0, hInvSeq, hStepSeq, hTermSeq, _hbefore,
    hn0bound⟩ :=
    exists_terminal_seq455 (State := State497 k N)
      (Inv := Inv497 S α)
      (Step := fun s t => Real.exp (-(LossMax497 k α)) * (s.m : ℝ) ≤
        (t.m : ℝ))
      (Term := Term497) (Φ := fun s => ∏ j, s.gam j)
      (δ := dmin497 k) (init := s0)
      hInv0 hstep497 (dmin497_pos hk0) (dmin497_le_one hk0)
      (fun s hs => by
        obtain ⟨-, -, -, -, hgpos, -, -, -, -⟩ := hs
        exact Finset.prod_pos fun j _ => hgpos j)
      (fun s hs => by
        obtain ⟨-, -, -, -, hgpos, hg1, -, -, -⟩ := hs
        exact Finset.prod_le_one₀ (fun j _ => (hgpos j).le)
          (fun j _ => hg1 j))
  have hn0loss : (n0 : ℝ) ≤
      (2 / dmin497 k) * ((k : ℝ) * Lα497 α) := by
    refine le_trans hn0bound ?_
    apply mul_le_mul_of_nonneg_left _
      (div_nonneg (by norm_num) (dmin497_pos hk0).le)
    have hprod0 : (∏ j, s0.gam j) = ∏ _j : Fin k, α :=
      Finset.prod_congr rfl (fun j _ => rfl)
    rw [hprod0]
    exact log_inv_prod_const497 hα0 hα1
  have htotloss : (n0 : ℝ) * LossMax497 k α ≤
      C1_497 * (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    loss_bound497 hk9216 hα0 hα1 hαlow hn0loss
  -- Terminal tuple.
  have hInvT := hInvSeq n0
  have hZ : 1 / (2 : ℝ) ^ k ≤ Z438 (seq n0).X' (seq n0).W (seq n0).gam :=
    terminalZ497 hInvT hTermSeq
  obtain ⟨hmpos, hm, _hXST, _hWST, hgpos, _hg1T, hgfloorT, _hrT,
    _hBT⟩ := hInvT
  have hVol : Vol438 C1_496 α k N (seq n0).m := by
    have htape := iter_exp442 (s := fun t => ((seq t).m : ℝ))
      (c := fun _ => LossMax497 k α) (s0 := ((s0).m : ℝ))
      (fun _ => LossMax497_nonneg hα0 hα1) (fun t => hStepSeq t)
      (by rw [hseq0]) n0
    have hsum : (∑ _i ∈ Finset.range n0, LossMax497 k α) =
        (n0 : ℝ) * LossMax497 k α := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum] at htape
    have hs0m : ((s0).m : ℝ) = (N : ℝ) * α := by
      show ((S.card : ℝ)) = (N : ℝ) * α
      exact hαneq.symm
    unfold Vol438
    have hH442eq : H442 k = Real.log (2 * (k : ℝ)) + 1 := rfl
    have hC1eq : C1_497 = C1_496 := rfl
    calc (N : ℝ) * α *
          Real.exp (-(C1_496 * (k : ℝ) ^ 10 *
            (Real.log (2 * (k : ℝ)) + 1) ^ 7))
        = ((s0).m : ℝ) *
            Real.exp (-(C1_497 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) := by
          rw [hs0m, ← hC1eq, ← hH442eq]
      _ ≤ ((s0).m : ℝ) *
            Real.exp (-((n0 : ℝ) * LossMax497 k α)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg htotloss))
            (Nat.cast_nonneg _)
      _ ≤ (((seq n0).m : ℕ) : ℝ) := htape
  have hDom : Dom438 (seq n0).X' (seq n0).gam (seq n0).m :=
    dom438_arith C1_496 C1_496_nonneg hk2 hmpos hm hVol hαlow hα1
      hgfloorT hthr
  obtain ⟨a, haS, hinj2, hpair⟩ :=
    config438_of_count hmpos hm hgpos _hXST _hWST hZ hDom
  exact ⟨a, haS, hinj2, hpair⟩

/-- Endpoint corollary: `∃ C > 0, ∃ k0, ∀ k ≥ k0, Config C k`
modulo `RowGain497` (Sub454 `config452_final` conclusion shape;
`C = C438Of C1_496`, `k0 = k0_496`). -/
theorem exists_config497 (hRow : RowGain497) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0, Sub437Scaled435.Config C k := by
  refine ⟨C438Of C1_496, ?_, k0_496, fun k hk => config497_of_gains hk hRow⟩
  unfold C438Of
  have h := C1_496_pos
  linarith

#print axioms succC2_497
#print axioms succG2k_497
#print axioms successor497_proved
#print axioms loss_bound497
#print axioms config497_of_gains
#print axioms exists_config497

end
end Erdos787Analytic.Sub559Iter
