import Erdos787Analytic.Sub556C2gain
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub448Recentre
import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub553Ledger

/-!
# Sub497 — Recentring the Sub556 thin piece: false for Bohr pieces,
# correct successor is the arbitrary piece `P` itself

Scratch only: `C:\Temp\opencode\sub497_recentre.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub558Recentre`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub497_recentre.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Verdict (read `StepSpec458` first: Sub460Terminal:843-934)

`Inv458` requires, per coordinate, a *centred regular Bohr* piece:
`γ j = gamma448 (W j) (Γv j) (ρv j) (cj j)`, `IsRegularBohr (Γv j) (ρv j)`,
`0 < ρv j ≤ 2`, `X' j ⊆ Bohr(Γv j, ρv j)`, `W j ⊆ Bohr(Γv j, ρv j)`
(Sub460Terminal:859-882), and `StepSpec458` (:931-934) requires an
`Inv458` successor at every state. The Sub556 successor piece
`P = x₀ + T` (`T` the tuple-box common neighbourhood
`box (Edge442 (W j) (X' i) (X' j)) xs`, `density438 (W j) P ≥ γ_j(1+δ)`,
`|P| ≥ γ_j²|X'_j|`) is not of that form.

* **Recentring to a same-`Γ` regular Bohr translate preserving the gain
  is false** (§1). `recentre497_false`: for *every* `L`, the claim
  `Recentre497Claim L` (some regular `ρ' ≤ ρ`, centre `z`, with
  `B' = z + Bohr(Γ,ρ') ⊆ B`, volume `|B'| ≥ |B|exp(-L)` and
  `dens_{B'}(W) ≥ γ(1+δ/2)`) fails already on the `Γ = ∅` model
  `N = 5, B = univ, W = P = T = {0}, γ = 1/5, δ = 1`: every Bohr
  translate is `univ` with density `1/5 < 3/10 = γ(1+δ/2)`, while
  `dens_P(W) = 1 ≥ γ(1+δ)`. (`Inv458` allows `Γv j = ∅`,
  Sub472Stepspec §1; at `Γ = ∅` also `floor265 = 0`, Sub472 (O4).)
  The averaging route cannot repair this: covering only gives a
  *lower* bound on the maximum density. The sharp quantitative
  obstruction is `not_gain_of_vol_floor497`: for `W = P`, a candidate
  piece with `|B'| ≥ |B|exp(-L)` and `(1+δ/2)exp(-L) > 1` cannot gain
  at all; with generous `L` the volume clause does not block, and a
  gain would require an *aligned small* piece
  `|B'| ≤ |W∩P|/(γ(1+δ/2))`, which the Sub556 data do not supply.

* **Correct successor (`successor497`, §2–§3): the piece is `P` itself,
  as an arbitrary finset.** `PieceState497` replaces
  `(Γv, ρv, cj)` by an arbitrary piece family `B`; `Inv497Core` keeps
  exactly the `Inv458` fields that do not mention Bohr sets
  (`mcards`, γ bounds incl. `α²/2 ≤ γ` and `exp(-5000H) ≤ γ`,
  `X' ⊆ S`, `W` doubled, `a/V` bounds, `a`-densities) with
  `γ_j = density438 (W_j) (B_j)`, `W_j ⊆ B_j`, `|X'_j| ≤ |B_j|`
  (cardinal consequence of `XsubB`, without the inclusion), and drops
  `reg`, `rho_pos`, `rho_le_two`, `XsubB`, `gamma448`-form. Dropped
  volume floor is replaced by explicit per-step real-cardinality and
  log-loss inequalities. `c2_successor497` / `g2k_successor497` build
  the successor from the Sub556 packages (`c2_gain496`/`g2k_gain496`)
  by one generic lemma (`successor497_of_package`): `B'_j = P`,
  `B'_ℓ = B_ℓ (ℓ≠j)`, `X'' = update X' j T`, `W'' = update W j (W_j∩P)`,
  `γ' = update γ j (density438 (W j) P)`, `a, V` frozen, gain factors
  `1 + c496/(9216k²)` resp. `1 + c496/k` verbatim, monotone `γ'`,
  `|P| ≥ γ_j²|X'_j|` resp. `γ_j^{2k}`, per-step log-loss
  `2·log γ_j⁻¹ ≤ 10000·H442 k` resp. `2k·log γ_j⁻¹ ≤ 10000·k·H442 k`,
  and `γ_j²·a·|B_j| ≤ |B'_j|` (so `L497` in exp form is
  `2·log γ_j⁻¹ + log a⁻¹ ≤ 10000H + log a⁻¹` for C2). Rank growth: `0`
  (no `Γ` is produced).

* **Compatibility (§5).** The fields of the Sub440 `config438_of_gains`
  `hStep` conclusion contain no `B_j` at all (`hStep_package497`), and
  the terminal `Z438` datum is `terminal_Z455` on `kernel455 X' W γ`
  (`terminal_Z497`): `two_sided438` (Sub441) is stated for abstract
  kernels `Fij` on the part subtypes with no Bohr hypothesis. The next
  C2/G2k extraction is exactly `c2_gain496`/`g2k_gain496`, whose
  hypotheses are `X'` nonempty, `γ ∈ (0,1]`, `X' ⊆ S`, `W` doubled and
  the moment failure — again no `B_j`. `trim438` (Sub438Trim) is pure
  counting on abstract `F, Xp`. What *does* need a Bohr `Γ` is the
  Row-mode extraction (`Cor438`/Sub334 `dens_gain_of_iiiV272`:
  endpoint link `X ⊆ Bohr(Γ,ρ)`, relative coefficients, `floor265`
  radius, rank `+1`) and the sampler transfer (`Sampler438`,
  `dens127` in a regular `Bohr(Γ',ρ')`); `discNorm442` itself is
  B-agnostic (its Fourier identity `discNorm442_eq442` needs only
  nonemptiness, with centre `β = |B|/|G|` for arbitrary `B`), but the
  extraction from a discrepancy to an active character is the Bohr
  step. **Not claimed here:** a Row-mode successor for arbitrary
  pieces. `successor497` closes the C2/G2k geometric gap; the Row
  mode (Sub555/discNorm route, sibling task) must be re-based on
  `B'_j = P` with `β' = |P|/|G|`, or Row steps must avoid coordinates
  already replaced by thin pieces. Details in the `.md`.

* **Ledger (§4).** `ledger497`: under C2-shaped gains at every step
  (`δ = c496/(9216k²)`, Sub556 `c2_steps_bound496`), initial floors
  `γ₀ⱼ ≥ exp(-5000H)`, per-step real costs `≤ 10000·k·H442 k` and
  initial size `≥ Nα·exp(-20000H²)`, the terminal size satisfies
  `Vol438 C1_497` with `C1_497 = 10^130` (= Sub553 `C1_496`; no
  enlargement needed: total C2 log-loss
  `≤ (2/δ)·5000kH·10000H ≤ 589824·5000·10000·k⁴H² ≈ 2.95×10¹³·k⁴H²
  ≤ 10¹²⁵·k¹⁰H⁷`, well inside Sub553's `10¹¹⁶·k·H¹¹`-per-step budget
  in total). Endpoint allows any `C`, so `C438Of C1_497` applies.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub460Terminal
open Erdos787Analytic.Sub553Ledger
open Erdos787Analytic.Sub556C2gain
open Erdos787Analytic.Sub436Prefix435

namespace Erdos787Analytic.Sub558Recentre

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Recentring to a regular Bohr translate is false -/

/-- The recentring claim to be refuted: from regular `B = Bohr(Γ,ρ)`,
`W ⊆ B`, `γ = |W|/|B|`, a thin translate piece `P = x₀ + T ⊆ B` with
`dens_P(W) ≥ γ(1+δ)`, produce a regular same-`Γ` Bohr translate
`B' = bohrSetAt448 Γ ρ' z ⊆ B` with half gain `γ(1+δ/2)` and volume
`|B'| ≥ |B|exp(-L)`. Quantified over all `L`. -/
def Recentre497Claim (L : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ)
    (B W P : Finset (ZMod N)) (γ δ : ℝ),
    0 < ρ → ρ ≤ 2 → IsRegularBohr Γ ρ → B = bohrSet Γ ρ → W ⊆ B →
    γ = ((W.card : ℝ)) / ((B.card : ℝ)) → P ⊆ B → P.Nonempty →
    0 < γ → γ ≤ 1 → 0 < δ → δ ≤ 1 →
    γ * (1 + δ) ≤ density438 W P →
    (∃ T : Finset (ZMod N), ∃ x₀ : ZMod N, P = T.image (fun y => x₀ + y)) →
    ∃ (ρ' : ℝ) (z : ZMod N),
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr Γ ρ' ∧
      bohrSetAt448 Γ ρ' z ⊆ B ∧
      ((B.card : ℝ)) * Real.exp (-L) ≤
        (((bohrSetAt448 Γ ρ' z).card : ℝ)) ∧
      γ * (1 + δ / 2) ≤ density438 W (bohrSetAt448 Γ ρ' z)

/-- `Bohr(∅, ρ) = univ` at every radius (root `bohrSet`). -/
theorem bohrSet_empty497 (ρ : ℝ) :
    bohrSet (∅ : Finset (AddChar G ℂ)) ρ = Finset.univ := by
  ext x
  simp [mem_bohrSet]

/-- `∅` is regular at every radius (the `Γ.card = 0` branch:
`δ ≤ 1/(100·0) = 0` contradicts `0 < δ`). -/
theorem isRegularBohr_empty497 (ρ : ℝ) :
    IsRegularBohr (∅ : Finset (AddChar G ℂ)) ρ := by
  intro δ hδ0 hδle
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, div_zero] at hδle
  linarith

/-- Every centred empty-`Γ` Bohr translate is `univ`, at every centre
and radius. -/
theorem bohrSetAt448_empty497 (ρ' : ℝ) (z : G) :
    bohrSetAt448 (∅ : Finset (AddChar G ℂ)) ρ' z = Finset.univ := by
  unfold bohrSetAt448
  rw [bohrSet_empty497]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => ⟨y - z, by abel⟩⟩

/-- **Recentring is false (`recentre497_false`).** For every `L`,
`Recentre497Claim L` fails on `N = 5, Γ = ∅, ρ = 1, B = univ,
W = P = T = {0}, x₀ = 0, γ = 1/5, δ = 1`: hypotheses hold
(`dens_P(W) = 1 ≥ (1/5)(1+1)`), but every candidate piece is `univ`
with density `1/5 < 3/10 = γ(1+δ/2)`, so the gain clause fails for
all `ρ', z` (the volume clause is not even needed). -/
theorem recentre497_false : ∀ L : ℝ, ¬ Recentre497Claim L := by
  intro L hclaim
  have hB : bohrSet (∅ : Finset (AddChar (ZMod 5) ℂ)) (1 : ℝ) =
      Finset.univ := bohrSet_empty497 1
  have hγdef : (1 : ℝ) / 5 =
      ((({0} : Finset (ZMod 5)).card : ℝ)) /
        ((bohrSet (∅ : Finset (AddChar (ZMod 5) ℂ)) (1 : ℝ)).card : ℝ) := by
    rw [hB]
    simp [Finset.card_univ, ZMod.card]
  have hdensP : density438 ({0} : Finset (ZMod 5)) ({0} : Finset (ZMod 5)) =
      (1 : ℝ) := by
    unfold density438
    simp
  have hgainP : (1 : ℝ) / 5 * (1 + 1) ≤
      density438 ({0} : Finset (ZMod 5)) ({0} : Finset (ZMod 5)) := by
    rw [hdensP]
    norm_num
  obtain ⟨ρ', z, _hρ'0, _hρ'le, _hreg', _hsub, _hvol, hgain⟩ :=
    hclaim (∅ : Finset (AddChar (ZMod 5) ℂ)) 1
      (bohrSet (∅ : Finset (AddChar (ZMod 5) ℂ)) (1 : ℝ))
      ({0} : Finset (ZMod 5)) ({0} : Finset (ZMod 5)) (1 / 5) 1
      one_pos (by norm_num) (isRegularBohr_empty497 1) rfl
      (by rw [hB]; exact Finset.subset_univ _) hγdef
      (by rw [hB]; exact Finset.subset_univ _) (by simp)
      (by norm_num) (by norm_num) one_pos le_rfl hgainP
      ⟨{0}, 0, by simp⟩
  rw [bohrSetAt448_empty497] at hgain
  have hdens : density438 ({0} : Finset (ZMod 5)) (Finset.univ : Finset (ZMod 5)) =
      (1 : ℝ) / 5 := by
    unfold density438
    simp [Finset.card_univ, ZMod.card]
  rw [hdens] at hgain
  norm_num at hgain

/-- Density of `W` in any piece is at most `|W|/|piece|`, with equality
of numerator bound from `W ∩ piece ⊆ W`. In particular for `W = P`
the density in `B'` is `≤ |P|/|B'|`: a thin-piece gain can only be
inherited by a piece of size `≤ |P|/(γ(1+δ/2))`. -/
theorem density_le_card_div497 {W B' : Finset G} (hB' : B'.Nonempty) :
    density438 W B' ≤ ((W.card : ℝ)) / ((B'.card : ℝ)) := by
  have hpos : (0 : ℝ) < (B'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB'
  unfold density438
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hpos.le

/-- **Too-large pieces cannot gain.** If `W = P` and
`|P| < γ(1+δ/2)·|B'|`, then `dens_{B'}(W) < γ(1+δ/2)`. -/
theorem not_gain_of_too_large497 {P B' : Finset G} {γ δ : ℝ}
    (hB' : B'.Nonempty)
    (hlarge : (P.card : ℝ) < γ * (1 + δ / 2) * (B'.card : ℝ)) :
    ¬ γ * (1 + δ / 2) ≤ density438 P B' := by
  have hpos : (0 : ℝ) < (B'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB'
  have hlt : ((P.card : ℝ)) / ((B'.card : ℝ)) < γ * (1 + δ / 2) := by
    rw [div_lt_iff₀ hpos]
    calc (P.card : ℝ) < γ * (1 + δ / 2) * (B'.card : ℝ) := hlarge
      _ = γ * (1 + δ / 2) * (B'.card : ℝ) := rfl
  intro hgain
  exact absurd (le_trans hgain (density_le_card_div497 hB'))
    (not_le.mpr hlt)

/-- **Volume-floor form of the obstruction.** For `W = P` with
`γ·|B| = |P|`, any piece satisfying the volume floor
`|B'| ≥ |B|exp(-L)` with `(1+δ/2)·exp(-L) > 1` (i.e.
`L < log(1+δ/2)`) has `dens_{B'}(W) < γ(1+δ/2)`. With a generous
`L` (e.g. `rank·log(1/floor)` form) this hypothesis fails and the
volume clause alone does not block recentring — what blocks it in
general is that no aligned small regular piece is supplied by the
data (countermodel above). -/
theorem not_gain_of_vol_floor497 {P B B' : Finset G} {γ δ L : ℝ}
    (hP : P.Nonempty) (hB' : B'.Nonempty)
    (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hγB : γ * ((B.card : ℝ)) = (P.card : ℝ))
    (hvol : ((B.card : ℝ)) * Real.exp (-L) ≤ ((B'.card : ℝ)))
    (hL : 1 < (1 + δ / 2) * Real.exp (-L)) :
    ¬ γ * (1 + δ / 2) ≤ density438 P B' := by
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have hfac0 : (0 : ℝ) ≤ γ * (1 + δ / 2) := by
    have : (0 : ℝ) < 1 + δ / 2 := by linarith
    positivity
  have hstep1 : (P.card : ℝ) <
      (P.card : ℝ) * ((1 + δ / 2) * Real.exp (-L)) := by
    calc (P.card : ℝ) = (P.card : ℝ) * 1 := by ring
      _ < (P.card : ℝ) * ((1 + δ / 2) * Real.exp (-L)) :=
          mul_lt_mul_of_pos_left hL hPpos
  have hstep2 : (P.card : ℝ) * ((1 + δ / 2) * Real.exp (-L)) ≤
      γ * (1 + δ / 2) * (B'.card : ℝ) := by
    have heq : (P.card : ℝ) * ((1 + δ / 2) * Real.exp (-L)) =
        (γ * (1 + δ / 2)) * (((B.card : ℝ)) * Real.exp (-L)) := by
      rw [← hγB]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hvol hfac0
  exact not_gain_of_too_large497 hB' (lt_of_lt_of_le hstep1 hstep2)

/-! ## §2. Arbitrary-piece state and invariant -/

/-- Density in `B` of a subset `W ⊆ B` is the plain cardinal ratio. -/
theorem density438_eq_card_div497 {W B : Finset G} (hWB : W ⊆ B) :
    density438 W B = ((W.card : ℝ)) / ((B.card : ℝ)) := by
  unfold density438
  rw [Finset.inter_eq_left.mpr hWB]

/-- **Piece state (`PieceState497`).** `Inv458`'s `State458` with the
Bohr data `(Γv, ρv, cj)` replaced by an arbitrary piece family `B`.
No rank is carried (the C2/G2k successor below has rank cost `0`). -/
structure PieceState497 (k N : ℕ) where
  X' : Fin k → Finset (ZMod N)
  W : Fin k → Finset (ZMod N)
  B : Fin k → Finset (ZMod N)
  γ : Fin k → ℝ
  m : ℕ
  a : ℝ
  V : ℝ

/-- **Arbitrary-piece invariant (`Inv497Core`).** Exactly the `Inv458`
fields not mentioning Bohr sets, with `γ_j = density438 (W_j) (B_j)`
in place of the `gamma448` centred-Bohr form, `W_j ⊆ B_j`, and the
cardinal consequence `|X'_j| ≤ |B_j|` of `XsubB` kept without the
inclusion. Dropped vs `Inv458`: `vol_floor` (replaced by explicit
per-step inequalities in §3–§4), `rho_pos`, `rho_le_two`, `reg`,
`XsubB`. -/
structure Inv497Core {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ)
    (s : PieceState497 k N) : Prop where
  mpos : 0 < s.m
  mcards : ∀ i, s.m ≤ (s.X' i).card
  gamma_pos : ∀ j, 0 < s.γ j
  gamma_le_one : ∀ j, s.γ j ≤ 1
  gamma_low_exp : ∀ j, Real.exp (-(C442g * H442 k)) ≤ s.γ j
  gamma_low_alpha : ∀ j, α ^ 2 / 2 ≤ s.γ j
  XsubS : ∀ i, s.X' i ⊆ S
  Wdouble : ∀ j, ∀ w ∈ s.W j, ∃ z ∈ S, w = z + z
  gamma_def : ∀ j, s.γ j = density438 (s.W j) (s.B j)
  WsubB : ∀ j, s.W j ⊆ s.B j
  Bnonempty : ∀ j, (s.B j).Nonempty
  Xcard_le_B : ∀ j, ((s.X' j).card : ℝ) ≤ ((s.B j).card : ℝ)
  a_pos : 0 < s.a
  a_le_one : s.a ≤ 1
  V_pos : 0 < s.V
  V_le_one : s.V ≤ 1
  a_dens_W : ∀ j, s.a ≤ ((s.W j).card : ℝ) / (((s.B j).card : ℝ))
  a_dens_X : ∀ j, s.a ≤ ((s.X' j).card : ℝ) / (((s.B j).card : ℝ))

/-- Conversion: an `Inv458` state centred at `0` at every coordinate
(plus the `α²/2 ≤ γ` floor, which `Inv458` does not carry) is an
`Inv497Core` state with `B_j = Bohr(Γv j, ρv j)`. At nonzero centres
`W_j ⊆ bohrSetAt448 … (cj j)` is not part of `Inv458`, so no general
conversion is claimed. -/
theorem inv497Core_of_inv458_zero {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : State458 k N}
    (hs : Inv458 S α s) (hcj : ∀ j, s.cj j = 0)
    (hγα : ∀ j, α ^ 2 / 2 ≤ s.γ j) :
    Inv497Core S α ⟨s.X', s.W,
      fun j => bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j), s.γ, s.m, s.a, s.V⟩ := by
  have hBat : ∀ j, bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j) =
      bohrSet (s.Γv j) (s.ρv j) := by
    intro j
    rw [hcj j]
    unfold bohrSetAt448
    simp
  have hX'ne : ∀ j, (s.X' j).Nonempty := fun j =>
    Finset.card_pos.mp (lt_of_lt_of_le hs.mpos (hs.mcards j))
  refine ⟨hs.mpos, hs.mcards, hs.gamma_pos, hs.gamma_le_one, hs.gamma_low,
    hγα, hs.XsubS, hs.Wdouble, ?_, ?_, ?_, ?_, hs.a_pos, hs.a_le_one,
    hs.V_pos, hs.V_le_one, ?_, ?_⟩
  · intro j
    show s.γ j = density438 (s.W j)
      (bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j))
    rw [← gamma448_eq448]
    exact hs.gamma_def j
  · intro j
    show s.W j ⊆ bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j)
    rw [hBat j]
    exact hs.WsubB j
  · intro j
    show (bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j)).Nonempty
    rw [hBat j]
    exact ⟨0, zero_mem_bohrSet (hs.rho_pos j).le⟩
  · intro j
    show ((s.X' j).card : ℝ) ≤
      (((bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j)).card : ℝ))
    rw [hBat j]
    exact_mod_cast Finset.card_le_card (hs.XsubB j)
  · intro j
    show s.a ≤ ((s.W j).card : ℝ) /
      (((bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j)).card : ℝ))
    rw [hBat j]
    exact hs.a_dens_W j
  · intro j
    show s.a ≤ ((s.X' j).card : ℝ) /
      (((bohrSetAt448 (s.Γv j) (s.ρv j) (s.cj j)).card : ℝ))
    rw [hBat j]
    exact hs.a_dens_X j

/-! ## §3. The arbitrary-piece successor -/

/-- **Generic successor (`successor497_of_package`).** Given an
`Inv497Core` state and Sub556-shaped successor data at coordinate
`j` (piece `P` with `γ'_j = density438 (W_j) P`, `X''_j = T`,
`W''_j = W_j ∩ P`, volume `γ_j^R ≤ |P|/|X'_j|`, `m`-floor
`1 ≤ γ_j^R·m`), the state with `B'_j = P` (other pieces unchanged),
frozen `a, V`, is again `Inv497Core`, with real cardinality floor
`γ_j^R·m ≤ |X''_ℓ|` at every coordinate and
`γ_j^R·a·|B_j| ≤ |B'_j|` at `j`. The integer `m'` is
`⌊γ_j^R·m⌋₊`. No Bohr set, no rank increment. -/
theorem successor497_of_package {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : PieceState497 k N}
    (hs : Inv497Core S α s)
    {j : Fin k} {P T : Finset (ZMod N)} {γ' : Fin k → ℝ} {R : ℕ}
    (hPne : P.Nonempty) (hPcard : P.card = T.card)
    (hγ'up : γ' = Function.update s.γ j (density438 (s.W j) P))
    (hmono : ∀ ℓ, s.γ ℓ ≤ γ' ℓ)
    (hpos' : ∀ ℓ, 0 < γ' ℓ) (hle1' : ∀ ℓ, γ' ℓ ≤ 1)
    (hvol : (s.γ j) ^ R ≤ ((P.card : ℝ)) / (((s.X' j).card : ℝ)))
    (hm1 : (1 : ℝ) ≤ (s.γ j) ^ R * ((s.m : ℝ)))
    (hXS : ∀ ℓ, (Function.update s.X' j T) ℓ ⊆ S)
    (hWdbl : ∀ ℓ, ∀ w ∈ (Function.update s.W j (s.W j ∩ P)) ℓ,
      ∃ z ∈ S, w = z + z) :
    ∃ t : PieceState497 k N, Inv497Core S α t ∧
      t.B = Function.update s.B j P ∧ t.B j = P ∧
      (∀ ℓ, ℓ ≠ j → t.B ℓ = s.B ℓ) ∧
      t.X' = Function.update s.X' j T ∧
      t.W = Function.update s.W j (s.W j ∩ P) ∧ t.γ = γ' ∧
      t.a = s.a ∧ t.V = s.V ∧
      t.m = Nat.floor ((s.γ j) ^ R * ((s.m : ℝ))) ∧
      (∀ ℓ, (s.γ j) ^ R * ((s.m : ℝ)) ≤ (((t.X' ℓ).card : ℝ))) ∧
      (s.γ j) ^ R * s.a * (((s.B j).card : ℝ)) ≤ (((t.B j).card : ℝ)) ∧
      (s.γ j) ^ R ≤ (((t.B j).card : ℝ)) / (((s.X' j).card : ℝ)) := by
  classical
  set B' : Fin k → Finset (ZMod N) := Function.update s.B j P with hB'def
  set X'' : Fin k → Finset (ZMod N) := Function.update s.X' j T with hX''def
  set W'' : Fin k → Finset (ZMod N) :=
    Function.update s.W j (s.W j ∩ P) with hW''def
  set m' : ℕ := Nat.floor ((s.γ j) ^ R * ((s.m : ℝ))) with hm'def
  have hγj : s.γ j ≤ 1 := hs.gamma_le_one j
  have hγjpos : 0 < s.γ j := hs.gamma_pos j
  have hγRnn : (0 : ℝ) ≤ (s.γ j) ^ R := pow_nonneg hγjpos.le R
  have hγR1 : (s.γ j) ^ R ≤ 1 := pow_le_one₀ hγjpos.le hγj
  have hX'jne : ((s.X' j).card : ℝ) ≠ 0 := by
    have h : 0 < (s.X' j).card := lt_of_lt_of_le hs.mpos (hs.mcards j)
    exact_mod_cast h.ne'
  have hX'jpos : (0 : ℝ) < ((s.X' j).card : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hs.mpos (hs.mcards j)
  have hγ'j : γ' j = density438 (s.W j) P := by
    rw [hγ'up, Function.update_self]
  have hW''j : W'' j = s.W j ∩ P := by rw [hW''def, Function.update_self]
  have hB'j : B' j = P := by rw [hB'def, Function.update_self]
  have hX''j : X'' j = T := by rw [hX''def, Function.update_self]
  have hγ'jcard : γ' j =
      (((s.W j ∩ P).card : ℝ)) / ((P.card : ℝ)) := by
    rw [hγ'j]
    rfl
  -- Real cardinality floor at every coordinate.
  have hfloor : ∀ ℓ, (s.γ j) ^ R * ((s.m : ℝ)) ≤ (((X'' ℓ).card : ℝ)) := by
    intro ℓ
    by_cases hℓ : ℓ = j
    · subst ℓ
      rw [hX''j]
      have h1 : (s.γ j) ^ R * ((s.m : ℝ)) ≤
          (s.γ j) ^ R * (((s.X' j).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs.mcards j) hγRnn
      have h2 : (s.γ j) ^ R * (((s.X' j).card : ℝ)) ≤ ((P.card : ℝ)) :=
        (le_div_iff₀ hX'jpos).mp hvol
      have h3 : ((P.card : ℝ)) = ((T.card : ℝ)) := by exact_mod_cast hPcard
      exact le_trans h1 (by rw [h3] at h2; exact h2)
    · have hX''ℓ : X'' ℓ = s.X' ℓ := by
        rw [hX''def, Function.update_of_ne hℓ]
      rw [hX''ℓ]
      calc (s.γ j) ^ R * ((s.m : ℝ)) ≤ 1 * ((s.m : ℝ)) :=
            mul_le_mul_of_nonneg_right hγR1 (Nat.cast_nonneg _)
        _ = ((s.m : ℝ)) := one_mul _
        _ ≤ (((s.X' ℓ).card : ℝ)) := by exact_mod_cast hs.mcards ℓ
  have hm'pos : 0 < m' := by
    by_contra hcon
    push_neg at hcon
    have hm'0 : m' = 0 := Nat.le_zero.mp hcon
    have hlt : (s.γ j) ^ R * ((s.m : ℝ)) < ((m' : ℝ)) + 1 :=
      Nat.lt_floor_add_one _
    rw [hm'0] at hlt
    simp only [Nat.cast_zero, zero_add] at hlt
    linarith [hm1, hlt]
  have hm'le : (m' : ℝ) ≤ (s.γ j) ^ R * ((s.m : ℝ)) := by
    rw [hm'def]
    exact Nat.floor_le (mul_nonneg hγRnn (Nat.cast_nonneg _))
  have haγ : s.a ≤ s.γ j := by
    have h := hs.a_dens_W j
    rw [hs.gamma_def j, density438_eq_card_div497 (hs.WsubB j)]
    exact h
  refine ⟨⟨X'', W'', B', γ', m', s.a, s.V⟩, ?_, hB'def, hB'j, ?_, hX''def,
    hW''def, rfl, rfl, rfl, hm'def, ?_, ?_, ?_⟩
  · refine ⟨hm'pos, ?_, hpos', hle1', ?_, ?_, hXS, hWdbl, ?_, ?_, ?_, ?_,
      hs.a_pos, hs.a_le_one, hs.V_pos, hs.V_le_one, ?_, ?_⟩
    all_goals dsimp only
    · intro i
      have hle : ((m' : ℝ)) ≤ (((X'' i).card : ℝ)) :=
        le_trans hm'le (hfloor i)
      exact_mod_cast hle
    · intro ℓ
      exact le_trans (hs.gamma_low_exp ℓ) (hmono ℓ)
    · intro ℓ
      exact le_trans (hs.gamma_low_alpha ℓ) (hmono ℓ)
    · intro ℓ
      by_cases hℓ : ℓ = j
      · subst ℓ
        rw [hγ'j, hW''j, hB'j]
        unfold density438
        rw [Finset.inter_assoc, Finset.inter_self]
      · have h1 : γ' ℓ = s.γ ℓ := by
          rw [hγ'up, Function.update_of_ne hℓ]
        have h2 : W'' ℓ = s.W ℓ := by
          rw [hW''def, Function.update_of_ne hℓ]
        have h3 : B' ℓ = s.B ℓ := by
          rw [hB'def, Function.update_of_ne hℓ]
        rw [h1, h2, h3]
        exact hs.gamma_def ℓ
    · intro ℓ
      by_cases hℓ : ℓ = j
      · subst ℓ
        rw [hW''j, hB'j]
        exact Finset.inter_subset_right
      · have h2 : W'' ℓ = s.W ℓ := by
          rw [hW''def, Function.update_of_ne hℓ]
        have h3 : B' ℓ = s.B ℓ := by
          rw [hB'def, Function.update_of_ne hℓ]
        rw [h2, h3]
        exact hs.WsubB ℓ
    · intro ℓ
      by_cases hℓ : ℓ = j
      · subst ℓ
        rw [hB'j]
        exact hPne
      · have h3 : B' ℓ = s.B ℓ := by
          rw [hB'def, Function.update_of_ne hℓ]
        rw [h3]
        exact hs.Bnonempty ℓ
    · intro ℓ
      by_cases hℓ : ℓ = j
      · subst ℓ
        have hgoal : (((X'' j).card : ℝ)) ≤ (((B' j).card : ℝ)) := by
          rw [hX''j, hB'j]
          have hcard : ((T.card : ℝ)) = ((P.card : ℝ)) := by
            exact_mod_cast hPcard.symm
          rw [hcard]
        exact hgoal
      · have h2 : X'' ℓ = s.X' ℓ := by
          rw [hX''def, Function.update_of_ne hℓ]
        have h3 : B' ℓ = s.B ℓ := by
          rw [hB'def, Function.update_of_ne hℓ]
        rw [h2, h3]
        exact hs.Xcard_le_B ℓ
    · intro ℓ
      by_cases hℓ : ℓ = j
      · subst ℓ
        have h1 : s.a ≤ γ' j := le_trans haγ (hmono j)
        rw [hγ'jcard] at h1
        have hgoal : s.a ≤ (((W'' j).card : ℝ)) / (((B' j).card : ℝ)) := by
          rw [hW''j, hB'j]
          exact h1
        exact hgoal
      · have h1 : γ' ℓ = s.γ ℓ := by
          rw [hγ'up, Function.update_of_ne hℓ]
        have h2 : W'' ℓ = s.W ℓ := by
          rw [hW''def, Function.update_of_ne hℓ]
        have h3 : B' ℓ = s.B ℓ := by
          rw [hB'def, Function.update_of_ne hℓ]
        rw [h2, h3]
        exact hs.a_dens_W ℓ
    · intro ℓ
      by_cases hℓ : ℓ = j
      · subst ℓ
        rw [hX''j, hB'j]
        have hcard : ((T.card : ℝ)) / ((P.card : ℝ)) = 1 := by
          have hP0 : ((P.card : ℝ)) ≠ 0 := by
            exact_mod_cast (Finset.card_pos.mpr hPne).ne'
          rw [show ((T.card : ℝ)) = ((P.card : ℝ)) from by
            exact_mod_cast hPcard.symm, div_self hP0]
        rw [hcard]
        exact hs.a_le_one
      · have h2 : X'' ℓ = s.X' ℓ := by
          rw [hX''def, Function.update_of_ne hℓ]
        have h3 : B' ℓ = s.B ℓ := by
          rw [hB'def, Function.update_of_ne hℓ]
        rw [h2, h3]
        exact hs.a_dens_X ℓ
  · intro ℓ hℓ
    have hgoal : B' ℓ = s.B ℓ := by
      rw [hB'def, Function.update_of_ne hℓ]
    exact hgoal
  · intro ℓ
    exact hfloor ℓ
  · -- `γ^R · a · |B_j| ≤ |B'_j| = |P|`
    have h1 : s.a * (((s.B j).card : ℝ)) ≤ (((s.X' j).card : ℝ)) := by
      have hBpos : (0 : ℝ) < ((s.B j).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hs.Bnonempty j)
      exact (le_div_iff₀ hBpos).mp (hs.a_dens_X j)
    have h2 : (s.γ j) ^ R * (((s.X' j).card : ℝ)) ≤ ((P.card : ℝ)) :=
      (le_div_iff₀ hX'jpos).mp hvol
    calc (s.γ j) ^ R * s.a * (((s.B j).card : ℝ))
        = (s.γ j) ^ R * (s.a * (((s.B j).card : ℝ))) := by ring
      _ ≤ (s.γ j) ^ R * (((s.X' j).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hγRnn
      _ ≤ ((P.card : ℝ)) := h2
      _ = (((Function.update s.B j P) j).card : ℝ) := by
          rw [Function.update_self]
  · dsimp only
    rw [hB'j]
    exact hvol

/-- Per-step C2 log-loss from the `exp(-5000H)` γ-floor. -/
theorem c2_cost_le497 {γd H : ℝ} (hγ : 0 < γd)
    (h : Real.exp (-(5000 * H)) ≤ γd) :
    2 * Real.log γd⁻¹ ≤ 10000 * H := by
  have h1 := log_inv_le_of_exp_le496 hγ h
  linarith

/-- **C2 successor (`c2_successor497`).** From an `Inv497Core` state and
C2 failure in the exact `two_sided438`/`kernel455` form, Sub556
`c2_gain496` plus `successor497_of_package`: arbitrary piece `P`,
gain `γ_j(1 + c496/(9216k²)) ≤ γ'_j` (and the raw
`γ_j(1 + (log2)p/(8s)) < γ'_j`), monotone `γ'`, `X'' ⊆ S`, `W''`
doubled, `γ'_j = |W''_j|/|P|`, tuple-box form of `T`, volume
`γ_j² ≤ |P|/|X'_j|`, real floor `γ_j²·m ≤ |X''_ℓ|`, piece floor
`γ_j²·a·|B_j| ≤ |B'_j|`, log-loss `2·log γ_j⁻¹ ≤ 10000·H442 k`.
Hypothesis `∀ℓ, 1 ≤ γ_ℓ²·m` supplies `m' > 0` (in the iterator it
follows from the volume floor at large `N`; see `.md`). -/
theorem c2_successor497 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : PieceState497 k N}
    (hs : Inv497Core S α s) {p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hm1 : ∀ ℓ, (1 : ℝ) ≤ (s.γ ℓ) ^ 2 * ((s.m : ℝ)))
    (hfail : ∃ i j, i < j ∧
      (2 : ℝ) ^ (p + 1) <
        uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
          (kernel455 s.X' s.W s.γ i j)) :
    ∃ (t : PieceState497 k N) (i j : Fin k) (r : ℕ) (xs : Fin r → ↥(s.X' i))
      (x₀ : ZMod N) (T P : Finset (ZMod N)),
      Inv497Core S α t ∧ i < j ∧
      t.B = Function.update s.B j P ∧ t.B j = P ∧
      (∀ ℓ, ℓ ≠ j → t.B ℓ = s.B ℓ) ∧
      t.X' = Function.update s.X' j T ∧
      t.W = Function.update s.W j (s.W j ∩ P) ∧
      t.γ = Function.update s.γ j (density438 (s.W j) P) ∧
      t.a = s.a ∧ t.V = s.V ∧
      s.γ j * (1 + c496 / (9216 * (k : ℝ) ^ 2)) ≤ t.γ j ∧
      (∀ ℓ, s.γ ℓ ≤ t.γ ℓ) ∧
      P = T.image (fun y => x₀ + y) ∧ T ⊆ s.X' j ∧ T.Nonempty ∧
      (∀ y ∈ T, ∀ q, (xs q : ZMod N) + y ∈ s.W j) ∧
      (∀ ℓ, (s.γ j) ^ 2 * ((s.m : ℝ)) ≤ (((t.X' ℓ).card : ℝ))) ∧
      (s.γ j) ^ 2 ≤ (((t.B j).card : ℝ)) / (((s.X' j).card : ℝ)) ∧
      (s.γ j) ^ 2 * s.a * (((s.B j).card : ℝ)) ≤ (((t.B j).card : ℝ)) ∧
      2 * Real.log (s.γ j)⁻¹ ≤ 10000 * H442 k ∧
      s.γ j * (1 + Real.log 2 * (p : ℝ) /
        (8 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) < t.γ j := by
  classical
  have hX'ne : ∀ i, (s.X' i).Nonempty := fun i =>
    Finset.card_pos.mp (lt_of_lt_of_le hs.mpos (hs.mcards i))
  obtain ⟨i, j, hij, r, _hr, xs, x₀, _hx₀, T, P, γ', X'', W'',
    _hTeq, hTsub, hTne, hTprop, hPdef, hPne, hPcard, hγ'def, hX''def,
    hW''def, hgainfac, hmono, hpos', hle1', hXS, hWdbl, _hγ'jcard,
    _hγ'jfilter, hvolR, _hvolr, _hmom, hrawgain⟩ :=
    c2_gain496 hk hp16 hX'ne hs.gamma_pos hs.gamma_le_one hs.XsubS
      hs.Wdouble hfail
  have hXS' : ∀ ℓ, (Function.update s.X' j T) ℓ ⊆ S := by
    rw [← hX''def]; exact hXS
  have hWdbl' : ∀ ℓ, ∀ w ∈ (Function.update s.W j (s.W j ∩ P)) ℓ,
      ∃ z ∈ S, w = z + z := by
    rw [← hW''def]; exact hWdbl
  obtain ⟨t, htinv, htB, htBj, htBne, htX', htW, htγ, hta, htV, _htm,
    hfloor, hpiece, hB'vol⟩ :=
    successor497_of_package hs hPne hPcard hγ'def hmono hpos' hle1' hvolR
      (hm1 j) hXS' hWdbl'
  have hγ'j : γ' j = t.γ j := by rw [htγ]
  have hcost : 2 * Real.log (s.γ j)⁻¹ ≤ 10000 * H442 k := by
    have hlow : Real.exp (-(5000 * H442 k)) ≤ s.γ j := hs.gamma_low_exp j
    exact c2_cost_le497 (hs.gamma_pos j) hlow
  refine ⟨t, i, j, r, xs, x₀, T, P, htinv, hij, htB, htBj, htBne, htX', htW,
    (htγ.trans hγ'def), hta, htV, ?_, ?_, hPdef, hTsub, hTne, hTprop, hfloor, hB'vol,
    hpiece, hcost, ?_⟩
  · have h1 : γ' j = t.γ j := by rw [htγ]
    rw [← h1]
    exact hgainfac
  · intro ℓ
    have h1 : γ' ℓ = t.γ ℓ := by rw [htγ]
    rw [← h1]
    exact hmono ℓ
  · have h1 : γ' j = t.γ j := by rw [htγ]
    rw [← h1]
    exact hrawgain

/-- **G2k successor (`g2k_successor497`).** G2k analogue of
`c2_successor497` from Sub556 `g2k_gain496`: gain
`γ_j(1 + c496/k) ≤ γ'_j`, volume `γ_j^{2k} ≤ |P|/|X'_j|`, log-loss
`2k·log γ_j⁻¹ ≤ 10000·k·H442 k` (from `log γ_j⁻¹ ≤ 5000·H442 k`). -/
theorem g2k_successor497 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : PieceState497 k N}
    (hs : Inv497Core S α s) {p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hm1 : ∀ ℓ, (1 : ℝ) ≤ (s.γ ℓ) ^ (2 * k) * ((s.m : ℝ)))
    (hfail : ∃ i j, i < j ∧
      (2 : ℝ) ^ (k * p) <
        uniformGridRawMoment (2 * k) (k * p)
          (kernel455 s.X' s.W s.γ i j)) :
    ∃ (t : PieceState497 k N) (i j : Fin k) (r : ℕ) (xs : Fin r → ↥(s.X' i))
      (x₀ : ZMod N) (T P : Finset (ZMod N)),
      Inv497Core S α t ∧ i < j ∧
      t.B = Function.update s.B j P ∧ t.B j = P ∧
      (∀ ℓ, ℓ ≠ j → t.B ℓ = s.B ℓ) ∧
      t.X' = Function.update s.X' j T ∧
      t.W = Function.update s.W j (s.W j ∩ P) ∧
      t.γ = Function.update s.γ j (density438 (s.W j) P) ∧
      t.a = s.a ∧ t.V = s.V ∧
      s.γ j * (1 + c496 / (k : ℝ)) ≤ t.γ j ∧
      (∀ ℓ, s.γ ℓ ≤ t.γ ℓ) ∧
      P = T.image (fun y => x₀ + y) ∧ T ⊆ s.X' j ∧ T.Nonempty ∧
      (∀ y ∈ T, ∀ q, (xs q : ZMod N) + y ∈ s.W j) ∧
      (∀ ℓ, (s.γ j) ^ (2 * k) * ((s.m : ℝ)) ≤ (((t.X' ℓ).card : ℝ))) ∧
      (s.γ j) ^ (2 * k) ≤ (((t.B j).card : ℝ)) / (((s.X' j).card : ℝ)) ∧
      (s.γ j) ^ (2 * k) * s.a * (((s.B j).card : ℝ)) ≤ (((t.B j).card : ℝ)) ∧
      2 * (k : ℝ) * Real.log (s.γ j)⁻¹ ≤ 10000 * (k : ℝ) * H442 k ∧
      s.γ j * (1 + Real.log 2 * (p : ℝ) /
        (8 * (((k * p) : ℕ) : ℝ))) < t.γ j := by
  classical
  have hX'ne : ∀ i, (s.X' i).Nonempty := fun i =>
    Finset.card_pos.mp (lt_of_lt_of_le hs.mpos (hs.mcards i))
  obtain ⟨i, j, hij, r, _hr, xs, x₀, _hx₀, T, P, γ', X'', W'',
    _hTeq, hTsub, hTne, hTprop, hPdef, hPne, hPcard, hγ'def, hX''def,
    hW''def, hgainfac, hmono, hpos', hle1', hXS, hWdbl, _hγ'jcard,
    _hγ'jfilter, hvolR, _hvolr, _hmom, hrawgain⟩ :=
    g2k_gain496 hk hp16 hX'ne hs.gamma_pos hs.gamma_le_one hs.XsubS
      hs.Wdouble hfail
  have hXS' : ∀ ℓ, (Function.update s.X' j T) ℓ ⊆ S := by
    rw [← hX''def]; exact hXS
  have hWdbl' : ∀ ℓ, ∀ w ∈ (Function.update s.W j (s.W j ∩ P)) ℓ,
      ∃ z ∈ S, w = z + z := by
    rw [← hW''def]; exact hWdbl
  obtain ⟨t, htinv, htB, htBj, htBne, htX', htW, htγ, hta, htV, _htm,
    hfloor, hpiece, hB'vol⟩ :=
    successor497_of_package (R := 2 * k) hs hPne hPcard hγ'def hmono hpos'
      hle1' hvolR (hm1 j) hXS' hWdbl'
  have hcost : 2 * (k : ℝ) * Real.log (s.γ j)⁻¹ ≤
      10000 * (k : ℝ) * H442 k := by
    have hlow : Real.exp (-(5000 * H442 k)) ≤ s.γ j := hs.gamma_low_exp j
    have h1 := log_inv_le_of_exp_le496 (hs.gamma_pos j) hlow
    have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left h1 hkR
    linarith [h2]
  refine ⟨t, i, j, r, xs, x₀, T, P, htinv, hij, htB, htBj, htBne, htX', htW,
    (htγ.trans hγ'def), hta, htV, ?_, ?_, hPdef, hTsub, hTne, hTprop, hfloor, hB'vol,
    hpiece, hcost, ?_⟩
  · have h1 : γ' j = t.γ j := by rw [htγ]
    rw [← h1]
    exact hgainfac
  · intro ℓ
    have h1 : γ' ℓ = t.γ ℓ := by rw [htγ]
    rw [← h1]
    exact hmono ℓ
  · have h1 : γ' j = t.γ j := by rw [htγ]
    rw [← h1]
    exact hrawgain

/-! ## §4. Ledger -/

/-- Volume constant for the arbitrary-piece C2/G2k ledger:
`C1_497 = 10^130`, the Sub553 `C1_496` value (no enlargement needed;
see `ledger497`). -/
noncomputable def C1_497 : ℝ := (10 : ℝ) ^ 130

theorem C1_497_eq : C1_497 = C1_496 := rfl

theorem C1_497_pos : 0 < C1_497 := by unfold C1_497; positivity

/-- `1/32 ≤ c496 = (log 2)/16` (from `log 2 > 0.69`). -/
theorem one_div_32_le_c496 : (1 : ℝ) / 32 ≤ c496 := by
  unfold c496
  have h : (69 : ℝ) / 100 < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  linarith

/-- `2/δC ≤ 589824·k²` for `δC = c496/(9216k²)`, `k ≥ 1`
(since `589824·k²·δC = 64·c496 ≥ 2`). -/
theorem two_div_deltaC_le497 {k : ℕ} (hk : 0 < k) :
    2 / (c496 / (9216 * (k : ℝ) ^ 2)) ≤ 589824 * (k : ℝ) ^ 2 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hδpos : (0 : ℝ) < c496 / (9216 * (k : ℝ) ^ 2) :=
    div_pos c496_pos496 (by positivity)
  rw [div_le_iff₀ hδpos]
  have heq : 589824 * (k : ℝ) ^ 2 * (c496 / (9216 * (k : ℝ) ^ 2)) =
      64 * c496 := by
    field_simp
    ring
  rw [heq]
  have h := one_div_32_le_c496
  linarith

/-- **Ledger (`ledger497`).** C2-shaped product gains at every step
(Sub556 `c2_steps_bound496` package), per-step real costs
`≤ 10000·k·H442 k` (the G2k bound `2k·log γ⁻¹ ≤ 10000·k·H`, which
also covers the C2 cost `2·log γ⁻¹ ≤ 10000·H`), initial size floor
`Nα·exp(-20000H²) ≤ msize 0`. Then steps
`n0 ≤ (2/δC)·5000·k·H`, total cost
`∑ cost ≤ 10^125·k¹⁰·H⁷`, and the terminal size satisfies
`Vol438 C1_497 α k N m` (via Sub553 `vol438_of_sum_le496`, whose
per-step budget `10^116·k·H^11` is far above ours; the step count
2.95×10⁹·k³H at `δC` is absorbed by `k¹⁰H⁷`). -/
theorem ledger497 {k N n0 m : ℕ} [NeZero N] {α : ℝ}
    {γseq : ℕ → Fin k → ℝ} {msize costseq : ℕ → ℝ}
    (hk : 0 < k) (hαpos : 0 < α)
    (hγpos : ∀ n j, 0 < γseq n j) (hγle1 : ∀ n j, γseq n j ≤ 1)
    (hγ0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γseq 0 j)
    (hstepγ : ∀ n, (∀ ℓ, γseq n ℓ ≤ γseq (n + 1) ℓ) ∧
      ∃ j, γseq n j * (1 + c496 / (9216 * (k : ℝ) ^ 2)) ≤
        γseq (n + 1) j)
    (hInit : (N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2)) ≤ msize 0)
    (hcostnn : ∀ n, 0 ≤ costseq n)
    (hcostle : ∀ n, costseq n ≤ 10000 * (k : ℝ) * H442 k)
    (hsize : ∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1))
    (hmsize : msize n0 = (m : ℝ)) :
    (n0 : ℝ) ≤ (2 / (c496 / (9216 * (k : ℝ) ^ 2))) * (5000 * (k : ℝ) * H442 k) ∧
      (∑ i ∈ Finset.range n0, costseq i) ≤
        (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 ∧
      Vol438 C1_497 α k N m := by
  have hk1 : 1 ≤ k := hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHpos : 0 < H442 k := H442_pos k
  have hsteps : (n0 : ℝ) ≤
      (2 / (c496 / (9216 * (k : ℝ) ^ 2))) * (5000 * (k : ℝ) * H442 k) :=
    c2_steps_bound496 hk
      (mul_nonneg (mul_nonneg (by norm_num) hkposR.le) hHpos.le) hγpos hγle1
      (prod_exp_le496 hγ0) hstepγ n0
  have hsumle : (∑ i ∈ Finset.range n0, costseq i) ≤
      (n0 : ℝ) * (10000 * (k : ℝ) * H442 k) :=
    sum_cost_le442 hcostle
  have hcostboundnn : (0 : ℝ) ≤ 10000 * (k : ℝ) * H442 k := by positivity
  have h2δ := two_div_deltaC_le497 hk
  have hmono : (k : ℝ) ^ 4 * (H442 k) ^ 2 ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (by norm_num))
      (pow_le_pow_right₀ hH1 (by norm_num)) (pow_nonneg hHpos.le 2)
      (pow_nonneg hkposR.le 10)
  have hbig : (n0 : ℝ) * (10000 * (k : ℝ) * H442 k) ≤
      (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    calc (n0 : ℝ) * (10000 * (k : ℝ) * H442 k)
        ≤ ((2 / (c496 / (9216 * (k : ℝ) ^ 2))) * (5000 * (k : ℝ) * H442 k)) *
            (10000 * (k : ℝ) * H442 k) :=
          mul_le_mul_of_nonneg_right hsteps hcostboundnn
      _ ≤ (589824 * (k : ℝ) ^ 2 * (5000 * (k : ℝ) * H442 k)) *
            (10000 * (k : ℝ) * H442 k) := by
          apply mul_le_mul_of_nonneg_right _ hcostboundnn
          exact mul_le_mul_of_nonneg_right h2δ (by positivity)
      _ = (589824 * 5000 * 10000 : ℝ) * ((k : ℝ) ^ 4 * (H442 k) ^ 2) := by
          ring
      _ ≤ (589824 * 5000 * 10000 : ℝ) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ ≤ (10 : ℝ) ^ 125 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring
  have hsum : (∑ i ∈ Finset.range n0, costseq i) ≤
      (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    le_trans hsumle hbig
  have hVol : Vol438 C1_496 α k N m :=
    vol438_of_sum_le496 hk1 hαpos hInit hsize hcostnn hsum hmsize
  rw [C1_497_eq] 
  exact ⟨hsteps, hsum, hVol⟩

/-! ## §5. Compatibility with Sub440 `hStep` and the terminal `Z438` datum -/

/-- **Sub440 `hStep` package from an arbitrary-piece state.** The
conclusion existential of `config438_of_gains`'s `hStep` (Sub440:851-861)
— `m ≤ |X' i|`, `0 < γ`, `X' ⊆ S`, `W` doubled, `Z438` bound,
`Vol438`, `α` bounds, `α²/2 ≤ γ` — contains no piece `B` at all, and
is supplied by any `Inv497Core` state plus the (separate) `Z438` and
`Vol438` data. So the endpoint assembly is unchanged by dropping
Bohr pieces; only the *production* of the `Z438` bound at a terminal
state and of the next step must be rechecked (next theorems). -/
theorem hStep_package497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {α C1 : ℝ} {t : PieceState497 k N} (ht : Inv497Core S α t)
    (hVol : Vol438 C1 α k N t.m)
    (hZ : 1 / (2 : ℝ) ^ k ≤ Z438 t.X' t.W t.γ)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (α' : ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
      (∀ i, X' i ⊆ S) ∧
      (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
      Vol438 C1 α' k N m ∧
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α' ∧ α' ≤ 1 ∧
      (∀ j, α' ^ 2 / 2 ≤ γ j) :=
  ⟨t.X', t.W, t.γ, α, t.m, ht.mpos, ht.mcards, ht.gamma_pos, ht.XsubS,
    ht.Wdouble, hZ, hVol, hαlow, hα1, ht.gamma_low_alpha⟩

/-- **Terminal `Z438` datum for arbitrary-piece states.** Sub457
`terminal_Z455` verbatim on `t.X' t.W t.γ`: its hypotheses are the
`kernel455` Row/C2/G2k tests on the part subtypes — no piece, no
Bohr set. (Sub441 `two_sided438` is the abstract-kernel statement
behind it.) -/
theorem terminal_Z497 {k N : ℕ} {t : PieceState497 k N} {B : ℝ} {p : ℕ}
    (hX'ne : ∀ i, (t.X' i).Nonempty)
    (hB : 1 ≤ B) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ (x : ↥(t.X' i)) (y : ↥(t.X' j)),
      0 ≤ kernel455 t.X' t.W t.γ i j x y ∧
        kernel455 t.X' t.W t.γ i j x y ≤ B)
    (hrow : ∀ i j, i < j → ∀ x : ↥(t.X' i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (kernel455 t.X' t.W t.γ i j x))
    (hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 t.X' t.W t.γ i j) ≤ (2 : ℝ) ^ (p + 1))
    (hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 t.X' t.W t.γ i j) ≤ (2 : ℝ) ^ (k * p)) :
    1 / (2 : ℝ) ^ k ≤ Z438 t.X' t.W t.γ :=
  terminal_Z455 hX'ne hB hp2 heven hpL hFB hrow hC2 hG2k

#print axioms recentre497_false
#print axioms not_gain_of_vol_floor497
#print axioms inv497Core_of_inv458_zero
#print axioms c2_successor497
#print axioms g2k_successor497
#print axioms ledger497
#print axioms hStep_package497
#print axioms terminal_Z497

end

end Erdos787Analytic.Sub558Recentre
