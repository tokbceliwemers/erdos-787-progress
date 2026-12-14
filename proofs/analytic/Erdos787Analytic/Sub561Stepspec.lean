import Erdos787Analytic.Sub556C2gain
import Erdos787Analytic.Sub555Rowgain
import Erdos787Analytic.Sub553Ledger
import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub448Recentre

/-!
# Sub497 — `Successor497`: a Bohr-free step package for the 438/452 iterator

Scratch only: `C:\Temp\opencode\sub497_stepspec.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub561Stepspec`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub497_stepspec.lean`. No edits under `proofs/`.

## Design (audit summary; full text in `.md`)

`StepSpec458`/`Inv458` (Sub460Terminal:843-934, not Sub458OutSpan) freeze
`γ` in Row mode, require centred-Bohr `gamma_def`, regularity, `X'⊆B`,
`W⊆B` at the *new* Bohr set, and a volume floor: exactly the Sub472
obstructions (O1) γ-freeze vs `gamma_def`, (O2) keeping `X'`/`W` violates
`XsubB`/`WsubB`, (O3) trimming below `vol_floor`, (O4) `floor265 ∅ = 0`
vs `rho_pos`, (O6) `X'`-gain ⇏ `γ`-gain; plus (§1) `Inv458 ⇏ 0<|Γ|`,
`Inv458 ⇏ γ ≤ 2α_X'`.

`Successor497` (§§2-3) therefore keeps only what the producers actually
deliver and what the consumers actually read:

* predecessor `Inv497`: `X'⊆S`, `W` doubled from `S`, `W_j⊆B_j`,
  `γ_j=|W_j|/|B_j|∈(0,1]`, `γ_j≥exp(-5000H)`, `γ_j≥α²/2`, `m≤|X'_i|`,
  cumulative-loss volume floor. **No** `X'⊆B` (thin `T⊄P`, centred
  `x'+B'`), **no** regularity/centre/radius conditions on `B_j`
  (`B_j` arbitrary finsets, Bohr or thin), **no** `a/V` Row scalars.
* successor: `X''⊆X'`, `W''⊆W` (so `X''⊆S`, `W''⊆2S` inherited),
  frozen off the gain coordinate, `γ''≥γ`, gain `γ_{j0}(1+δ)≤γ''_{j0}`
  (parametric `δ`: `c496/(9216k²)`, `c496/k`, Row `delta496`, or
  `1/32` matching the *specified-successor clause* of Sub553
  `GainKM496:185-191` — the universal `GainKM496` itself is false for
  nonempty failures, §5), `γ''_{j0}=|W''_{j0}|/|B''_{j0}|`,
  `W''⊆B''`, `m''` floor with `exp(-stepLoss)·m≤m''`, and accounting at
  `j0`: either centred-Bohr with rank `≤ rank+1`, or thin with
  `γ_{j0}^R·|X'_{j0}|≤|B''_{j0}|`, `stepLoss=R·5000H`. In particular
  `B''_{j0}⊆B_{j0}` is **not** required (false for `P=x₀+T` and for
  centred `x'+B'`; it holds off `j0` by freezing).

Proved: (1) Sub556 `c2_gain496`/`g2k_gain496` successors satisfy
`Successor497` with `B''_{j0}=P`, `X''_{j0}=T`, `W''_{j0}=W_{j0}∩P`
(§4). (2) Sub555/Sub454 Row successor (`row_gain452` + concrete
`W''=W∩(x'+B')`, `X''=X'` kept) satisfies `Successor497` with
`δ=delta496 εdev α δB = min((εdev/2)²αδB,1/16)/2` (§4, weak/α-form,
ledger-fatal unless the carrier route improves `δ`). (3) Terminal
consumption needs no Bohr hypothesis on `B`: `two_sided438` via
`terminal_Z455`, `trim438_spec438` on `kernel455`, and
`config438_of_count`/`dom438_arith` read only `(X',W,γ,m)` (§5; grep
audit in `.md`: Sub441/Sub440 have zero `bohrSet`/`IsRegularBohr`
occurrences). (4) `config497`: `∃C,0<C∧∃k0,∀k≥k0, Config C k`
modulo the named interface `RowGain497` (uniform `δR`), initial-data
interface `Init497`, and the explicit budget condition
`Budget497` (§6). `Iter452` needs (`Terminal455` fields) are met by
`Inv497`+`Term497` (cf. `iter452_construction455`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub441GraphInd
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub460Terminal
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub553Ledger
open Erdos787Analytic.Sub555Rowgain
open Erdos787Analytic.Sub556C2gain

namespace Erdos787Analytic.Sub561Stepspec

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Verbatim signature audits (Sub458/460, Sub553, Sub440, Sub457) -/

/-- `StepSpec458` verbatim (Sub460Terminal:931-934): stutter at terminal,
else Row/C2/G2k mode gains (`RowGain458` freezes `γ`, gains `a/V²`). -/
theorem stepSpec458_exact {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ) :
    StepSpec458 (k := k) (N := N) S α ↔
      ∀ s : State458 k N, Inv458 S α s → ∃ t : State458 k N,
        Inv458 S α t ∧ (Term458 s → t = s) ∧
        (¬ Term458 s → RowGain458 s t ∨ C2Gain458 s t ∨ G2kGain458 s t) :=
  Iff.rfl

/-- Key `Inv458` fields (Sub460Terminal:859-882): regularity, `XsubB`,
`WsubB`, centred `gamma_def`, `gamma_low`, `vol_floor`, Bohr densities. -/
theorem inv458_key_fields {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s : State458 k N} (hs : Inv458 S α s) :
    (∀ j, IsRegularBohr (s.Γv j) (s.ρv j)) ∧
    (∀ j, s.X' j ⊆ bohrSet (s.Γv j) (s.ρv j)) ∧
    (∀ j, s.W j ⊆ bohrSet (s.Γv j) (s.ρv j)) ∧
    (∀ j, s.γ j = gamma448 (s.W j) (s.Γv j) (s.ρv j) (s.cj j)) ∧
    (∀ j, Real.exp (-(C442g * H442 k)) ≤ s.γ j) ∧
    ((N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (s.m : ℝ)) ∧
    (∀ i, s.m ≤ (s.X' i).card) ∧
    (∀ j, s.a ≤ ((s.W j).card : ℝ) /
      (((bohrSet (s.Γv j) (s.ρv j)).card : ℝ))) ∧
    (∀ j, s.a ≤ ((s.X' j).card : ℝ) /
      (((bohrSet (s.Γv j) (s.ρv j)).card : ℝ))) :=
  ⟨hs.reg, hs.XsubB, hs.WsubB, hs.gamma_def, hs.gamma_low, hs.vol_floor,
    hs.mcards, hs.a_dens_W, hs.a_dens_X⟩

/-- At centre `0`, `Inv458.gamma_def` is the uncentred ratio
`|W_j|/|Bohr_j|` (used only when `c_j=0`; cf. Sub472 (O1)). -/
theorem inv458_gamma_eq_of_centre_zero {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : State458 k N} (hs : Inv458 S α s)
    (hc : ∀ j, s.cj j = 0) (j : Fin k) :
    s.γ j = ((s.W j).card : ℝ) /
      ((bohrSet (s.Γv j) (s.ρv j)).card : ℝ) := by
  have h := hs.gamma_def j
  rw [hc j, gamma448_zero448] at h
  rw [h, density438_audit448, Finset.inter_eq_left.mpr (hs.WsubB j)]

/-- `GainKM496` verbatim (Sub553Ledger:185-191). -/
theorem gainKM496_exact (k : ℕ)
    (RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop) :
    GainKM496 k RowFail C2Fail G2kFail ↔
      ∀ γ γ' : Fin k → ℝ,
        (∀ j, 0 < γ j) → (∀ j, γ' j ≤ 1) → (∀ j, γ j ≤ γ' j) →
          (RowFail γ → ∃ j, γ j * (1 + 1 / 32) ≤ γ' j) ∧
          (C2Fail γ → ∃ j, γ j * (1 + 1 / 32) ≤ γ' j) ∧
          (G2kFail γ → ∃ j, γ j * (1 + 1 / 32) ≤ γ' j) :=
  Iff.rfl

/-- The universal `GainKM496` is **false** for a nonempty failure
predicate (adversary `γ':=γ`; Sub444/Sub555 vacuity audit): a specified
successor can only discharge the clause at its own `γ'`, never
`GainKM496` as stated. -/
theorem gainKM496_universal_impossible {k : ℕ} (hk : 0 < k) :
    ¬ GainKM496 k (fun _ => True) (fun _ => False) (fun _ => False) := by
  intro hGain
  obtain ⟨hrow, -, -⟩ := hGain (fun _ => 1 / 2) (fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => le_rfl)
  obtain ⟨j, hj⟩ := hrow trivial
  norm_num at hj

/-- Sub553 conversion cited: `GainKM496 ⇒ Gain438 k 288` for `k≥9216`
(Sub553Ledger:243-262); the converse (hence (1+1/32) from Sub556
`δ=c496/(9216k²)`) is false — see `succ497_gainKM_clause` in §5 for the
specified-successor form. -/
theorem gainKM496_to_gain438_288_check {k : ℕ} (hk : 9216 ≤ k)
    {RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop}
    (hGain : GainKM496 k RowFail C2Fail G2kFail) :
    Gain438 k 288 RowFail C2Fail G2kFail :=
  gainKM496_to_gain438_288 hk hGain

/-- `config438_of_gains` `hStep` shape verbatim (Sub440Config:850-861):
the terminal package `Iter452`/`config452_final` must deliver is
exactly `X' W γ α m` with `m≤|X'|`, `0<γ`, `X'⊆S`, `W⊆2S`,
`Z438≥2^{-k}`, `Vol438`, `α`-floor, `γ_j≥α²/2` — no `B_j` field. -/
theorem config438_of_gains_hStep_check {k : ℕ} {C1 : ℝ} (hk2 : 2 ≤ k)
    (hC1 : 0 ≤ C1)
    (hStep : ∀ (N : ℕ) [NeZero N] (S : Finset (ZMod N)),
      (1 / (17 * (Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ) →
      oneThirteenthThreshold (C438Of C1) k ≤ (N : ℝ) →
      ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (α : ℝ) (m : ℕ),
        0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
        (∀ i, X' i ⊆ S) ∧
        (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
        1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
        Vol438 C1 α k N m ∧
        1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α ∧ α ≤ 1 ∧
        (∀ j, α ^ 2 / 2 ≤ γ j)) :
    Sub437Scaled435.Config (C438Of C1) k :=
  config438_of_gains hk2 hC1 hStep

/-- `Terminal455` verbatim (Sub457Iter:630-639) and its `Iter452`
extraction (`iter452_construction455`, Sub457Iter:648): the terminal
package is `X' W γ m` with `γ_j≥exp(-C442g·H)`, `Z438≥2^{-k}` and the
`exp(-Cinit452·H²)` volume floor — again no `B_j`. -/
theorem terminal455_exact :
    Terminal455 ↔
      ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}, Odd N →
        1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
        (N : ℝ) * α ≤ (S.card : ℝ) →
        ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
          0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
          (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
          (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
          1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
          (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (m : ℝ) :=
  Iff.rfl

theorem iter452_of_terminal455_check (hTerm : Terminal455) : Iter452 :=
  iter452_construction455 hTerm

/-- `kernel455` reads only `(X',W,γ)` (Sub457Iter:289-292): no ambient
`B_j` occurs in its definition. -/
theorem kernel455_exact {k N : ℕ} (X' W : Fin k → Finset (ZMod N))
    (γ : Fin k → ℝ) (i j : Fin k) (x : ↥(X' i)) (y : ↥(X' j)) :
    kernel455 X' W γ i j x y =
      (if (x : ZMod N) + (y : ZMod N) ∈ W j then (γ j)⁻¹ else 0) :=
  rfl

/-! ## §1. `State497` / `Inv497`: the Bohr-free step invariant -/

/-- One step state. `B_j` is an arbitrary finite ambient (Bohr or thin);
`(Γv_j,ρv_j,c_j)` is an optional centred-Bohr presentation of `B_j`
(bookkeeping for rank accounting; stale after a thin step). `loss` is
the cumulative log-volume exponent spent so far. -/
structure State497 (k N : ℕ) where
  X' : Fin k → Finset (ZMod N)
  W : Fin k → Finset (ZMod N)
  B : Fin k → Finset (ZMod N)
  γ : Fin k → ℝ
  m : ℕ
  Γv : Fin k → Finset (AddChar (ZMod N) ℂ)
  ρv : Fin k → ℝ
  cj : Fin k → ZMod N
  loss : ℝ

/-- `Inv497`: exactly the fields the producers deliver and the
consumers read. Deliberately drops `Inv458`'s `XsubB`, regularity,
`gamma_def` in centred-Bohr form, and `a/V` scalars (Sub472 O1-O6). -/
structure Inv497 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ)
    (s : State497 k N) : Prop where
  mpos : 0 < s.m
  mcards : ∀ i, s.m ≤ (s.X' i).card
  Bne : ∀ j, (s.B j).Nonempty
  WsubB : ∀ j, s.W j ⊆ s.B j
  γdef : ∀ j, s.γ j = ((s.W j).card : ℝ) / ((s.B j).card : ℝ)
  γpos : ∀ j, 0 < s.γ j
  γle1 : ∀ j, s.γ j ≤ 1
  γexp : ∀ j, Real.exp (-(C442g * H442 k)) ≤ s.γ j
  γα : ∀ j, α ^ 2 / 2 ≤ s.γ j
  XsubS : ∀ i, s.X' i ⊆ S
  Wdouble : ∀ j, ∀ w ∈ s.W j, ∃ z ∈ S, w = z + z
  loss_nonneg : 0 ≤ s.loss
  vol_floor : (N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2)) *
      Real.exp (-s.loss) ≤ (s.m : ℝ)

theorem gamma_exp5000_of_inv497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {α : ℝ} {s : State497 k N} (hs : Inv497 S α s) (j : Fin k) :
    Real.exp (-(5000 * H442 k)) ≤ s.γ j := hs.γexp j

theorem Xne_of_inv497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s : State497 k N} (hs : Inv497 S α s) (i : Fin k) : (s.X' i).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le hs.mpos (hs.mcards i))

/-- Product floor `∏γ ≥ exp(-5000kH)` and its log form (for step
counts; Sub556 `prod_exp_le496`, Sub553 `steps_le_320000496`). -/
theorem log_prod_inv_le497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {α : ℝ} {s : State497 k N} (hs : Inv497 S α s) :
    Real.log (∏ j, s.γ j)⁻¹ ≤ 5000 * (k : ℝ) * H442 k := by
  have hprod : Real.exp (-(5000 * (k : ℝ) * H442 k)) ≤ ∏ j, s.γ j :=
    prod_exp_le496 (fun j => gamma_exp5000_of_inv497 hs j)
  have hlog : -(5000 * (k : ℝ) * H442 k) ≤ Real.log (∏ j, s.γ j) := by
    have h := Real.log_le_log (Real.exp_pos _) hprod
    rwa [Real.log_exp] at h
  rw [Real.log_inv]
  linarith

/-! ## §2. `Successor497`: the step relation -/

/-- **Successor497** `Successor497 L δ s t`: `t` is obtained from `s` by
one gain step at some coordinate `j0` with log-loss `stepLoss ≤ L` and
gain factor `1+δ` at `j0`. Off `j0` everything relevant is frozen.
At `j0`: `γ''_{j0} ≥ γ_{j0}(1+δ)`, `γ''_{j0}=|W''_{j0}|/|B''_{j0}|`
(`B''_{j0}=P` thin, or centred Bohr `x'+B'`), `W''⊆B''`, and either
centred-Bohr accounting (rank `≤ rank+1`, `B''` presented by
`(Γv'',ρv'',c'')`) or thin accounting (`γ^R|X'|≤|B''|`,
`stepLoss=R·5000H`). `B''_{j0}⊆B_{j0}` and `X''_{j0}⊆B''_{j0}` are
**not** required (false for Sub556 `P=x₀+T`, `X''_{j0}=T`; audit §4). -/
abbrev Successor497 {k N : ℕ} [NeZero N] (L δ : ℝ) (s t : State497 k N) : Prop :=
  ∃ j0 : Fin k, ∃ stepLoss : ℝ,
    0 ≤ stepLoss ∧ stepLoss ≤ L ∧ t.loss = s.loss + stepLoss ∧
    Real.exp (-stepLoss) * (s.m : ℝ) ≤ (t.m : ℝ) ∧
    0 < t.m ∧ (∀ i, t.m ≤ (t.X' i).card) ∧
    (∀ i, t.X' i ⊆ s.X' i) ∧ (∀ j, t.W j ⊆ s.W j) ∧
    (∀ l, l ≠ j0 → t.B l = s.B l) ∧ (∀ l, l ≠ j0 → t.γ l = s.γ l) ∧
    (∀ l, l ≠ j0 → t.X' l = s.X' l) ∧ (∀ l, l ≠ j0 → t.W l = s.W l) ∧
    (∀ j, s.γ j ≤ t.γ j) ∧ s.γ j0 * (1 + δ) ≤ t.γ j0 ∧
    t.γ j0 = ((t.W j0).card : ℝ) / ((t.B j0).card : ℝ) ∧
    (∀ j, t.W j ⊆ t.B j) ∧ (∀ j, (t.B j).Nonempty) ∧
    (∀ l, l ≠ j0 → t.Γv l = s.Γv l ∧ t.ρv l = s.ρv l ∧ t.cj l = s.cj l) ∧
    ((((t.Γv j0).card : ℝ) ≤ ((s.Γv j0).card : ℝ) + 1 ∧
      t.B j0 = bohrSetAt448 (t.Γv j0) (t.ρv j0) (t.cj j0)) ∨
    (∃ R : ℕ, (s.γ j0) ^ R * ((s.X' j0).card : ℝ) ≤ ((t.B j0).card : ℝ) ∧
      stepLoss = ((R : ℕ) : ℝ) * (5000 * H442 k)))

/-- `Inv497` is preserved by any `Successor497` step. -/
theorem inv497_of_succ497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {α : ℝ} {s t : State497 k N} {L δ : ℝ}
    (hs : Inv497 S α s) (hsucc : Successor497 L δ s t) : Inv497 S α t := by
  obtain ⟨j0, stepLoss, hstepnn, -, hlossEq, hexpm, hmpos', hmcards',
    hXsub, hWsub, hBfr, hγfr, hXfr, hWfr, hmono, -, hγj0eq, hWsubB, hBne,
    -, hacct⟩ := hsucc
  have hγdef' : ∀ j, t.γ j = ((t.W j).card : ℝ) / ((t.B j).card : ℝ) := by
    intro j
    by_cases hj : j = j0
    · subst hj; exact hγj0eq
    · rw [hγfr j hj, hWfr j hj, hBfr j hj]; exact hs.γdef j
  refine ⟨hmpos', hmcards', hBne, hWsubB, hγdef', ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact fun j => lt_of_lt_of_le (hs.γpos j) (hmono j)
  · intro j
    rw [hγdef' j]
    exact div_le_one_of_le₀
      (by exact_mod_cast Finset.card_le_card (hWsubB j))
      (Nat.cast_nonneg _)
  · exact fun j => le_trans (hs.γexp j) (hmono j)
  · exact fun j => le_trans (hs.γα j) (hmono j)
  · exact fun i => (hXsub i).trans (hs.XsubS i)
  · exact fun j w hw => hs.Wdouble j w (hWsub j hw)
  · rw [hlossEq]; exact add_nonneg hs.loss_nonneg hstepnn
  · have hexp : Real.exp (-t.loss) =
        Real.exp (-s.loss) * Real.exp (-stepLoss) := by
      rw [hlossEq, show -(s.loss + stepLoss) = -s.loss + -stepLoss by ring,
        Real.exp_add]
    calc (N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2)) *
          Real.exp (-t.loss)
        = ((N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2)) *
            Real.exp (-s.loss)) * Real.exp (-stepLoss) := by
          rw [hexp]; ring
      _ ≤ (s.m : ℝ) * Real.exp (-stepLoss) :=
          mul_le_mul_of_nonneg_right hs.vol_floor (Real.exp_pos _).le
      _ = Real.exp (-stepLoss) * (s.m : ℝ) := by ring
      _ ≤ (t.m : ℝ) := hexpm

/-- Product gain from a `Successor497` step at its own `δ`
(Sub440 `prod_gain_single438`). -/
theorem prod_gain_of_succ497 {k N : ℕ} [NeZero N] {s t : State497 k N} {L δ : ℝ}
    (hγpos : ∀ j, 0 < s.γ j) (hsucc : Successor497 L δ s t) :
    (∏ j, s.γ j) * (1 + δ) ≤ ∏ j, t.γ j := by
  obtain ⟨j0, stepLoss, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    hmono, hgain, hrest⟩ := hsucc
  exact prod_gain_single438 hγpos hmono ⟨j0, hgain⟩

/-- Machine step relation: genuine successor with `δ ≥ δmin`,
log-loss `≤ Lmax`. -/
abbrev SuccRel497 {k N : ℕ} [NeZero N] (δmin Lmax : ℝ) (s t : State497 k N) : Prop :=
  ∃ δ L : ℝ, δmin ≤ δ ∧ 0 ≤ L ∧ L ≤ Lmax ∧ Successor497 L δ s t

theorem prod_gain_of_succRel497 {k N : ℕ} [NeZero N] {s t : State497 k N}
    {δmin Lmax : ℝ} (hγpos : ∀ j, 0 < s.γ j)
    (hrel : SuccRel497 δmin Lmax s t) :
    (∏ j, s.γ j) * (1 + δmin) ≤ ∏ j, t.γ j := by
  obtain ⟨δ, L, hδge, -, -, hsucc⟩ := hrel
  obtain ⟨j0, stepLoss, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    hmono, hgain, hrest⟩ := hsucc
  refine prod_gain_single438 hγpos hmono ⟨j0, ?_⟩
  refine le_trans ?_ hgain
  exact mul_le_mul_of_nonneg_left (by linarith) (hγpos j0).le

/-! ## §2b. Terminal predicate and failure predicates (kernel455 only) -/

/-- Terminal predicate for `State497`: the Sub457 `terminal_Z455` tests
for `kernel455` at bound `Bnd` and even `p` (cf. Sub460 `Term458`, with
`State497` in place of `State458`; no `B_j` occurs). -/
abbrev Term497 {k N : ℕ} (Bnd : ℝ) (p : ℕ) (s : State497 k N) : Prop :=
  1 ≤ Bnd ∧ 2 ≤ p ∧ Even p ∧ ((4 * Bnd) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
  (∀ i j, i < j → ∀ (x : ↥(s.X' i)) (y : ↥(s.X' j)),
    0 ≤ kernel455 s.X' s.W s.γ i j x y ∧
      kernel455 s.X' s.W s.γ i j x y ≤ Bnd) ∧
  (∀ i j, i < j → ∀ x : ↥(s.X' i),
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
      weightedExpect uniformWeight (kernel455 s.X' s.W s.γ i j x)) ∧
  (∀ i j, i < j →
    uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
      (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (p + 1)) ∧
  (∀ i j, i < j →
    uniformGridRawMoment (2 * k) (k * p)
      (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (k * p))

/-- Row failure: negation of the Row test of `Term497`. -/
abbrev RowFail497 {k N : ℕ} (s : State497 k N) : Prop :=
  ∃ i j : Fin k, i < j ∧ ∃ x : ↥(s.X' i),
    weightedExpect uniformWeight (kernel455 s.X' s.W s.γ i j x) <
      1 - 1 / (9216 * (k : ℝ) ^ 2)

/-- C2 failure at `p`: exactly Sub556 `c2_gain496`'s `hfail` shape. -/
abbrev C2Fail497 {k N : ℕ} (p : ℕ) (s : State497 k N) : Prop :=
  ∃ i j : Fin k, i < j ∧
    (2 : ℝ) ^ (p + 1) <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 s.X' s.W s.γ i j)

/-- G2k failure at `p`: exactly Sub556 `g2k_gain496`'s `hfail` shape. -/
abbrev G2kFail497 {k N : ℕ} (p : ℕ) (s : State497 k N) : Prop :=
  ∃ i j : Fin k, i < j ∧
    (2 : ℝ) ^ (k * p) <
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 s.X' s.W s.γ i j)

/-- Minimum-card floor for a finite family of nonempty finsets. -/
theorem exists_minCard497 {k N : ℕ} (hk : 0 < k)
    (Y : Fin k → Finset (ZMod N)) (hYne : ∀ i, (Y i).Nonempty) :
    ∃ m : ℕ, 0 < m ∧ (∀ i, m ≤ (Y i).card) ∧ ∃ i0, m = (Y i0).card := by
  have hne : (Finset.univ.image (fun i => (Y i).card)).Nonempty :=
    ⟨(Y ⟨0, hk⟩).card,
      Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩⟩
  set m := (Finset.univ.image (fun i => (Y i).card)).min' hne with hmdef
  obtain ⟨i0, -, hi0⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ hne)
  refine ⟨m, ?_, fun i => Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), ⟨i0, hi0.symm⟩⟩
  have hpos : 0 < (Y i0).card := Finset.card_pos.mpr (hYne i0)
  omega

/-! ## §3. (1) Sub556 C2/G2k successors satisfy `Successor497` -/

/-- **C2 successor is a `Successor497` step.** Instantiation:
`B''_j = P = x₀+T` at the failing coordinate `j`, `B''_l = B_l` else;
`X''_j = T`, `W''_j = W_j ∩ P`; `γ''_j = |W''_j|/|P|`, monotone with
equality off `j`; gain `1 + c496/(9216k²)`; thin volume
`γ_j²·|X'_j| ≤ |P|` (Sub556 `c2_gain496`). Note `X''_j = T ⊄ P` and
`P ⊄ B_j` in general: `Successor497` correctly does not require them. -/
theorem c2_succ497_of_inv497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {α : ℝ} {s : State497 k N} (hs : Inv497 S α s) (hk : 0 < k)
    {p : ℕ} (hp16 : 16 ≤ p)
    (hfail : ∃ i j, i < j ∧
      (2 : ℝ) ^ (p + 1) <
        uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
          (kernel455 s.X' s.W s.γ i j)) :
    ∃ t : State497 k N, Inv497 S α t ∧
      Successor497 ((2 : ℝ) * (5000 * H442 k))
        (c496 / (9216 * (k : ℝ) ^ 2)) s t := by
  classical
  obtain ⟨i, j, hij, r, -, xs, x₀, -, T, P, γ2, X2, W2, -, hTsub, hTne, -,
    hPdef, hPne, hPcard, hγ2def, hX2def, hW2def, hgain, hmono, -, -, -, -,
    hγ2jratio, -, hvol2, hrest⟩ :=
    c2_gain496 hk hp16 (fun i => Xne_of_inv497 hs i) hs.γpos hs.γle1
      hs.XsubS hs.Wdouble hfail
  have hX2j : X2 j = T := by rw [hX2def, Function.update_self]
  have hW2j : W2 j = s.W j ∩ P := by rw [hW2def, Function.update_self]
  have hX2ne : ∀ l, (X2 l).Nonempty := by
    intro l
    by_cases hl : l = j
    · subst hl; rw [hX2j]; exact hTne
    · have : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
      rw [this]; exact Xne_of_inv497 hs l
  obtain ⟨m2, hm2pos, hm2le, i0, hm2eq⟩ := exists_minCard497 hk X2 hX2ne
  have hXjposR : (0 : ℝ) < ((s.X' j).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (Xne_of_inv497 hs j)
  have hvol2' : (s.γ j) ^ 2 * ((s.X' j).card : ℝ) ≤ (P.card : ℝ) :=
    (le_div_iff₀ hXjposR).mp hvol2
  have hγsqle1 : (s.γ j) ^ 2 ≤ 1 := pow_le_one₀ (hs.γpos j).le (hs.γle1 j)
  have hge_i : ∀ l, (s.γ j) ^ 2 * (s.m : ℝ) ≤ ((X2 l).card : ℝ) := by
    intro l
    by_cases hl : l = j
    · rw [hl]
      have h1 : (s.γ j) ^ 2 * (s.m : ℝ) ≤ (s.γ j) ^ 2 * ((s.X' j).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs.mcards j)
          (pow_nonneg (hs.γpos j).le 2)
      refine le_trans h1 (le_trans hvol2' ?_)
      rw [hX2j, ← hPcard]
    · have hl2 : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
      rw [hl2]
      calc (s.γ j) ^ 2 * (s.m : ℝ) ≤ 1 * (s.m : ℝ) :=
            mul_le_mul_of_nonneg_right hγsqle1 (Nat.cast_nonneg _)
        _ = (s.m : ℝ) := one_mul _
        _ ≤ ((s.X' l).card : ℝ) := by exact_mod_cast hs.mcards l
  have hm2ge : (s.γ j) ^ 2 * (s.m : ℝ) ≤ (m2 : ℝ) := by
    rw [hm2eq]; exact_mod_cast hge_i i0
  have hexpγ : Real.exp (-((2 : ℝ) * (5000 * H442 k))) ≤ (s.γ j) ^ 2 := by
    have h1 : (Real.exp (-(5000 * H442 k))) ^ 2 ≤ (s.γ j) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (gamma_exp5000_of_inv497 hs j) 2
    have h2 : (Real.exp (-(5000 * H442 k))) ^ 2 =
        Real.exp (-((2 : ℝ) * (5000 * H442 k))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [h2] at h1
  set t : State497 k N := ⟨X2, W2, Function.update s.B j P, γ2, m2, s.Γv,
    s.ρv, s.cj, s.loss + (2 : ℝ) * (5000 * H442 k)⟩ with htdef
  have htX : t.X' = X2 := rfl
  have htW : t.W = W2 := rfl
  have htB : t.B = Function.update s.B j P := rfl
  have htγ : t.γ = γ2 := rfl
  have htm : t.m = m2 := rfl
  have htloss : t.loss = s.loss + (2 : ℝ) * (5000 * H442 k) := rfl
  have hsucc : Successor497 ((2 : ℝ) * (5000 * H442 k))
      (c496 / (9216 * (k : ℝ) ^ 2)) s t := by
    refine ⟨j, (2 : ℝ) * (5000 * H442 k), ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, hmono, hgain, ?_, ?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (by norm_num)
        (mul_nonneg (by norm_num) (H442_pos k).le)
    · rw [htloss]
    · refine le_trans ?_ hm2ge
      exact mul_le_mul_of_nonneg_right hexpγ (Nat.cast_nonneg _)
    · rw [htm]; exact hm2pos
    · rw [htm, htX]; exact hm2le
    · intro l
      by_cases hl : l = j
      · subst hl; rw [htX, hX2j]; exact hTsub
      · have : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
        rw [htX, this]
    · intro l
      by_cases hl : l = j
      · subst hl; rw [htW, hW2j]; exact Finset.inter_subset_left
      · have : W2 l = s.W l := by rw [hW2def, Function.update_of_ne hl]
        rw [htW, this]
    · intro l hl; rw [htB, Function.update_of_ne hl]
    · intro l hl; rw [htγ, hγ2def, Function.update_of_ne hl]
    · intro l hl
      have : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
      rw [htX, this]
    · intro l hl
      have : W2 l = s.W l := by rw [hW2def, Function.update_of_ne hl]
      rw [htW, this]
    · rw [htγ, htW, htB, Function.update_self]; exact hγ2jratio
    · intro l
      by_cases hl : l = j
      · subst hl
        rw [htW, htB, hW2j, Function.update_self]; exact Finset.inter_subset_right
      · have h1 : W2 l = s.W l := by rw [hW2def, Function.update_of_ne hl]
        have h2 : Function.update s.B j P l = s.B l :=
          Function.update_of_ne hl _ _
        rw [htW, htB, h1, h2]; exact hs.WsubB l
    · intro l
      by_cases hl : l = j
      · subst hl; rw [htB, Function.update_self]; exact hPne
      · rw [htB, Function.update_of_ne hl]; exact hs.Bne l
    · intro l _; exact ⟨rfl, rfl, rfl⟩
    · refine Or.inr ⟨2, ?_, by norm_num⟩
      rw [htB, Function.update_self]; exact hvol2'
  exact ⟨t, inv497_of_succ497 hs hsucc, hsucc⟩

/-- **G2k successor is a `Successor497` step** (Sub556 `g2k_gain496`):
`B''_j = P`, `X''_j = T`, gain `1 + c496/k`, thin volume
`γ_j^(2k)·|X'_j| ≤ |P|`, `stepLoss = 2k·5000H`. -/
theorem g2k_succ497_of_inv497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {α : ℝ} {s : State497 k N} (hs : Inv497 S α s) (hk : 0 < k)
    {p : ℕ} (hp16 : 16 ≤ p)
    (hfail : ∃ i j, i < j ∧
      (2 : ℝ) ^ (k * p) <
        uniformGridRawMoment (2 * k) (k * p)
          (kernel455 s.X' s.W s.γ i j)) :
    ∃ t : State497 k N, Inv497 S α t ∧
      Successor497 ((((2 * k : ℕ) : ℝ)) * (5000 * H442 k))
        (c496 / (k : ℝ)) s t := by
  classical
  obtain ⟨i, j, hij, r, -, xs, x₀, -, T, P, γ2, X2, W2, -, hTsub, hTne, -,
    hPdef, hPne, hPcard, hγ2def, hX2def, hW2def, hgain, hmono, -, -, -, -,
    hγ2jratio, -, hvol2k, hrest⟩ :=
    g2k_gain496 hk hp16 (fun i => Xne_of_inv497 hs i) hs.γpos hs.γle1
      hs.XsubS hs.Wdouble hfail
  have hX2j : X2 j = T := by rw [hX2def, Function.update_self]
  have hW2j : W2 j = s.W j ∩ P := by rw [hW2def, Function.update_self]
  have hX2ne : ∀ l, (X2 l).Nonempty := by
    intro l
    by_cases hl : l = j
    · subst hl; rw [hX2j]; exact hTne
    · have : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
      rw [this]; exact Xne_of_inv497 hs l
  obtain ⟨m2, hm2pos, hm2le, i0, hm2eq⟩ := exists_minCard497 hk X2 hX2ne
  have hXjposR : (0 : ℝ) < ((s.X' j).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (Xne_of_inv497 hs j)
  have hvol2k' : (s.γ j) ^ (2 * k) * ((s.X' j).card : ℝ) ≤ (P.card : ℝ) :=
    (le_div_iff₀ hXjposR).mp hvol2k
  have hγle1 : (s.γ j) ^ (2 * k) ≤ 1 :=
    pow_le_one₀ (hs.γpos j).le (hs.γle1 j)
  have hge_i : ∀ l, (s.γ j) ^ (2 * k) * (s.m : ℝ) ≤ ((X2 l).card : ℝ) := by
    intro l
    by_cases hl : l = j
    · rw [hl]
      have h1 : (s.γ j) ^ (2 * k) * (s.m : ℝ) ≤
          (s.γ j) ^ (2 * k) * ((s.X' j).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs.mcards j)
          (pow_nonneg (hs.γpos j).le _)
      refine le_trans h1 (le_trans hvol2k' ?_)
      rw [hX2j, ← hPcard]
    · have hl2 : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
      rw [hl2]
      calc (s.γ j) ^ (2 * k) * (s.m : ℝ) ≤ 1 * (s.m : ℝ) :=
            mul_le_mul_of_nonneg_right hγle1 (Nat.cast_nonneg _)
        _ = (s.m : ℝ) := one_mul _
        _ ≤ ((s.X' l).card : ℝ) := by exact_mod_cast hs.mcards l
  have hm2ge : (s.γ j) ^ (2 * k) * (s.m : ℝ) ≤ (m2 : ℝ) := by
    rw [hm2eq]; exact_mod_cast hge_i i0
  have hexpγ : Real.exp (-((((2 * k : ℕ) : ℝ)) * (5000 * H442 k))) ≤
      (s.γ j) ^ (2 * k) := by
    have h1 : (Real.exp (-(5000 * H442 k))) ^ (2 * k) ≤ (s.γ j) ^ (2 * k) :=
      pow_le_pow_left₀ (Real.exp_pos _).le (gamma_exp5000_of_inv497 hs j) _
    have h2 : (Real.exp (-(5000 * H442 k))) ^ (2 * k) =
        Real.exp (-((((2 * k : ℕ) : ℝ)) * (5000 * H442 k))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [h2] at h1
  set t : State497 k N := ⟨X2, W2, Function.update s.B j P, γ2, m2, s.Γv,
    s.ρv, s.cj,
    s.loss + ((((2 * k : ℕ) : ℝ)) * (5000 * H442 k))⟩ with htdef
  have htX : t.X' = X2 := rfl
  have htW : t.W = W2 := rfl
  have htB : t.B = Function.update s.B j P := rfl
  have htγ : t.γ = γ2 := rfl
  have htm : t.m = m2 := rfl
  have htloss : t.loss =
      s.loss + ((((2 * k : ℕ) : ℝ)) * (5000 * H442 k)) := rfl
  have hsucc : Successor497 ((((2 * k : ℕ) : ℝ)) * (5000 * H442 k))
      (c496 / (k : ℝ)) s t := by
    refine ⟨j, ((((2 * k : ℕ)) : ℝ)) * (5000 * H442 k), ?_, le_rfl, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmono, hgain, ?_, ?_, ?_, ?_, ?_⟩
    · apply mul_nonneg (Nat.cast_nonneg _)
      exact mul_nonneg (by norm_num) (H442_pos k).le
    · rw [htloss]
    · refine le_trans ?_ hm2ge
      exact mul_le_mul_of_nonneg_right hexpγ (Nat.cast_nonneg _)
    · rw [htm]; exact hm2pos
    · rw [htm, htX]; exact hm2le
    · intro l
      by_cases hl : l = j
      · subst hl; rw [htX, hX2j]; exact hTsub
      · have : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
        rw [htX, this]
    · intro l
      by_cases hl : l = j
      · subst hl; rw [htW, hW2j]; exact Finset.inter_subset_left
      · have : W2 l = s.W l := by rw [hW2def, Function.update_of_ne hl]
        rw [htW, this]
    · intro l hl; rw [htB, Function.update_of_ne hl]
    · intro l hl; rw [htγ, hγ2def, Function.update_of_ne hl]
    · intro l hl
      have : X2 l = s.X' l := by rw [hX2def, Function.update_of_ne hl]
      rw [htX, this]
    · intro l hl
      have : W2 l = s.W l := by rw [hW2def, Function.update_of_ne hl]
      rw [htW, this]
    · rw [htγ, htW, htB, Function.update_self]; exact hγ2jratio
    · intro l
      by_cases hl : l = j
      · subst hl
        rw [htW, htB, hW2j, Function.update_self]; exact Finset.inter_subset_right
      · have h1 : W2 l = s.W l := by rw [hW2def, Function.update_of_ne hl]
        have h2 : Function.update s.B j P l = s.B l :=
          Function.update_of_ne hl _ _
        rw [htW, htB, h1, h2]; exact hs.WsubB l
    · intro l
      by_cases hl : l = j
      · subst hl; rw [htB, Function.update_self]; exact hPne
      · rw [htB, Function.update_of_ne hl]; exact hs.Bne l
    · intro l _; exact ⟨rfl, rfl, rfl⟩
    · refine Or.inr ⟨2 * k, ?_, rfl⟩
      rw [htB, Function.update_self]; exact hvol2k'
  exact ⟨t, inv497_of_succ497 hs hsucc, hsucc⟩

/-! ## §4. (2) Row successor (Sub555 weak form) satisfies `Successor497` -/

/-- Uniform Row carrier package at `j0`: exactly the hypotheses of
Sub454 `row_gain452` (hence Sub555 `row_gain496_pair`) at the step
state `s`, with the Bohr presentation `s.B j0`, `s.Γv j0` identified.
`hDev` (unscaled disc deviation from `β=|B|/|G|`), regularity, and the
sampler input (`OutSpanDev452`, passed separately) are *not* implied
by `RowFail497` (Sub555 §1, Sub458 §1). -/
abbrev RowCarrier497 {k N : ℕ} [NeZero N] (εdev αB δB : ℝ) (s : State497 k N) : Prop :=
  ∃ (j0 : Fin k) (r : ℕ) (γvec : Fin r → AddChar (ZMod N) ℂ) (ρ : ℝ)
    (T : Finset (ZMod N)),
    s.B j0 = bohrSet (Finset.univ.image γvec) ρ ∧
    s.Γv j0 = Finset.univ.image γvec ∧
    0 < ρ ∧ ρ ≤ 2 ∧ IsRegularBohr (Finset.univ.image γvec) ρ ∧
    0 < ((Finset.univ.image γvec).card : ℝ) ∧
    (s.W j0).Nonempty ∧ (s.X' j0).Nonempty ∧ T.Nonempty ∧
    s.W j0 ⊆ bohrSet (Finset.univ.image γvec) ρ ∧
    s.X' j0 ⊆ bohrSet (Finset.univ.image γvec) ρ ∧
    T ⊆ bohrSet (Finset.univ.image γvec) ρ ∧
    0 < αB ∧ 0 < εdev ∧ 0 < δB ∧
    αB ≤ ((s.W j0).card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) ∧
    αB ≤ ((s.X' j0).card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) ∧
    δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) ∧
    (Finset.univ.filter
      (fun χ : AddChar (ZMod N) ℂ => χ ∉ spanChars268 γvec)).Nonempty ∧
    εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γvec) ρ)
        (s.W j0) (s.X' j0) T -
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) /
        (Fintype.card (ZMod N) : ℝ)|

/-- **Row weak successor is a `Successor497` step** (Sub454
`row_gain452` = Sub555 `row_gain496_pair` content, with concrete
`W'' = W ∩ (x'+B')` and `B''_{j0} = bohrSetAt448 Γ' ρ' x'`, so
`γ''_{j0} = |W''_{j0}|/|B''_{j0}|` by `density438_image_add448`).
Gain `δ = delta496 εdev αB δB = min((εdev/2)²αB·δB,1/16)/2`
(Sub555:649-650) — the α-form, **ledger-fatal** at Config floors
(`delta496 ≤ εdev²αB·δB/8`, Sub555 `delta496_le496`; steps
`k^{731}H`-scale, Sub555 §5/Sub481). `X'' = X'` is kept (Sub555's
`X'∩(x'+B')` serves `Inv458.XsubB`, dropped in 497, and can collapse
the `m`-floor); rank accounting is the left (Bohr) disjunct, `+1`. -/
theorem row_succ497_weak_of_carrier {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : State497 k N} (hs : Inv497 S α s)
    (hOutSpan : @OutSpanDev452 (ZMod N) _ _ _)
    {εdev αB δB : ℝ} (hcarr : RowCarrier497 εdev αB δB s) :
    ∃ t : State497 k N, Inv497 S α t ∧
      Successor497 0 (delta496 εdev αB δB) s t := by
  classical
  obtain ⟨j0, r, γvec, ρ, T, hBv, hΓv, hρ0, hρ2, hreg, hdpos, hWj, hXj,
    hT, hWsub, hXsub, hTsub, hαB, hε, hδB, hWdens, hX'dens, hδdens,
    hsout, hDev⟩ := hcarr
  obtain ⟨χ, τE, ρ', x', -, -, -, -, -, hρ'pos, -, -, -, -, hrank, hdense⟩ :=
    row_gain452 hOutSpan γvec hρ0 hρ2 hreg hdpos hWj hXj hT hWsub hXsub
      hTsub hαB hε hδB hWdens hX'dens hδdens hsout hDev
  have hγj0 : s.γ j0 = ((s.W j0).card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) := by
    rw [hs.γdef j0, hBv]
  have hgain : s.γ j0 * (1 + delta496 εdev αB δB) ≤
      dens127 (s.W j0)
        (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x' := by
    rw [hγj0]; exact hdense
  have hδnn : 0 ≤ delta496 εdev αB δB :=
    delta496_nonneg496 hε.le hαB.le hδB.le
  have hmono_j0 : s.γ j0 ≤ dens127 (s.W j0)
      (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x' :=
    le_trans (by
      calc s.γ j0 = s.γ j0 * 1 := (mul_one _).symm
        _ ≤ s.γ j0 * (1 + delta496 εdev αB δB) :=
            mul_le_mul_of_nonneg_left (by linarith) (hs.γpos j0).le) hgain
  have hγnew_eq : dens127 (s.W j0)
        (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x' =
      (((s.W j0 ∩ bohrSetAt448 (insert χ (Finset.univ.image γvec)) ρ'
        x').card : ℝ)) /
        ((bohrSetAt448 (insert χ (Finset.univ.image γvec)) ρ'
          x').card : ℝ) := by
    have h1 := density438_image_add448 (s.W j0)
      (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x'
    rw [← h1]
    exact density438_audit448 (s.W j0)
      (bohrSetAt448 (insert χ (Finset.univ.image γvec)) ρ' x')
  set t : State497 k N := ⟨s.X',
    Function.update s.W j0 (s.W j0 ∩ bohrSetAt448
      (insert χ (Finset.univ.image γvec)) ρ' x'),
    Function.update s.B j0 (bohrSetAt448
      (insert χ (Finset.univ.image γvec)) ρ' x'),
    Function.update s.γ j0 (dens127 (s.W j0)
      (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x'),
    s.m, Function.update s.Γv j0 (insert χ (Finset.univ.image γvec)),
    Function.update s.ρv j0 ρ', Function.update s.cj j0 x', s.loss⟩ with htdef
  have htX : t.X' = s.X' := rfl
  have htW : t.W = Function.update s.W j0 (s.W j0 ∩ bohrSetAt448
      (insert χ (Finset.univ.image γvec)) ρ' x') := rfl
  have htB : t.B = Function.update s.B j0 (bohrSetAt448
      (insert χ (Finset.univ.image γvec)) ρ' x') := rfl
  have htγ : t.γ = Function.update s.γ j0 (dens127 (s.W j0)
      (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x') := rfl
  have htm : t.m = s.m := rfl
  have htloss : t.loss = s.loss := rfl
  have htΓ : t.Γv = Function.update s.Γv j0
      (insert χ (Finset.univ.image γvec)) := rfl
  have htρ : t.ρv = Function.update s.ρv j0 ρ' := rfl
  have htcj : t.cj = Function.update s.cj j0 x' := rfl
  have hsucc : Successor497 0 (delta496 εdev αB δB) s t := by
    refine ⟨j0, 0, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [htloss]
    · rw [htm]; simp
    · rw [htm]; exact hs.mpos
    · rw [htm, htX]; exact hs.mcards
    · intro l; rw [htX]
    · intro l
      by_cases hl : l = j0
      · subst hl
        rw [htW, Function.update_self]; exact Finset.inter_subset_left
      · rw [htW, Function.update_of_ne hl]
    · intro l hl; rw [htB, Function.update_of_ne hl]
    · intro l hl; rw [htγ, Function.update_of_ne hl]
    · intro l _; rw [htX]
    · intro l hl; rw [htW, Function.update_of_ne hl]
    · intro l
      by_cases hl : l = j0
      · subst hl
        rw [htγ, Function.update_self]; exact hmono_j0
      · rw [htγ, Function.update_of_ne hl]
    · rw [htγ, Function.update_self]; exact hgain
    · rw [htγ, htW, htB, Function.update_self, Function.update_self,
        Function.update_self]; exact hγnew_eq
    · intro l
      by_cases hl : l = j0
      · subst hl
        rw [htW, htB, Function.update_self, Function.update_self]
        exact Finset.inter_subset_right
      · have h1 : Function.update s.W j0 (s.W j0 ∩ bohrSetAt448
            (insert χ (Finset.univ.image γvec)) ρ' x') l = s.W l :=
          Function.update_of_ne hl _ _
        have h2 : Function.update s.B j0 (bohrSetAt448
            (insert χ (Finset.univ.image γvec)) ρ' x') l = s.B l :=
          Function.update_of_ne hl _ _
        rw [htW, htB, h1, h2]; exact hs.WsubB l
    · intro l
      by_cases hl : l = j0
      · subst hl
        rw [htB, Function.update_self]
        refine ⟨x', ?_⟩
        unfold bohrSetAt448
        exact Finset.mem_image.mpr ⟨0, zero_mem_bohrSet hρ'pos.le, by simp⟩
      · rw [htB, Function.update_of_ne hl]; exact hs.Bne l
    · intro l hl
      refine ⟨?_, ?_, ?_⟩
      · rw [htΓ, Function.update_of_ne hl]
      · rw [htρ, Function.update_of_ne hl]
      · rw [htcj, Function.update_of_ne hl]
    · refine Or.inl ⟨?_, ?_⟩
      · rw [htΓ, Function.update_self, hΓv]; exact_mod_cast hrank
      · rw [htB, htΓ, htρ, htcj, Function.update_self, Function.update_self,
          Function.update_self, Function.update_self]
  exact ⟨t, inv497_of_succ497 hs hsucc, hsucc⟩

/-- Weak Row gain bound (Sub555 `delta496_le496`): the α-form
`δ ≤ εdev²·αB·δB/8` — quantitatively ledger-fatal (§6 budget). -/
theorem delta496_weak_le497 (εdev αB δB : ℝ) :
    delta496 εdev αB δB ≤ εdev ^ 2 * αB * δB / 8 :=
  delta496_le496

/-! ## §5. (3) Terminal consumption needs no Bohr hypothesis on `B` -/

/-- Gain clause of a specified successor (any `δ`). -/
theorem succ497_gain_clause {k N : ℕ} [NeZero N] {s t : State497 k N} {L δ : ℝ}
    (hsucc : Successor497 L δ s t) :
    ∃ j, s.γ j * (1 + δ) ≤ t.γ j := by
  obtain ⟨j0, stepLoss, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, hgain, hrest⟩ := hsucc
  exact ⟨j0, hgain⟩

/-- Specified-successor form of the Sub553 `GainKM496` clause: if
`δ ≥ 1/32` then the successor's gain coordinate satisfies Sub553's
`(1+1/32)` inequality. (The universal `GainKM496` is false,
`gainKM496_universal_impossible`.) -/
theorem succ497_gainKM_clause {k N : ℕ} [NeZero N] {s t : State497 k N} {L δ : ℝ}
    (hδ : (1 : ℝ) / 32 ≤ δ) (hγpos : ∀ j, 0 < s.γ j)
    (hsucc : Successor497 L δ s t) :
    ∃ j, s.γ j * (1 + 1 / 32) ≤ t.γ j := by
  obtain ⟨j, hj⟩ := succ497_gain_clause hsucc
  refine ⟨j, le_trans ?_ hj⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (hγpos j).le

/-- `two_sided438` consumption (Sub441:865-881) at `kernel455`: only
the abstract kernel values/bound and the three tests are read; the
ambient `B_j` never occurs (Sub441 has no `bohrSet` occurrence). -/
theorem two_sided497 {k N : ℕ} {s : State497 k N} {Bnd : ℝ} {p : ℕ}
    (hXne : ∀ i, (s.X' i).Nonempty)
    (hB : 1 ≤ Bnd) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * Bnd) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ (x : ↥(s.X' i)) (y : ↥(s.X' j)),
      0 ≤ kernel455 s.X' s.W s.γ i j x y ∧
        kernel455 s.X' s.W s.γ i j x y ≤ Bnd)
    (hrow : ∀ i j, i < j → ∀ x : ↥(s.X' i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (kernel455 s.X' s.W s.γ i j x))
    (hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (p + 1))
    (hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (k * p)) :
    ∀ I : Finset (Fin k),
      ((2 : ℝ) ^ I.card)⁻¹ ≤ Zval438 (kernel455 s.X' s.W s.γ) I ∧
        Zval438 (kernel455 s.X' s.W s.γ) I ≤ (2 : ℝ) ^ I.card := by
  haveI : ∀ i, Nonempty ↥(s.X' i) := by
    intro i
    obtain ⟨x, hx⟩ := hXne i
    exact ⟨⟨x, hx⟩⟩
  exact two_sided438 hB hp2 heven hpL hFB hrow hC2 hG2k

/-- Terminal `Z`: `Term497` + nonempty parts ⇒ `2^{-k} ≤ Z438`
(Sub457 `terminal_Z455` via `Z438_eq_Zval455` + `two_sided438`).
Only `(X',W,γ)` occur. -/
theorem term497_Z {k N : ℕ} {s : State497 k N} {Bnd : ℝ} {p : ℕ}
    (hXne : ∀ i, (s.X' i).Nonempty) (hT : Term497 Bnd p s) :
    1 / (2 : ℝ) ^ k ≤ Z438 s.X' s.W s.γ := by
  obtain ⟨hB1, hp2, heven, hpL, hFB, hrow, hC2, hG2k⟩ := hT
  exact terminal_Z455 hXne hB1 hp2 heven hpL hFB hrow hC2 hG2k

/-- Trim consumption (Sub438 `trim438_spec438:320-331`) at `kernel455`
with frozen targets `univ`: kept mass `≥(1-1/(10000d))|X'_i|` or a bad
carrier; hypotheses are only `Fintype`/`Nonempty` of the subtype parts
and `0<d`, `0<k` — no `B_j`, no regularity (the Bohr occurrences in
Sub438Trim are all in the later `inTree_gain438` producer §, lines
396+). Row means are `γ_j`-normalised through `kernel455`. -/
theorem trim497 {k N : ℕ} {s : State497 k N} (hk : 0 < k)
    (hXne : ∀ i, (s.X' i).Nonempty) :
    ∃ X'' : ∀ i, Finset ↥(s.X' i), ∃ T : ∀ i, Finset ↥(s.X' i),
      (∀ i, X'' i ⊆ Finset.univ) ∧
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j →
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          rowMean438 (kernel455 s.X' s.W s.γ) (fun j => Finset.univ) i j x) ∧
      ∀ i, ((1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) *
            ((Fintype.card ↥(s.X' i) : ℝ)) ≤ ((X'' i).card : ℝ)) ∨
        ∃ j, i < j ∧ (1 / (10000 * (9216 * (k : ℝ) ^ 2) * (k : ℝ))) *
            ((Fintype.card ↥(s.X' i) : ℝ)) ≤ ((T i).card : ℝ) ∧
          (∑ x ∈ T i, ∑ y ∈ (Finset.univ : Finset ↥(s.X' j)),
            kernel455 s.X' s.W s.γ i j x y) /
              (((T i).card : ℝ) * ((Finset.univ : Finset ↥(s.X' j)).card : ℝ)) ≤
            1 - 1 / (9216 * (k : ℝ) ^ 2) ∧
          ∀ x ∈ T i, rowMean438 (kernel455 s.X' s.W s.γ)
            (fun j => Finset.univ) i j x < 1 - 1 / (9216 * (k : ℝ) ^ 2) := by
  classical
  haveI : ∀ i, Nonempty ↥(s.X' i) := by
    intro i
    obtain ⟨x, hx⟩ := hXne i
    exact ⟨⟨x, hx⟩⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact trim438_spec438 (kernel455 s.X' s.W s.γ) (fun j => Finset.univ)
    (fun j => Finset.univ_nonempty)
    (d := 9216 * (k : ℝ) ^ 2)
    (mul_pos (by norm_num) (pow_pos hkR 2)) hk

/-- `config438_of_count` consumption (Sub440:344-353): only
`(X',W,γ,m)` with `Z438`/`Dom438` — no `B_j`. -/
theorem config497_of_count {k N m : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {s : State497 k N}
    (hmpos : 0 < m) (hm : ∀ i, m ≤ (s.X' i).card)
    (hγ : ∀ j, 0 < s.γ j)
    (hXS : ∀ i, s.X' i ⊆ S)
    (hWS : ∀ j, ∀ w ∈ s.W j, ∃ z ∈ S, w = z + z)
    (hZ : 1 / (2 : ℝ) ^ k ≤ Z438 s.X' s.W s.γ)
    (hDom : Dom438 s.X' s.γ m) :
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j : Fin k, i < j → ∃ z ∈ S, a i + a j = z + z :=
  config438_of_count hmpos hm hγ hXS hWS hZ hDom

/-- `Dom438` arithmetic consumption (Sub440 `dom438_arith:482-490`):
`Vol438` + `γ_j ≥ α²/2` + threshold ⇒ `Dom438`; the `B_j`-floors in
Sub515 (`γ_j=|W_j|/|B_j|≥α/2` at *initial* paired scales,
`paired_scales488`) feed the `γα`/`Vol438` hypotheses but are not
read by `dom438_arith` itself. -/
theorem dom497_of_vol {k N m : ℕ} [NeZero N] {s : State497 k N} {α C1 : ℝ}
    (hC1 : 0 ≤ C1) (hk2 : 2 ≤ k) (hmpos : 0 < m)
    (hm : ∀ i, m ≤ (s.X' i).card) (hVol : Vol438 C1 α k N m)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hγlow : ∀ j, α ^ 2 / 2 ≤ s.γ j)
    (hthr : oneThirteenthThreshold (C438Of C1) k ≤ (N : ℝ)) :
    Dom438 s.X' s.γ m :=
  dom438_arith C1 hC1 hk2 hmpos hm hVol hαlow hα1 hγlow hthr

/-! ## §6. (4) Assembly: `RowGain497` interface, budget, `config497` -/

/-- **Row-gain interface** (named hypothesis package, parametric in
the loss bound `L` and gain increment `δR`): every `Inv497` state
with `RowFail497` has an `Inv497` successor with gain `1+δR`.
The sibling carrier route is expected to discharge this with
`δR ≥ c/(9216k²)²` resp. `c/(9216k²)` at a RowFail carrier. The
Sub555 weak form discharges it only under a uniform carrier
(`rowGain497_weak_of_carrier` below) with `δR = delta496 …`, which
fails the budget at Config floors. -/
abbrev RowGain497 (k N : ℕ) [NeZero N] (S : Finset (ZMod N)) (α L δR : ℝ) : Prop :=
  ∀ s : State497 k N, Inv497 S α s → RowFail497 s →
    ∃ t : State497 k N, Inv497 S α t ∧ Successor497 L δR s t

/-- Weak discharge of `RowGain497` under a uniform carrier: gain
`δR = delta496 εdev αB δB` (α-form; ledger-fatal unless
`Budget497` is met, which at Config floors it is not: §5 of `.md`). -/
theorem rowGain497_weak_of_carrier {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α εdev αB δB : ℝ}
    (hOutSpan : @OutSpanDev452 (ZMod N) _ _ _)
    (hCarrier : ∀ s : State497 k N, Inv497 S α s →
      RowCarrier497 εdev αB δB s) :
    RowGain497 k N S α 0 (delta496 εdev αB δB) := by
  intro s hs _
  obtain ⟨j0, r, γvec, ρ, T, hBv, hΓv, hρ0, hρ2, hreg, hdpos, hWj, hXj,
    hT, hWsub, hXsub, hTsub, hαB, hε, hδB, hWdens, hX'dens, hδdens,
    hsout, hDev⟩ := hCarrier s hs
  exact row_succ497_weak_of_carrier hs hOutSpan ⟨j0, r, γvec, ρ, T, hBv,
    hΓv, hρ0, hρ2, hreg, hdpos, hWj, hXj, hT, hWsub, hXsub, hTsub, hαB,
    hε, hδB, hWdens, hX'dens, hδdens, hsout, hDev⟩

/-- Uniform kernel bound from the `γα` floor: `γ_j⁻¹ ≤ 2/α²`
(Sub457 `kernel455_bounds455` with `Bnd = 2/α²`). -/
theorem kernel_bound497 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s : State497 k N} (hs : Inv497 S α s) (hαpos : 0 < α) (hα1 : α ≤ 1) :
    ∀ i j, i < j → ∀ (x : ↥(s.X' i)) (y : ↥(s.X' j)),
      0 ≤ kernel455 s.X' s.W s.γ i j x y ∧
        kernel455 s.X' s.W s.γ i j x y ≤ 2 / α ^ 2 := by
  have hB1 : (1 : ℝ) ≤ 2 / α ^ 2 := by
    rw [le_div_iff₀ (pow_pos hαpos 2)]
    have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hαpos.le hα1
    linarith
  have hγB : ∀ j, (s.γ j)⁻¹ ≤ 2 / α ^ 2 := by
    intro j
    have h := inv_anti₀ (by positivity : (0 : ℝ) < α ^ 2 / 2) (hs.γα j)
    rwa [inv_div] at h
  exact kernel455_bounds455 hB1 hγB hs.γpos

/-- Choice of a large even test exponent `p ≥ 16` with
`((4*Bnd)^k)^3 ≤ 2^p`. -/
theorem exists_p497 {k : ℕ} {Bnd : ℝ} (hB : 1 ≤ Bnd) :
    ∃ p : ℕ, 16 ≤ p ∧ Even p ∧ ((4 * Bnd) ^ k) ^ 3 ≤ (2 : ℝ) ^ p := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (((4 * Bnd) ^ k) ^ 3)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 * max q 8, by have h8 := Nat.le_max_right q 8; omega,
    ⟨max q 8, by ring⟩, ?_⟩
  refine le_trans hq.le ?_
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  calc q ≤ max q 8 := Nat.le_max_left q 8
    _ ≤ 2 * max q 8 := Nat.le_mul_of_pos_left _ (by norm_num)

/-- Step specification from the three mode interfaces: at an
`Inv497` state, either terminal (stutter) or a `SuccRel497 δmin Lmax`
successor (Row via `RowGain497`, C2/G2k via §3). The kernel bound is
uniform (`2/α²`), so non-terminality gives a genuine test failure. -/
theorem stepSpec497_of_interfaces {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} (hk : 0 < k) (hαpos : 0 < α)
    (hα1 : α ≤ 1) {p : ℕ} (hp16 : 16 ≤ p) (heven : Even p)
    (hpL : ((4 * (2 / α ^ 2)) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    {δR LR δmin Lmax : ℝ} (hδRle : δmin ≤ δR)
    (hδCle : δmin ≤ c496 / (9216 * (k : ℝ) ^ 2))
    (hδGle : δmin ≤ c496 / (k : ℝ))
    (hLRnn : 0 ≤ LR) (hLRle : LR ≤ Lmax)
    (hLC2 : (2 : ℝ) * (5000 * H442 k) ≤ Lmax)
    (hLG2k : (((2 * k : ℕ) : ℝ)) * (5000 * H442 k) ≤ Lmax)
    (hRow : RowGain497 k N S α LR δR) :
    ∀ s : State497 k N, Inv497 S α s →
      ∃ t : State497 k N, Inv497 S α t ∧
        (Term497 (2 / α ^ 2) p s → t = s) ∧
        (¬ Term497 (2 / α ^ 2) p s → SuccRel497 δmin Lmax s t) := by
  classical
  intro s hs
  have hB1 : (1 : ℝ) ≤ 2 / α ^ 2 := by
    rw [le_div_iff₀ (pow_pos hαpos 2)]
    have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hαpos.le hα1
    linarith
  have hp2 : 2 ≤ p := by omega
  have hker := kernel_bound497 hs hαpos hα1
  by_cases hT : Term497 (2 / α ^ 2) p s
  · exact ⟨s, hs, fun _ => rfl, fun hn => (hn hT).elim⟩
  · by_cases hrow : ∀ i j, i < j → ∀ x : ↥(s.X' i),
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          weightedExpect uniformWeight (kernel455 s.X' s.W s.γ i j x)
    · by_cases hc2 : ∀ i j, i < j →
          uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
            (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (p + 1)
      · by_cases hg2k : ∀ i j, i < j →
            uniformGridRawMoment (2 * k) (k * p)
              (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (k * p)
        · exact absurd ⟨hB1, hp2, heven, hpL, hker, hrow, hc2, hg2k⟩ hT
        · have hfail : G2kFail497 p s := by
            by_contra hnf
            apply hg2k
            unfold G2kFail497 at hnf
            push_neg at hnf
            exact hnf
          obtain ⟨t, htInv, hsucc⟩ :=
            g2k_succ497_of_inv497 hs hk hp16 hfail
          refine ⟨t, htInv, fun ht => (hT ht).elim, fun _ => ?_⟩
          exact ⟨c496 / (k : ℝ), (((2 * k : ℕ) : ℝ)) * (5000 * H442 k),
            hδGle, mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (by norm_num) (H442_pos k).le), hLG2k, hsucc⟩
      · have hfail : C2Fail497 p s := by
          by_contra hnf
          apply hc2
          unfold C2Fail497 at hnf
          push_neg at hnf
          exact hnf
        obtain ⟨t, htInv, hsucc⟩ :=
          c2_succ497_of_inv497 hs hk hp16 hfail
        refine ⟨t, htInv, fun ht => (hT ht).elim, fun _ => ?_⟩
        exact ⟨c496 / (9216 * (k : ℝ) ^ 2), (2 : ℝ) * (5000 * H442 k),
          hδCle, mul_nonneg (by norm_num)
            (mul_nonneg (by norm_num) (H442_pos k).le), hLC2, hsucc⟩
    · have hfail : RowFail497 s := by
        by_contra hnf
        apply hrow
        unfold RowFail497 at hnf
        push_neg at hnf
        exact hnf
      obtain ⟨t, htInv, hsucc⟩ := hRow s hs hfail
      exact ⟨t, htInv, fun ht => (hT ht).elim,
        fun _ => ⟨δR, LR, hδRle, hLRnn, hLRle, hsucc⟩⟩

/-- Uniform minimum gain over the three modes. -/
noncomputable def deltaMinOf (δR : ℕ → ℝ) (k : ℕ) : ℝ :=
  min (δR k) (min (c496 / (9216 * (k : ℝ) ^ 2)) (c496 / (k : ℝ)))

/-- Uniform per-step log-loss bound over the three modes. -/
noncomputable def LmaxOf (LRow : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (LRow k) ((((2 * k : ℕ) : ℝ)) * (5000 * H442 k))

/-- **Budget condition** (`δ·steps ≤ budget`): initial exponent
`20000H²` plus `(steps bound)·Lmax` fits in the `Vol438 C1_496`
exponent `C1_496·k^10·H^7` (`C1_496 = 10^130`, Sub553). With
`δmin ≥ c/(9216k²)²` this is `O(k^6H²) ≤ 10^130·k^10·H^7` eventually;
with the weak Row `delta496` it fails (steps `k^{731}H`). -/
abbrev Budget497 (k : ℕ) (δmin Lmax : ℝ) : Prop :=
  20000 * (H442 k) ^ 2 +
      ((2 / δmin) * (5000 * (k : ℝ) * H442 k)) * Lmax ≤
    C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7

/-- Initial-data interface: an `Inv497` state at loss `0` (initial
paired Bohr scales, e.g. Sub515 `paired_scales488`, supply this;
not proved here). -/
abbrev Init497 (k N : ℕ) [NeZero N] (S : Finset (ZMod N)) (α : ℝ) : Prop :=
  ∃ s0 : State497 k N, Inv497 S α s0 ∧ s0.loss = 0

/-- **Config assembly modulo `RowGain497` + `Init497` + `Budget497`**
(Sub553 ledger shape: `C = C438Of C1_496`, `C1_496 = 10^130`):
the dependent-choice machine (`exists_terminal_seq455`) runs
`StepSpec497` to a terminal state within `(2/δmin)·5000kH` steps,
total loss `≤ steps·Lmax`, terminal `Vol438 C1_496` + `Z438 ≥ 2^{-k}`,
then Sub440 `config438_of_gains`. -/
theorem config497 (δR LRow : ℕ → ℝ)
    (hInit : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)),
      (1 / (17 * (Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ) →
      oneThirteenthThreshold (C438Of C1_496) k ≤ (N : ℝ) →
      Init497 k N S ((S.card : ℝ) / (N : ℝ)))
    (hRowGain : ∀ k, ∀ (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (α : ℝ),
      RowGain497 k N S α (LRow k) (δR k))
    (k0 : ℕ) (hk0 : 2 ≤ k0)
    (hδR : ∀ k ≥ k0, 0 < δR k ∧ δR k ≤ 1 ∧ 0 ≤ LRow k)
    (hBudget : ∀ k ≥ k0, Budget497 k (deltaMinOf δR k) (LmaxOf LRow k)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0', ∀ k ≥ k0', Sub437Scaled435.Config C k := by
  refine ⟨C438Of C1_496, ?_, k0, fun k hk => ?_⟩
  · unfold C438Of
    have h := C1_496_pos
    linarith
  · have hk2 : 2 ≤ k := le_trans hk0 hk
    have hkpos : 0 < k := by omega
    obtain ⟨hδRpos, hδRle1, hLRow_nn⟩ := hδR k hk
    have hδmin_pos : 0 < deltaMinOf δR k := by
      unfold deltaMinOf
      exact lt_min hδRpos (lt_min
        (div_pos c496_pos496 (by positivity))
        (div_pos c496_pos496 (by exact_mod_cast hkpos)))
    have hδmin_le1 : deltaMinOf δR k ≤ 1 :=
      le_trans (min_le_left _ _) hδRle1
    have hδminR : deltaMinOf δR k ≤ δR k := min_le_left _ _
    have hδminC : deltaMinOf δR k ≤ c496 / (9216 * (k : ℝ) ^ 2) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hδminG : deltaMinOf δR k ≤ c496 / (k : ℝ) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hLmax_nn : 0 ≤ LmaxOf LRow k := le_trans hLRow_nn (le_max_left _ _)
    have hLC2 : (2 : ℝ) * (5000 * H442 k) ≤ LmaxOf LRow k := by
      refine le_trans ?_ (le_max_right _ _)
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hcast : (((2 * k : ℕ) : ℝ)) = 2 * (k : ℝ) := by push_cast; ring
      rw [hcast]
      apply mul_le_mul_of_nonneg_right _ 
        (mul_nonneg (by norm_num) (H442_pos k).le)
      linarith
    have hLG2k : (((2 * k : ℕ) : ℝ)) * (5000 * H442 k) ≤ LmaxOf LRow k :=
      le_max_right _ _
    have hLRle : LRow k ≤ LmaxOf LRow k := le_max_left _ _
    apply config438_of_gains hk2 C1_496_nonneg
    intro N _inst S hdens hthr
    set α : ℝ := (S.card : ℝ) / (N : ℝ) with hαdef
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α := by
      rw [hαdef, le_div_iff₀ hNpos]; exact hdens
    have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
      lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd (by omega))
    have hαpos : 0 < α :=
      lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num)
        (pow_pos hDdpos 4))) hαlow
    have hα1 : α ≤ 1 := by
      rw [hαdef, div_le_one hNpos]
      have h := Finset.card_le_univ S
      rw [ZMod.card N] at h
      exact_mod_cast h
    have hInit' := hInit S hdens hthr
    unfold Init497 at hInit'
    obtain ⟨s0, hs0inv, hs0loss⟩ := hInit'
    have hB1 : (1 : ℝ) ≤ 2 / α ^ 2 := by
      rw [le_div_iff₀ (pow_pos hαpos 2)]
      have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hαpos.le hα1
      linarith
    obtain ⟨p, hp16, heven, hpL⟩ := exists_p497 (k := k) (Bnd := 2 / α ^ 2) hB1
    have hStepSpec := stepSpec497_of_interfaces hkpos hαpos hα1 hp16 heven
      hpL hδminR hδminC hδminG hLRow_nn hLRle hLC2 hLG2k (hRowGain k N S α)
    obtain ⟨seq, n0, hseq0, hInvSeq, hStepSeq, hterm, -, hbound⟩ :=
      exists_terminal_seq455 (State := State497 k N) (Inv := Inv497 S α)
        (Step := fun s t => t = s ∨
          SuccRel497 (deltaMinOf δR k) (LmaxOf LRow k) s t)
        (Term := Term497 (2 / α ^ 2) p) (Φ := fun s => ∏ j, s.γ j)
        (δ := deltaMinOf δR k) hs0inv (by
          intro s hsInv
          obtain ⟨t, htInv, hstut, hsucc⟩ := hStepSpec s hsInv
          by_cases hT : Term497 (2 / α ^ 2) p s
          · exact ⟨t, Or.inl (hstut hT), htInv, fun _ => hstut hT,
              fun hn => (hn hT).elim⟩
          · exact ⟨t, Or.inr (hsucc hT), htInv, fun ht => (hT ht).elim,
              fun _ => prod_gain_of_succRel497 hsInv.γpos (hsucc hT)⟩)
        hδmin_pos hδmin_le1
        (fun s hsInv => Finset.prod_pos (fun j _ => hsInv.γpos j))
        (fun s hsInv => Finset.prod_le_one₀ (fun j _ => (hsInv.γpos j).le)
          (fun j _ => hsInv.γle1 j))
    have htInv := hInvSeq n0
    have hlossle : ∀ s, s ≤ n0 → (seq s).loss ≤ (s : ℝ) * (LmaxOf LRow k) := by
      intro s
      induction s with
      | zero =>
        intro _
        rw [hseq0, hs0loss]; simp
      | succ s ih =>
        intro hsle
        have ih' := ih (Nat.le_of_succ_le hsle)
        have hcast : (((s + 1 : ℕ)) : ℝ) * (LmaxOf LRow k) =
            (s : ℝ) * (LmaxOf LRow k) + (LmaxOf LRow k) := by
          push_cast; ring
        rw [hcast]
        rcases hStepSeq s with hst | hsuccrel
        · rw [hst]; linarith
        · obtain ⟨δ, L, -, -, hLle, hSucc⟩ := hsuccrel
          obtain ⟨j0, stepLoss, -, hstep_le, hlossEq, hrest⟩ := hSucc
          rw [hlossEq]; linarith
    have hn0le : (n0 : ℝ) ≤
        (2 / deltaMinOf δR k) * (5000 * (k : ℝ) * H442 k) :=
      le_trans hbound (mul_le_mul_of_nonneg_left
        (log_prod_inv_le497 hs0inv)
        (div_nonneg (by norm_num) hδmin_pos.le))
    have hlossT : (seq n0).loss ≤
        ((2 / deltaMinOf δR k) * (5000 * (k : ℝ) * H442 k)) *
          (LmaxOf LRow k) :=
      le_trans (hlossle n0 le_rfl)
        (mul_le_mul_of_nonneg_right hn0le hLmax_nn)
    have hVol : Vol438 C1_496 α k N (seq n0).m := by
      unfold Vol438
      have hbudget := hBudget k hk
      unfold Budget497 at hbudget
      have hexp_arg : 20000 * (H442 k) ^ 2 + (seq n0).loss ≤
          C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
        le_trans (by linarith [hlossT]) hbudget
      show (N : ℝ) * α *
          Real.exp (-(C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) ≤ _
      calc (N : ℝ) * α *
            Real.exp (-(C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7))
          ≤ (N : ℝ) * α * (Real.exp (-(20000 * (H442 k) ^ 2)) *
              Real.exp (-(seq n0).loss)) := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (Nat.cast_nonneg _) hαpos.le)
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            linarith [hexp_arg]
        _ = ((N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2))) *
              Real.exp (-(seq n0).loss) := by ring
        _ ≤ ((seq n0).m : ℝ) := htInv.vol_floor
    have hZ : 1 / (2 : ℝ) ^ k ≤ Z438 (seq n0).X' (seq n0).W (seq n0).γ :=
      term497_Z (fun i => Xne_of_inv497 htInv i) hterm
    exact ⟨(seq n0).X', (seq n0).W, (seq n0).γ, α, (seq n0).m,
      htInv.mpos, htInv.mcards, htInv.γpos, htInv.XsubS, htInv.Wdouble,
      hZ, hVol, hαlow, hα1, htInv.γα⟩

#print axioms Erdos787Analytic.Sub561Stepspec.inv497_of_succ497
#print axioms Erdos787Analytic.Sub561Stepspec.c2_succ497_of_inv497
#print axioms Erdos787Analytic.Sub561Stepspec.g2k_succ497_of_inv497
#print axioms Erdos787Analytic.Sub561Stepspec.row_succ497_weak_of_carrier
#print axioms Erdos787Analytic.Sub561Stepspec.term497_Z
#print axioms Erdos787Analytic.Sub561Stepspec.trim497
#print axioms Erdos787Analytic.Sub561Stepspec.stepSpec497_of_interfaces
#print axioms Erdos787Analytic.Sub561Stepspec.config497

end

end Erdos787Analytic.Sub561Stepspec

