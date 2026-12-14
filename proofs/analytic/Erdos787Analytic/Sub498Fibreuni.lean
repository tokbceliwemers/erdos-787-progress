import Erdos787Analytic.Sub274BogolyubovGap
import Erdos787Analytic.Sub255FibreUniform
import Erdos787Analytic.Sub233Assembly
import Erdos787Analytic.Sub209Hp1Prod

/-!
# Sub485 scratch: `FibreUniformInt255` modulo explicit GAP modelling

Scratch only: `C:\Temp\opencode\sub485_fibreuni.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub485_fibreuni.lean` (retry once). Standard axioms only.
Namespace `Erdos787Analytic.Sub498Fibreuni`.

## §0. Exact statements quoted (spec wrappers, `Iff.rfl` / direct citation)

* `FibreUniformInt255` (`Sub255FibreUniform.lean:25-31`):
```
def FibreUniformInt255 {N} [NeZero N] (Xpp : Finset ℤ) (f : ℤ → ZMod N) (K : ℝ) : Prop :=
  (Xpp.card : ℝ)^2 ≤ K * intPairCount Xpp Xpp ∧
  ∀ r, ∀ y ∈ goodPrefixes (Xpp.image f) (tau44 (tau1Canon (Xpp.image f)) K) r,
    ((Xpp.filter (fun a => f a ∈ extSet38 (Xpp.image f) r y)).card : ℝ)^2
      ≤ K * intPairCount Xpp (Xpp.filter (fun a => f a ∈ extSet38 (Xpp.image f) r y))
```
  Consumed by `countingInput_of_produced_fibreUniform` (`:119-138`) at
  `K = 8*exp(363*kf)` to give `CountingInputProd233 kf` (`Sub233Assembly:453`).
* Sub272 conditional (`Sub272SandersAudit.lean:405-420,428-439`): GAP box +
  `hEquid : ∀ A ⊆ X'', pairCount259 Box A ≤ R * intPairCount X'' A` ⇒
  `UniformInt252 X'' (2^d * R)` ⇒ `FibreUniformInt255 X'' f (2^d * R)`;
  box bound `|A|² ≤ 2^d * pairCount Box A` (`:360-386`, proved in-tree).
* Sub274 multi-piece version (`Sub274BogolyubovGap.lean:293-382`): translates
  `T`, representation `hrep`, `hEquidPiece` ⇒ `UniformInt252 X'' ((#T*2^d)*R)`,
  loss budget `lam_le_K260` (`:386-404`).

## §1–§5 What is proved here

* §1: monotonicity in the loss is proved at the `UniformInt252` level (then
  `fibreUniform_of_uniform259`), **not** at the fibre level: `goodPrefixes`
  depends on `K` through `tau44 · K`, so fibre-level mono is not formalised.
* §2: produced-tuple projections: halving, doubling of `Xp`, doubling of
  `X''` at `2*Dd kf`, and the in-tree Ruzsa covers / difference bound quoted.
* §3: the half-density Bogolyubov arithmetic `8*log(1/(1/2))/(1/2) = 16*log 2`,
  `d ≤ 11` — **conditional arithmetic only**: in-tree `δ` is `|S|/N` in
  `ZMod N` (`Sub274:53-66`, `TuranConflict:30496-30517`), not `|X''|/|Xp|`.
* §4: `GAPContain485` (named hypothesis, exact parameters) ⇒
  `FibreUniformInt255 X'' f (8*exp(363*kf))` at produced tuples ⇒
  `CountingInputProd233 kf`.  The implication is proved; `GAPContain485`
  itself (GAP construction from doubling + `hEquidPiece`) is the gap.
* §5: Sanders-shaped losses `exp(O((log Dd kf)^2))` fit the budget
  `8*exp(363*kf)` eventually (explicit `kf0 = 10^12` in the proof).
  Properness is used only for the proper cardinality formula
  (`proper_gap_card259`, quoted), never to imply `hEquidPiece`
  (sphere obstruction, Sub252 §5 / Sub277 §2).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub272SandersAudit
open Erdos787Analytic.Sub274BogolyubovGap
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation
open scoped Pointwise

namespace Erdos787Analytic.Sub498Fibreuni

/-! ## §0. Spec wrappers (exact quotes) -/

/-- **`FibreUniformInt255` quoted** (`Sub255FibreUniform:25-31`). -/
theorem fibreUniformInt255_spec485 {N : ℕ} [NeZero N] (Xpp : Finset ℤ)
    (f : ℤ → ZMod N) (K : ℝ) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f K ↔
      (Xpp.card : ℝ) ^ 2 ≤ K * Sub252MainTerm.intPairCount Xpp Xpp ∧
        ∀ r : ℕ, ∀ y ∈ goodPrefixes (Xpp.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (Xpp.image f)) K) r,
          (((Xpp.filter (fun a => f a ∈ extSet38 (Xpp.image f) r y)).card : ℝ)) ^ 2
            ≤ K * Sub252MainTerm.intPairCount Xpp
              (Xpp.filter (fun a => f a ∈ extSet38 (Xpp.image f) r y)) :=
  Iff.rfl

/-- **`UniformInt252` quoted** (`Sub252MainTerm:228-229`). -/
theorem uniformInt252_spec485 (X'' : Finset ℤ) (lam : ℝ) :
    Sub252MainTerm.UniformInt252 X'' lam ↔
      ∀ A ⊆ X'', (A.card : ℝ) ^ 2 ≤ lam * Sub252MainTerm.intPairCount X'' A :=
  Iff.rfl

/-- **Sub272 conditional quoted** (`uniform_of_gap_model259`, `:405-420`):
same-parity midpoints in `Box` + `hEquid` ⇒ `UniformInt252 X'' (2^d * R)`. -/
theorem sub272_uniform_spec485 {d : ℕ} {coord : ℤ → Fin d → ℤ}
    {Box X'' : Finset ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hBoxMid : ∀ A ⊆ X'', ∀ a ∈ A, ∀ b ∈ A,
      parityVec259 coord a = parityVec259 coord b → ∃ z ∈ Box, a + b = z + z)
    (hEquid : ∀ A ⊆ X'', pairCount259 Box A
      ≤ R * Sub252MainTerm.intPairCount X'' A) :
    Sub252MainTerm.UniformInt252 X'' ((2 ^ d : ℝ) * R) :=
  Sub272SandersAudit.uniform_of_gap_model259 hR hBoxMid hEquid

/-- **Sub272 GAP-box bound quoted** (`card_sq_le_two_pow_mul_pairCount_box259`,
`:360-386`): `|A|² ≤ 2^d * pairCount Box A` (witnesses in `Box`, not `X''`). -/
theorem sub272_box_bound_spec485 {d : ℕ} {coord : ℤ → Fin d → ℤ}
    {Box A : Finset ℤ}
    (hBoxMid : ∀ a ∈ A, ∀ b ∈ A,
      parityVec259 coord a = parityVec259 coord b → ∃ z ∈ Box, a + b = z + z) :
    (A.card : ℝ) ^ 2 ≤ (2 ^ d : ℝ) * pairCount259 Box A :=
  Sub272SandersAudit.card_sq_le_two_pow_mul_pairCount_box259 hBoxMid

/-- **Sub272 fibre conditional quoted** (`fibreUniform_of_gap_model259`,
`:428-439`): genuine GAP coordinates + `hEquid` ⇒
`FibreUniformInt255 X'' f (2^d * R)`. -/
theorem sub272_fibre_spec485 {N : ℕ} [NeZero N] {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ}
    {X'' : Finset ℤ} {f : ℤ → ZMod N} {R : ℝ} (hR : 0 ≤ R)
    (hcoord : ∀ a ∈ X'', coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ gapEval259 step (coord a) = a)
    (hEquid : ∀ A ⊆ X'',
      pairCount259 (gapBox259 step lo hi) A
        ≤ R * Sub252MainTerm.intPairCount X'' A) :
    Sub255FibreUniform.FibreUniformInt255 X'' f ((2 ^ d : ℝ) * R) :=
  Sub272SandersAudit.fibreUniform_of_gap_model259 hR hcoord hEquid

/-- **Proper GAP cardinality quoted** (`proper_gap_card259`, Sub272 `:273-281`):
properness ⇒ `|Box| = ∏ i, (hi i + 1 - lo i).toNat`.  Used for density/size
statements only; it does not imply `hEquid` (see §4 gap list). -/
theorem proper_gap_card_spec485 {d : ℕ} {step lo hi : Fin d → ℤ}
    (hinj : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i))) :
    (gapBox259 step lo hi).card = ∏ i, (hi i + 1 - lo i).toNat :=
  Sub272SandersAudit.proper_gap_card259 hinj

/-- **Sub274 Bohr-cover bound quoted** (`exists_bohr_cover260`, `:53-66`):
the dimension bound is `#D ≤ 8 * log (1/δ) / δ` with
`δ = |S|/N` for `S ⊆ ZMod N` (hypothesis `hdelta_eq`) — **not** the density
of `X''` in `Xp`.  This is the `δ`-mismatch recorded in §3. -/
theorem exists_bohr_cover260_spec485 {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {S : Finset (ZMod N)} (hS : S.Nonempty) {M : ℝ} (hM : 1 ≤ M)
    (hdouble : ((S + S).card : ℝ) ≤ M * (S.card : ℝ))
    {delta : ℝ} (hdelta_eq : delta = (S.card : ℝ) / (N : ℝ))
    (hdelta : 1 / (17 * M ^ 4) ≤ delta) :
    ∃ (D : Finset (AddChar (ZMod N) ℂ)) (T : Finset (ZMod N)),
      T ⊆ S ∧
      (∀ s ∈ S, ∃ t ∈ T, ∃ b ∈ bohrSet D (2 * (1 / (2 * ((D.card : ℝ) + 1)))), s = t + b) ∧
      (D.card : ℝ) ≤ 8 * Real.log (1 / delta) / delta ∧
      bohrSet D (1 / (2 * ((D.card : ℝ) + 1))) ⊆ 2 • S - 2 • S ∧
      (T.card : ℝ) * ((bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))).card : ℝ)
        ≤ M ^ 5 * (S.card : ℝ) ∧
      (((1 / (2 * ((D.card : ℝ) + 1))) / 10) ^ D.card) * (N : ℝ)
        ≤ ((bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))).card : ℝ) :=
  Sub274BogolyubovGap.exists_bohr_cover260 hN2 hS hM hdouble hdelta_eq hdelta

/-! ## §1. Loss monotonicity at the `UniformInt252` level -/

theorem intPairCount_nonneg485 (X A : Finset ℤ) :
    0 ≤ Sub252MainTerm.intPairCount X A := by
  unfold Sub252MainTerm.intPairCount
  positivity

/-- Enlarging the loss preserves `UniformInt252` (all subsets, no
`goodPrefixes` dependence). -/
theorem uniformInt_mono485 {X'' : Finset ℤ} {lam K : ℝ} (hlamK : lam ≤ K)
    (hU : Sub252MainTerm.UniformInt252 X'' lam) :
    Sub252MainTerm.UniformInt252 X'' K := by
  intro A hA
  exact le_trans (hU A hA)
    (mul_le_mul_of_nonneg_right hlamK (intPairCount_nonneg485 X'' A))

/-- `UniformInt252 X'' lam` with `lam ≤ K` ⇒
`FibreUniformInt255 X'' f K` (via Sub272 `fibreUniform_of_uniform259` at
loss `K`).  This is the correct route to the budget loss `K`: fibre-level
monotonicity is not asserted, since the good-prefix family in
`FibreUniformInt255 · · K` depends on `K` (`tau44 · K`). -/
theorem fibreUniform_of_uniform_le485 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N} {lam K : ℝ} (hlamK : lam ≤ K)
    (hU : Sub252MainTerm.UniformInt252 X'' lam) :
    Sub255FibreUniform.FibreUniformInt255 X'' f K :=
  Sub272SandersAudit.fibreUniform_of_uniform259 (uniformInt_mono485 hlamK hU)

/-! ## §2. Produced tuples: halving, doubling, Ruzsa covering -/

/-- Halving at a produced tuple (`ProducedTuple209` field `hhalf`,
`Sub209Hp1Prod:612`): `|Xp|/2 ≤ |X''|`, i.e. `X''` has density `≥ 1/2` in `Xp`. -/
theorem half_of_produced485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f) :
    (Xp.card : ℝ) / 2 ≤ (Xpp.card : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hhalf, _, _, _, _, _⟩ := hprod
  exact hhalf

/-- Doubling of `Xp` at a produced tuple (field `hdouble`,
`Sub209Hp1Prod:605`): `|Xp+Xp| ≤ Dd kf * |Xp|`. -/
theorem doubling_Xp_of_produced485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f) :
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) := by
  obtain ⟨_, _, _, _, _, hdouble, _, _, _, _, _, _, _, _, _, _⟩ := hprod
  exact hdouble

/-- Doubling of `X''` at a produced tuple, coefficient `2 * Dd kf`
(proof pattern `Sub209Hp1Prod:716-727`): `X''+X'' ⊆ Xp+Xp` and `|Xp| ≤ 2|X''|`. -/
theorem doubling_Xpp_of_produced485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f) :
    ((Xpp + Xpp).card : ℝ) ≤ (2 * Sub69MdblBound.Dd kf) * (Xpp.card : ℝ) := by
  obtain ⟨_, _, _, _, _, hdouble, _, _, _, hsubXp, hhalf, _, _, _, _, _⟩ := hprod
  have hsub : Xpp + Xpp ⊆ Xp + Xp := Finset.add_subset_add hsubXp hsubXp
  have hcardle : ((Xpp + Xpp).card : ℝ) ≤ ((Xp + Xp).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hXp_le : (Xp.card : ℝ) ≤ 2 * (Xpp.card : ℝ) := by linarith [hhalf]
  calc ((Xpp + Xpp).card : ℝ) ≤ ((Xp + Xp).card : ℝ) := hcardle
    _ ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) := hdouble
    _ ≤ Sub69MdblBound.Dd kf * (2 * (Xpp.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hXp_le (Sub69MdblBound.Dd_nonneg kf)
    _ = (2 * Sub69MdblBound.Dd kf) * (Xpp.card : ℝ) := by ring

/-- **Ruzsa cover of `Xp` quoted and applied** (`exists_cover_of_doubling_int259`,
Sub272 `:77-92`): if `|Xp+Xp| ≤ Dd·|Xp|` then `∃ T ⊆ Xp`,
`Xp ⊆ T + (Xp - Xp)`, `#T ≤ Dd`, pointwise form.  At a produced tuple
`Dd := Dd kf`.  This is a cover by translates of the **difference set**,
not GAP coordinates — see gap list G1. -/
theorem exists_cover_Xp485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f) :
    ∃ T ⊆ Xp, Xp ⊆ T + (Xp - Xp) ∧ (T.card : ℝ) ≤ Sub69MdblBound.Dd kf
      ∧ ∀ a ∈ Xp, ∃ t ∈ T, ∃ e ∈ Xp - Xp, a = t + e := by
  have hdoubleXp := doubling_Xp_of_produced485 hprod
  obtain ⟨_, _, _, _, _, _, _, hXpne, _, _, _, _, _, _, _, _⟩ := hprod
  exact Sub272SandersAudit.exists_cover_of_doubling_int259 hXpne hdoubleXp

/-- Ruzsa cover of `X''` at a produced tuple, coefficient `2 * Dd kf`
(`#T ≤ 2 * Dd kf`, translates of `X'' - X''`). -/
theorem exists_cover_Xpp485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f) :
    ∃ T ⊆ Xpp, Xpp ⊆ T + (Xpp - Xpp) ∧ (T.card : ℝ) ≤ 2 * Sub69MdblBound.Dd kf
      ∧ ∀ a ∈ Xpp, ∃ t ∈ T, ∃ e ∈ Xpp - Xpp, a = t + e := by
  have hhalf := half_of_produced485 hprod
  have hdoubleXpp := doubling_Xpp_of_produced485 hprod
  obtain ⟨_, _, _, _, _, _, _, hXpne, _, _, _, _, _, _, _, _⟩ := hprod
  have hXppne : Xpp.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (Xpp.card : ℝ) := by linarith [hhalf, hXpposR]
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  exact Sub272SandersAudit.exists_cover_of_doubling_int259 hXppne hdoubleXpp

/-- **Difference-set bound quoted** (`card_sub_self_le_of_doubling_int259`,
Sub272 `:98-121`): `|Xp - Xp| ≤ (Dd kf)^2 * |Xp|` at a produced tuple. -/
theorem card_sub_self_Xp485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f) :
    ((Xp - Xp).card : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 2 * (Xp.card : ℝ) := by
  have hdoubleXp := doubling_Xp_of_produced485 hprod
  obtain ⟨_, _, _, _, _, _, _, hXpne, _, _, _, _, _, _, _, _⟩ := hprod
  exact Sub272SandersAudit.card_sub_self_le_of_doubling_int259 hXpne hdoubleXp

/-! ## §3. Half-density Bogolyubov arithmetic (conditional; `δ` mismatch noted) -/

/-- Arithmetic at `δ = 1/2`: `8 * log (1/(1/2)) / (1/2) = 16 * log 2`. -/
theorem bogolyubov_bound_at_half485 :
    8 * Real.log (1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 16 * Real.log 2 := by
  have h : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rw [h]
  ring

/-- **Conditional integer consequence**: *if* a dimension bound of the shape
`d ≤ 8*log(1/δ)/δ` held with `δ = 1/2` (the density of `X''` in `Xp`), then
`d ≤ 11`, since `16 * log 2 < 11.1`.  **Caveat (gap G3):** the in-tree bound
of this shape (`exists_bohr_cover260_spec485` above,
`freiman_containment_unconditional_ratio`, `TuranConflict:30496-30517`) has
`δ = |S|/N` for `S ⊆ ZMod N`; at a produced tuple `|S|/N` is tiny
(`≥ 1/(17*(Dd kf)^4)` scale, `Sub274:117-141` `dim_le_of_density260` gives
`#D ≤ 8*(17*M^4)*log(17*M^4)`), so this lemma is *not* applied to discharges
`GAPContain485` below.  It records only the arithmetic the assignment asked
to check. -/
theorem dim_nat_le_eleven485 {d : ℕ}
    (hD : (d : ℝ) ≤ 8 * Real.log (1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) : d ≤ 11 := by
  rw [bogolyubov_bound_at_half485] at hD
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  by_contra hcon
  push Not at hcon
  have hd12 : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcon
  linarith

/-! ## §4. `GAPContain485`: explicit GAP-modelling hypothesis ⇒ FibreUniform at `K`

Exact parameters.  `GAPContain485 (kf) (Xp) (Xpp)` asserts the existence of:
* dimension `d`, translate centres `T` (the `Sub274` multi-piece form; the
  single-translate case is `T = {t0}`), steps `lo hi`, a choice function
  `pieceOf` and GAP coordinates `coord`;
* properness: `gapEval259 step` injective on the coordinate box
  (used only for `proper_gap_card259`-type cardinality);
* containment of `Xp`: every `a ∈ Xp` lies in some translate `t + Box`,
  `t ∈ T` (the "`Xp ⊆ translate of GAP`" clause, in union-of-translates form);
* representation of `Xpp`: `a = pieceOf a + gapEval259 step (coord a)` with
  `coord a` in the box;
* halving density `|Xp|/2 ≤ |Xpp|` (already a produced-tuple field, kept
  here so the hypothesis is self-contained);
* the equidistribution transfer `hEquidPiece` in exactly Sub274's form
  (`Sub274:301-305`), with loss factor `R`;
* budget bounds `#T ≤ exp ET`, `R ≤ exp ER` and the log-budget inequality
  `d*log 2 + ET + ER ≤ 363*kf + log 8` (sufficient, via `lam_le_K260`, for
  `(2^d * R)`-with-`#T` loss `≤ 8*exp(363*kf)`).

Not asserted (and not implied by the fields above): that `|Box| ≤ R*|Xpp|`
density/properness alone yields `hEquidPiece` (false in general: sphere
counterexamples Sub252 §5, Sub277 §2), or that the Ruzsa cover of §2 yields
GAP coordinates (gap G1 in the report). -/

def GAPContain485 {kf : ℕ} {Xp Xpp : Finset ℤ} : Prop :=
  ∃ (d : ℕ) (T : Finset ℤ) (step lo hi : Fin d → ℤ) (pieceOf : ℤ → ℤ)
      (coord : ℤ → Fin d → ℤ) (R ET ER : ℝ),
    0 ≤ R ∧
    Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)) ∧
    (∀ a ∈ Xp, ∃ t ∈ T, ∃ v ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)),
      a = t + gapEval259 step v) ∧
    (∀ a ∈ Xpp, pieceOf a ∈ T
      ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = pieceOf a + gapEval259 step (coord a)) ∧
    (Xp.card : ℝ) / 2 ≤ (Xpp.card : ℝ) ∧
    (∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ T, ∀ p : Fin d → ℤ,
      pairCount259 (translateBox260 t (gapBox259 step lo hi))
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
        ≤ R * pairCount259 Xpp
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) ∧
    (T.card : ℝ) ≤ Real.exp ET ∧ R ≤ Real.exp ER ∧
    (d : ℝ) * Real.log 2 + ET + ER ≤ 363 * (kf : ℝ) + Real.log 8

/-- **Main conditional (single tuple)**: `GAPContain485` ⇒
`FibreUniformInt255 Xpp f (8*exp(363*kf))`.  Proof: Sub274
`uniform_of_bohr_cover260` gives `UniformInt252` at loss `(#T * 2^d) * R`;
`lam_le_K260` bounds that loss by `K = 8*exp(363*kf)`; §1 monotonicity
(at the `UniformInt252` level) and Sub272 `fibreUniform_of_uniform259`
conclude. -/
theorem fibreUniformK_of_gapContain485 {kf N : ℕ} [NeZero N]
    {Xp Xpp : Finset ℤ} {f : ℤ → ZMod N}
    (hG : GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp)) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨d, T, step, lo, hi, pieceOf, coord, R, ET, ER, hR, hProper, _hXpCov,
    hrep, _hhalf, hEquidPiece, hTbound, hRbound, hlog⟩ := hG
  have hUniform : Sub252MainTerm.UniformInt252 Xpp
      (((T.card : ℝ) * (2 ^ d : ℝ)) * R) :=
    Sub274BogolyubovGap.uniform_of_bohr_cover260 hR hProper hrep hEquidPiece
  have hlamK : (((T.card : ℝ) * (2 ^ d : ℝ)) * R)
      ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
    Sub274BogolyubovGap.lam_le_K260 (Nat.cast_nonneg _) hR hTbound hRbound hlog
  exact fibreUniform_of_uniform_le485 hlamK hUniform

/-- **Single-GAP (Sub272 shape) corollary**: genuine untranslated GAP
coordinates for `Xpp` + `hEquid` (all subsets) + direct loss bound
`2^d * R ≤ K` ⇒ `FibreUniformInt255 Xpp f K`.  The box-midpoint hypothesis
of Sub272 is supplied by `gap_midpoint_mem_box259`. -/
theorem fibreUniformK_of_singleGAP485 {N : ℕ} [NeZero N] {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ}
    {Xpp : Finset ℤ} {f : ℤ → ZMod N} {R K : ℝ} (hR : 0 ≤ R)
    (hcoord : ∀ a ∈ Xpp, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ gapEval259 step (coord a) = a)
    (hEquid : ∀ A ⊆ Xpp,
      pairCount259 (gapBox259 step lo hi) A
        ≤ R * Sub252MainTerm.intPairCount Xpp A)
    (hbudget : (2 ^ d : ℝ) * R ≤ K) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f K := by
  have hUniform : Sub252MainTerm.UniformInt252 Xpp ((2 ^ d : ℝ) * R) :=
    Sub272SandersAudit.uniform_of_gap_model259 hR
      (fun _A hA _a ha _b hb hpar =>
        gap_midpoint_mem_box259 (fun x hx => hcoord x (hA hx)) ha hb hpar)
      hEquid
  exact fibreUniform_of_uniform_le485 hbudget hUniform

/-- **At produced tuples**: produced tuple + `GAPContain485` ⇒
`FibreUniformInt255 Xpp f (8*exp(363*kf))` (the produced hypothesis is in
fact only needed to fix the ambient data; the halving field of
`GAPContain485` matches `half_of_produced485`). -/
theorem fibreUniformK_of_produced_gapContain485 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (_hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d f)
    (hG : GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp)) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f (8 * Real.exp (363 * (kf : ℝ))) :=
  fibreUniformK_of_gapContain485 hG

/-- **Capstone**: if `GAPContain485` holds at every produced tuple (at
scale `kf`), then `CountingInputProd233 kf` (via in-tree
`countingInput_of_produced_fibreUniform`, `Sub255:119-138`, at
`K = 8*exp(363*kf)`).  Downstream `WeightedAt` consumption is Sub262's
assembly, not reproved here. -/
theorem countingInputProd233_of_gapContain485 (kf : ℕ)
    (hGAP : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d f →
        GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp)) :
    Sub233Assembly.CountingInputProd233 kf :=
  Sub255FibreUniform.countingInput_of_produced_fibreUniform kf
    (fun hprod => fibreUniformK_of_produced_gapContain485 hprod (hGAP hprod))

/-! ## §5. Sanders-shaped loss fits the budget `K = 8*exp(363*kf)` eventually

Abstract form: dimension `d ≤ (log Dd kf)^2`, centre count `#T ≤ (Dd kf)^10`,
equidistribution loss `R ≤ exp((log Dd kf)^2)` ⇒ loss `(#T*2^d)*R ≤ K` for
`kf ≥ 10^12`.  Uses `log (Dd kf) ≤ 250*log kf + 700` (`log_Dd_le252`,
Sub252) and `log kf ≤ √kf/250` eventually (two square-root steps). -/

/-- `log x ≤ 2√x` for `x ≥ 0` (`Real.log_le_rpow_div` at `ε = 1/2`). -/
theorem log_le_two_sqrt485 {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div (x := x) (ε := (1 / 2 : ℝ)) hx (by norm_num)
  rw [← Real.sqrt_eq_rpow x] at h
  linarith [h]

/-- `log kf ≤ √kf / 250` for `kf ≥ 10^12`: `log kf = 2 log √kf ≤ 4√√kf` and
`√√kf ≤ √kf/1000` once `√kf ≥ 10^6`. -/
theorem log_le_sqrt_div485 {kf : ℕ} (hkf : 10 ^ 12 ≤ kf) :
    Real.log (kf : ℝ) ≤ Real.sqrt (kf : ℝ) / 250 := by
  have hkfR : (1000000000000 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hkpos : (0 : ℝ) < (kf : ℝ) := by linarith
  have hsqrt106 : (1000000 : ℝ) ≤ Real.sqrt (kf : ℝ) := by
    have h1 : Real.sqrt (1000000000000 : ℝ) = 1000000 := by
      rw [show (1000000000000 : ℝ) = (1000000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt (1000000000000 : ℝ) ≤ Real.sqrt (kf : ℝ) :=
      Real.sqrt_le_sqrt hkfR
    rw [← h1]
    exact h2
  have htpos : (0 : ℝ) ≤ Real.sqrt (kf : ℝ) := Real.sqrt_nonneg _
  -- `√√kf ≤ √kf / 1000`
  have hss : Real.sqrt (Real.sqrt (kf : ℝ)) ≤ Real.sqrt (kf : ℝ) / 1000 := by
    by_contra hcon
    push Not at hcon
    set s := Real.sqrt (Real.sqrt (kf : ℝ)) with hsdef
    set t := Real.sqrt (kf : ℝ) with htdef
    have hst : s * s = t := by
      rw [hsdef]
      exact Real.mul_self_sqrt htpos
    have hspos : 0 < s := by
      rw [hsdef]
      apply Real.sqrt_pos.mpr
      linarith [hsqrt106]
    have hmul : (t / 1000) * (t / 1000) < s * s := by
      have hsumpos : (0 : ℝ) < s + t / 1000 := by linarith [hspos, htpos]
      have hprod := mul_pos (sub_pos.mpr hcon) hsumpos
      nlinarith [hprod]
    rw [hst] at hmul
    have ht2 : t * t = (kf : ℝ) := by
      rw [htdef]
      exact Real.mul_self_sqrt hkpos.le
    nlinarith [hmul, ht2, hsqrt106, htpos]
  have hlogsqrt : Real.log (Real.sqrt (kf : ℝ)) ≤ 2 * Real.sqrt (Real.sqrt (kf : ℝ)) :=
    log_le_two_sqrt485 htpos
  have hlogkf : Real.log (kf : ℝ) = 2 * Real.log (Real.sqrt (kf : ℝ)) := by
    rw [Real.log_sqrt hkpos.le]
    ring
  linarith [hlogsqrt, hss, hlogkf]

/-- **Sanders-shaped budget**: there is `kf0` (here `10^12` works) such that
for `kf ≥ kf0`, parameters with `d ≤ (log Dd kf)^2`, `#T ≤ (Dd kf)^10`,
`R ≤ exp((log Dd kf)^2)` have loss `(#T * 2^d) * R ≤ 8*exp(363*kf)`.
This shows the log-budget field of `GAPContain485` is satisfiable in shape
by a Sanders-type modelling theorem with `exp(O((log Dd)^2))` loss; it does
not supply the modelling theorem itself (gaps G1–G2). -/
theorem exists_kf0_sanders_budget485 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → ∀ {d : ℕ} {Tc R : ℝ},
      0 ≤ Tc → 0 ≤ R →
      (d : ℝ) ≤ (Real.log (Sub69MdblBound.Dd kf)) ^ 2 →
      Tc ≤ (Sub69MdblBound.Dd kf) ^ 10 →
      R ≤ Real.exp ((Real.log (Sub69MdblBound.Dd kf)) ^ 2) →
      (Tc * (2 ^ d : ℝ)) * R ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
  refine ⟨10 ^ 12, fun kf hkf d Tc R hTc hR hd hT hRle => ?_⟩
  have hk2 : 2 ≤ kf := by
    have : (2 : ℕ) ≤ 10 ^ 12 := by norm_num
    omega
  have hk1 : 1 ≤ kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := lt_of_lt_of_le zero_lt_one hDd1
  have hlogDd_nn : 0 ≤ Real.log (Sub69MdblBound.Dd kf) := Real.log_nonneg hDd1
  have hlogDd_le : Real.log (Sub69MdblBound.Dd kf) ≤ 250 * Real.log (kf : ℝ) + 700 :=
    Sub252MainTerm.log_Dd_le252 hk2
  have hlogkf : Real.log (kf : ℝ) ≤ Real.sqrt (kf : ℝ) / 250 := log_le_sqrt_div485 hkf
  have hsqrt_ge : (1400 : ℝ) ≤ Real.sqrt (kf : ℝ) := by
    have hkfR : (1000000000000 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
    have h1 : Real.sqrt (1960000 : ℝ) ≤ Real.sqrt (kf : ℝ) := by
      apply Real.sqrt_le_sqrt
      linarith [hkfR]
    have h2 : Real.sqrt (1960000 : ℝ) = 1400 := by
      rw [show (1960000 : ℝ) = (1400 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith [h1, h2.le]
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (kf : ℝ) := Real.sqrt_nonneg _
  have hkfR1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk1
  have hsq_eq : Real.sqrt (kf : ℝ) * Real.sqrt (kf : ℝ) = (kf : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  -- `log Dd ≤ 2√kf` (from `log Dd ≤ 250 log kf + 700 ≤ √kf + 700`)
  have hlogDd_sqrt : Real.log (Sub69MdblBound.Dd kf) ≤ 2 * Real.sqrt (kf : ℝ) := by
    have h1 : 250 * Real.log (kf : ℝ) + 700 ≤ Real.sqrt (kf : ℝ) + 700 := by
      linarith [hlogkf]
    have h2 : Real.sqrt (kf : ℝ) + 700 ≤ 2 * Real.sqrt (kf : ℝ) := by
      linarith [hsqrt_ge]
    linarith [hlogDd_le, h1, h2]
  -- `#T ≤ exp (10 * log Dd)`
  have hTexp : Tc ≤ Real.exp (10 * Real.log (Sub69MdblBound.Dd kf)) := by
    have heq : Real.exp (10 * Real.log (Sub69MdblBound.Dd kf))
        = (Sub69MdblBound.Dd kf) ^ 10 := by
      have h10 : (10 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
      rw [h10, Real.exp_nat_mul, Real.exp_log hDdpos]
    rw [heq]
    exact hT
  have hlogbudget : (d : ℝ) * Real.log 2 + 10 * Real.log (Sub69MdblBound.Dd kf)
      + (Real.log (Sub69MdblBound.Dd kf)) ^ 2
      ≤ 363 * (kf : ℝ) + Real.log 8 := by
    have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    have hterm_d : (d : ℝ) * Real.log 2 ≤ 4 * (kf : ℝ) := by
      have h1 : (d : ℝ) * Real.log 2 ≤ (Real.log (Sub69MdblBound.Dd kf)) ^ 2 * 1 :=
        mul_le_mul hd hlog2le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (sq_nonneg _)
      have h2 : (Real.log (Sub69MdblBound.Dd kf)) ^ 2 ≤ 4 * (kf : ℝ) := by
        have hsq := pow_le_pow_left₀ hlogDd_nn hlogDd_sqrt 2
        have hsqeq : (2 * Real.sqrt (kf : ℝ)) ^ 2 = 4 * (kf : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        rw [hsqeq] at hsq
        exact hsq
      linarith [h1, h2]
    have hterm_T : 10 * Real.log (Sub69MdblBound.Dd kf) ≤ 20 * (kf : ℝ) := by
      have hsqrt_le_kf : Real.sqrt (kf : ℝ) ≤ (kf : ℝ) := by
        have h := Real.sqrt_le_sqrt (show (kf : ℝ) ≤ (kf : ℝ) ^ 2 by
          nlinarith [hkfR1])
        have heq : Real.sqrt ((kf : ℝ) ^ 2) = (kf : ℝ) :=
          Real.sqrt_sq (by positivity)
        rwa [heq] at h
      linarith [hlogDd_sqrt, hsqrt_le_kf]
    have hterm_R : (Real.log (Sub69MdblBound.Dd kf)) ^ 2 ≤ 4 * (kf : ℝ) := by
      have hsq := pow_le_pow_left₀ hlogDd_nn hlogDd_sqrt 2
      have hsqeq : (2 * Real.sqrt (kf : ℝ)) ^ 2 = 4 * (kf : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rwa [hsqeq] at hsq
    have hlog8nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    linarith [hterm_d, hterm_T, hterm_R, hlog8nn]
  exact Sub274BogolyubovGap.lam_le_K260 hTc hR hTexp hRle hlogbudget

end Erdos787Analytic.Sub498Fibreuni

#print axioms Erdos787Analytic.Sub498Fibreuni.fibreUniformInt255_spec485
#print axioms Erdos787Analytic.Sub498Fibreuni.sub272_uniform_spec485
#print axioms Erdos787Analytic.Sub498Fibreuni.sub272_box_bound_spec485
#print axioms Erdos787Analytic.Sub498Fibreuni.exists_bohr_cover260_spec485
#print axioms Erdos787Analytic.Sub498Fibreuni.uniformInt_mono485
#print axioms Erdos787Analytic.Sub498Fibreuni.doubling_Xpp_of_produced485
#print axioms Erdos787Analytic.Sub498Fibreuni.exists_cover_Xp485
#print axioms Erdos787Analytic.Sub498Fibreuni.exists_cover_Xpp485
#print axioms Erdos787Analytic.Sub498Fibreuni.dim_nat_le_eleven485
#print axioms Erdos787Analytic.Sub498Fibreuni.fibreUniformK_of_gapContain485
#print axioms Erdos787Analytic.Sub498Fibreuni.fibreUniformK_of_singleGAP485
#print axioms Erdos787Analytic.Sub498Fibreuni.countingInputProd233_of_gapContain485
#print axioms Erdos787Analytic.Sub498Fibreuni.exists_kf0_sanders_budget485
