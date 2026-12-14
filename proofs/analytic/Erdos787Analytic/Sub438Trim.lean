import Erdos787Analytic.Sub436Prefix435
import Erdos787Analytic.Sub310FibreLemma2
import Erdos787Analytic.Sub334IiivFix
import Erdos787Analytic.BernsteinChang
import Erdos787Analytic.BohrSets

/-!
# Sub438 — reverse trimming (pure counting) + Cor 3.5 audit

Scratch only: `C:\Temp\opencode\sub438_trim.lean`.
Namespace `Erdos787Analytic.Sub438Trim`.

## §1. `trim438`: reverse trimming, pure counting

Setup (handoff §3A): frozen targets `Xp j ⊆ X j` are **given** (in the
application they are frozen before index `i` is processed; see the
freeze-order note below), kernels `F i j : X i → X j → ℝ`, threshold
`1 - 1/d`, discard budget `η > 0`.  For each `i` the kept part is

  `kept438 i = {x ∈ X i | ∀ j > i, rowMean438 i j x ≥ 1 - 1/d}`,

row means taken over the frozen target `Xp j`.  `trim438` proves, for
every `i`, the dichotomy

* either `|kept438 i| ≥ (1 - η) |X i|`, or
* there is a **bad carrier** `T i ⊆ X i` and a target `j > i` with
  `|T i| ≥ (η/k) |X i|` and double average
  `(1/(|T i| |Xp j|)) ∑_{x∈T i} ∑_{y∈Xp j} F i j x y ≤ 1 - 1/d`
  (each carrier row individually has row mean `< 1 - 1/d`).

Proof: per index `i` (no induction is needed once `Xp` is given):
if the kept mass is `< (1-η)|X i|` then the discarded set
`univ \ kept438 i`, which is the union over `j > i` of the bad-row
sets `bad438 i j`, has card `> η |X i|`; by `Finset.card_biUnion_le`
and pigeonhole over at most `k` targets, some `j > i` has
`|bad438 i j| ≥ (η/k) |X i|`; the double average over
`bad438 i j × Xp j` is the average of row means `< 1 - 1/d`, hence
`≤ 1 - 1/d`.  Nonnegativity/boundedness of `F` are *not* used.

Freeze order: the statement takes `Xp` as given, so the counting
needs no reverse induction.  The reverse order (freeze `X'_j` before
handling `i < j`) is essential only downstream, when `Xp` itself is
produced by trimming: the row means above must be against the final
frozen targets, and the gain transfer to the untrimmed endpoint
density needs the trim loss `η = 1/(10000 d) ≪ 1/d` (handoff §3A).
That transfer is not part of the counting lemma.

`trim438_spec438` is the specialization `η = 1/(10000 d)`.

## §2. Cor 3.5 audit: what the in-tree transfer does and does not give

In-tree facts used (exact statements read in source):

* `Sub334IiivFix.dens_gain_of_iiiV272`: for `γ : Fin k → AddChar G ℂ`,
  `Γ = univ.image γ`, `0 < ρ ≤ 2` regular, `X ⊆ Bohr(Γ,ρ)` nonempty,
  the **link** `∃ x0, X = (S ∩ (x0 + Bohr(Γ,ρ))) - x0`, an **active**
  `χ` (`∃ y ∈ coordKer γ, χ y ≠ 1`) and `0 < τ0 ≤ 1/4` with
  `τ0 ≤ ‖relCoeff264 X χ‖`, at every regular
  `ρ' ∈ [floor265 Γ ρ τ0 X, 2 * floor265 Γ ρ τ0 X]` there is a centre
  `x'` with `β (1 + τ0^2/2) ≤ dens127 S (Bohr(insert χ Γ, ρ')) x'`,
  `β = |X|/|Bohr(Γ,ρ)|`.  Here `τ0` is a **Fourier-coefficient lower
  bound**, not a carrier density.  `floor265` is explicit:
  `(ρ * (1/2) * τ0^2) / (1000000 * |Γ|^2 * (1 + T))`,
  `T = 2 log (2|Bohr(Γ,ρ)|/|X|) + 2 log 2` (`floor265_eq438` below is
  `rfl`).  Rank increases by exactly one character (`insert χ Γ`).
* `Sub334IiivFix.iiiV270_proved_c0`: the (iii-V) weighted bound at
  `c₀ = τ0²/2` (superseding Sub325's conditional form modulo
  (iii-W270)); third conjunct derives `β ≤ 1/(1+τ0²/2)`.
* `Sub310FibreLemma2.RelTransfer267` (proved, `relTransfer267_proved`):
  the same conclusion packaged with the `Q`-clause
  `c₁ ≤ (|X|/|S|) τ0²/2`, but with (i) activity, (ii) link,
  (iii-Q), (iii-V) as hypotheses inside the `∀`.
* `BernsteinChang.sum_norm_sq_fourierCoeff_le_two_mul_log` /
  `card_mul_sq_le_two_mul_log_of_dissociated`: Chang spectrum-size
  control for dissociated sets in the large spectrum.
* `RelativeChang.card_mul_sq_le_relative`: relative form with the
  ambient-strength error `|Γ| log (10/ρ)` (Schoen–Sisask's removal
  of the error term is explicitly not proved there).
* `BohrSets.sum_norm_mul_norm_fourier_le` (Beker A.5 eq. (19)):
  `∑_χ ‖μ̂_{A₁}χ‖ ‖μ̂_{A₂}χ‖ ≤ |G| / √(|A₁||A₂|)`.

Grep audit (`corollary|Cor|discrepancy|correlation` in
BernsteinChang.lean, BohrSets.lean, RelativeChang.lean): no
Corollary-3.5-shaped statement, no discrepancy/correlation
hypothesis, no either-endpoint dichotomy in tree.  The in-tree
machinery proves spectrum *size* bounds given large coefficients,
and the density finish given an active large coefficient; it does
not prove that a negative correlation discrepancy between a carrier
`T` and endpoints `W, X'` produces a large active coefficient for
one endpoint.  That extraction is Beker Prop. 3.4 / Cor. 3.5
content, and identifying Sub334's `τ0` with the carrier relative
density `η/k` (as in the assignment's first estimate) is therefore
unjustified: carrier density enters only inside the missing
extraction step.  (`c0_carrier438` records the arithmetic that
identification *would* give; `eps_delta438` records the arithmetic
under the isolated gap bound below.)

The gap is isolated verbatim as `Cor438 ε δc`: carrier relative
density `δc ≤ |T|/|C|`, endpoint densities `≥ α`, normalised
discrepancy `(1/(|T||X'|)) ∑_{x∈T,y∈X'} 1_W(x+y)/γ_W ≤ 1 - ε`
(`γ_W = |W|/|Bohr(Γ,ρ)|`) imply an endpoint `E ∈ {W, X'}` carrying
an active `χ` with `0 < τE ≤ 1/4`, `τE ≤ ‖relCoeff264 E χ‖` and
`ε * δc ≤ τE^2`.  The quantitative bound `ε * δc ≤ τE^2` is the
finishing-compatible form needed by Sub334; it is **not** in-tree
and is **not** verified here against Beker's Prop. 3.4 constants
(handoff §4 exponents are budget targets, "not a certificate").

`gain438` (modulo `Cor438`): `Cor438` supplies `(E, χ, τE)`; the
density finish is then in-tree Sub334 applied with `S := E`,
`X := E`, `x0 := 0` (`link_self438`), giving at a regular floor
radius `ρ'` a centre with
`(|E|/|Bohr(Γ,ρ)|) (1 + τE^2/2) ≤ dens127 E (Bohr(insert χ Γ)ρ') x'`,
hence the weaker quantitative form with factor `(1 + εδc/2)`, rank
`≤ |Γ| + 1`.  `inTree_gain438` is the unconditional single-set
Sanders form (given `χ, τ0` directly).  `steps438` wraps Sub296
`exists_rel_dom_le264`: at gain factor `(1 + c0)` per step,
domination or termination within `log (4/β₀)/log (1+c0) + 1` steps.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub334IiivFix

namespace Erdos787Analytic.Sub438Trim

set_option maxHeartbeats 800000

/-! ## §1. Reverse trimming: pure counting -/

section Trim438

variable {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- Row mean of `F i j x ·` over a frozen target finset `Xp j`. -/
noncomputable def rowMean438 (F : ∀ i j, X i → X j → ℝ) (Xp : ∀ j, Finset (X j))
    (i j : Fin k) (x : X i) : ℝ :=
  (∑ y ∈ Xp j, F i j x y) / ((Xp j).card : ℝ)

/-- Kept rows at `i`: every row mean against every frozen later
target `Xp j` (`j > i`) is `≥ 1 - 1/d`. -/
noncomputable def kept438 (F : ∀ i j, X i → X j → ℝ) (Xp : ∀ j, Finset (X j))
    (d : ℝ) (i : Fin k) : Finset (X i) :=
  @Finset.filter (X i)
    (fun x => ∀ j, i < j → 1 - 1 / d ≤ rowMean438 F Xp i j x)
    (fun x => Classical.propDecidable _) Finset.univ

/-- Bad rows at `i` for one frozen target `j`: row mean `< 1 - 1/d`. -/
noncomputable def bad438 (F : ∀ i j, X i → X j → ℝ) (Xp : ∀ j, Finset (X j))
    (d : ℝ) (i j : Fin k) : Finset (X i) :=
  @Finset.filter (X i) (fun x => rowMean438 F Xp i j x < 1 - 1 / d)
    (fun x => Classical.propDecidable _) Finset.univ

theorem mem_kept438 {F : ∀ i j, X i → X j → ℝ} {Xp : ∀ j, Finset (X j)}
    {d : ℝ} {i : Fin k} {x : X i} :
    x ∈ kept438 F Xp d i ↔ ∀ j, i < j → 1 - 1 / d ≤ rowMean438 F Xp i j x := by
  simp [kept438]

theorem mem_bad438 {F : ∀ i j, X i → X j → ℝ} {Xp : ∀ j, Finset (X j)}
    {d : ℝ} {i j : Fin k} {x : X i} :
    x ∈ bad438 F Xp d i j ↔ rowMean438 F Xp i j x < 1 - 1 / d := by
  simp [bad438]

/-- **Reverse trimming, pure counting (`trim438`).**  With frozen
targets `Xp` given, the kept parts `kept438 i` satisfy the row test
`(Row)` against every later frozen target, and for every `i` either
the kept mass is `≥ (1-η)|X i|`, or there is a bad carrier `T i` and
a target `j > i` with `|T i| ≥ (η/k)|X i|`, every carrier row bad
against `Xp j`, and double average over `T i × Xp j` at most
`1 - 1/d` (negative discrepancy `≥ 1/d` against the normalised
target mean `1`).  The carrier is `bad438 i j` for the pigeonholed
`j`. -/
theorem trim438 (F : ∀ i j, X i → X j → ℝ) (Xp : ∀ j, Finset (X j))
    (hXp : ∀ j, (Xp j).Nonempty) {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hk : 0 < k) :
    ∃ X'' : ∀ i, Finset (X i), ∃ T : ∀ i, Finset (X i),
      (∀ i, X'' i ⊆ Finset.univ) ∧
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j → 1 - 1 / d ≤ rowMean438 F Xp i j x) ∧
      ∀ i, ((1 - η) * ((Fintype.card (X i) : ℝ)) ≤ ((X'' i).card : ℝ)) ∨
        ∃ j, i < j ∧ (η / (k : ℝ)) * ((Fintype.card (X i) : ℝ)) ≤
            ((T i).card : ℝ) ∧
          (∑ x ∈ T i, ∑ y ∈ Xp j, F i j x y) /
              (((T i).card : ℝ) * ((Xp j).card : ℝ)) ≤ 1 - 1 / d ∧
          ∀ x ∈ T i, rowMean438 F Xp i j x < 1 - 1 / d := by
  classical
  have key : ∀ i : Fin k, ∃ Ti : Finset (X i),
      ((1 - η) * ((Fintype.card (X i) : ℝ)) ≤
        ((kept438 F Xp d i).card : ℝ)) ∨
      ∃ j, i < j ∧ (η / (k : ℝ)) * ((Fintype.card (X i) : ℝ)) ≤
          ((Ti).card : ℝ) ∧
        (∑ x ∈ Ti, ∑ y ∈ Xp j, F i j x y) /
            (((Ti).card : ℝ) * ((Xp j).card : ℝ)) ≤ 1 - 1 / d ∧
        ∀ x ∈ Ti, rowMean438 F Xp i j x < 1 - 1 / d := by
    intro i
    have hNpos : (0 : ℝ) < ((Fintype.card (X i) : ℝ)) := by
      exact_mod_cast Fintype.card_pos
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkRne : (k : ℝ) ≠ 0 := hkR.ne'
    by_cases hmass : (1 - η) * ((Fintype.card (X i) : ℝ)) ≤
        ((kept438 F Xp d i).card : ℝ)
    · exact ⟨∅, Or.inl hmass⟩
    · push_neg at hmass
      -- Discarded mass exceeds `η |X i|`.
      have hDcardR : η * ((Fintype.card (X i) : ℝ)) <
          (((Finset.univ \ kept438 F Xp d i).card) : ℝ) := by
        have hcardNat : (Finset.univ \ kept438 F Xp d i).card +
            (kept438 F Xp d i).card = Fintype.card (X i) := by
          have h := Finset.card_sdiff (s := kept438 F Xp d i) (t := Finset.univ)
          rw [Finset.card_univ, Finset.inter_univ] at h
          have hle : (kept438 F Xp d i).card ≤ Fintype.card (X i) := by
            rw [← Finset.card_univ]
            exact Finset.card_le_card (Finset.subset_univ _)
          omega
        have hcardR : (((Finset.univ \ kept438 F Xp d i).card) : ℝ) +
            ((kept438 F Xp d i).card : ℝ) =
            ((Fintype.card (X i) : ℝ)) := by
          exact_mod_cast hcardNat
        linarith
      -- Discarded rows are the union of the bad-row sets over `j > i`.
      have hDsub : (Finset.univ \ kept438 F Xp d i) ⊆
          (Finset.univ.filter (fun j : Fin k => i < j)).biUnion
            (fun j => bad438 F Xp d i j) := by
        intro x hx
        have hxnot : x ∉ kept438 F Xp d i := (Finset.mem_sdiff.mp hx).2
        rw [mem_kept438] at hxnot
        push_neg at hxnot
        obtain ⟨j, hij, hlt⟩ := hxnot
        exact Finset.mem_biUnion.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩,
          mem_bad438.mpr hlt⟩
      have hcardle : (((Finset.univ \ kept438 F Xp d i).card) : ℝ) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            ((bad438 F Xp d i j).card : ℝ) := by
        have h1 := Finset.card_le_card hDsub
        have h2 := Finset.card_biUnion_le
          (s := Finset.univ.filter (fun j : Fin k => i < j))
          (t := fun j => bad438 F Xp d i j)
        have h12 := le_trans h1 h2
        exact_mod_cast h12
      -- Pigeonhole over the at most `k` targets `j > i`.
      by_cases hcar : ∃ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (η / (k : ℝ)) * ((Fintype.card (X i) : ℝ)) ≤
            ((bad438 F Xp d i j).card : ℝ)
      · obtain ⟨j, hjt, hjcard⟩ := hcar
        have hij : i < j := (Finset.mem_filter.mp hjt).2
        have hrows : ∀ x ∈ bad438 F Xp d i j,
            rowMean438 F Xp i j x < 1 - 1 / d :=
          fun x hx => mem_bad438.mp hx
        refine ⟨bad438 F Xp d i j, Or.inr ⟨j, hij, hjcard, ?_, hrows⟩⟩
        -- Double average over the carrier is the average of bad row means.
        have hTposR : (0 : ℝ) < ((bad438 F Xp d i j).card : ℝ) :=
          lt_of_lt_of_le (mul_pos (div_pos hη hkR) hNpos) hjcard
        have hXpposR : (0 : ℝ) < ((Xp j).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (hXp j)
        have hrowsle : ∀ x ∈ bad438 F Xp d i j,
            (∑ y ∈ Xp j, F i j x y) ≤ ((Xp j).card : ℝ) * (1 - 1 / d) := by
          intro x hx
          have hlt := hrows x hx
          rw [rowMean438] at hlt
          have hlt2 : (∑ y ∈ Xp j, F i j x y) <
              (1 - 1 / d) * ((Xp j).card : ℝ) :=
            (div_lt_iff₀ hXpposR).mp hlt
          rw [mul_comm] at hlt2
          exact hlt2.le
        have hsumle : (∑ x ∈ bad438 F Xp d i j, ∑ y ∈ Xp j, F i j x y) ≤
            ((bad438 F Xp d i j).card : ℝ) *
              (((Xp j).card : ℝ) * (1 - 1 / d)) := by
          calc (∑ x ∈ bad438 F Xp d i j, ∑ y ∈ Xp j, F i j x y)
              ≤ ∑ x ∈ bad438 F Xp d i j, ((Xp j).card : ℝ) * (1 - 1 / d) :=
                Finset.sum_le_sum hrowsle
            _ = ((bad438 F Xp d i j).card : ℝ) *
                  (((Xp j).card : ℝ) * (1 - 1 / d)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        rw [div_le_iff₀ (mul_pos hTposR hXpposR)]
        exact le_trans hsumle (le_of_eq (by ring))
      · push_neg at hcar
        exfalso
        have hsumle : (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
              ((bad438 F Xp d i j).card : ℝ)) ≤
            ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
              ((η / (k : ℝ)) * ((Fintype.card (X i) : ℝ))) := by
          calc (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
                ((bad438 F Xp d i j).card : ℝ))
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
                  (η / (k : ℝ)) * ((Fintype.card (X i) : ℝ)) :=
                Finset.sum_le_sum fun j hj => (hcar j hj).le
            _ = ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
                  ((η / (k : ℝ)) * ((Fintype.card (X i) : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have htcardR : ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) ≤
            (k : ℝ) := by
          have hle : (Finset.univ.filter (fun j : Fin k => i < j)).card ≤ k := by
            refine le_trans (Finset.card_filter_le Finset.univ
              (fun j : Fin k => i < j)) ?_
            simp
          exact_mod_cast hle
        have hcoefnn : (0 : ℝ) ≤
            (η / (k : ℝ)) * ((Fintype.card (X i) : ℝ)) :=
          mul_nonneg (div_nonneg hη.le hkR.le) (Nat.cast_nonneg _)
        have hbound : ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
              ((η / (k : ℝ)) * ((Fintype.card (X i) : ℝ))) ≤
            η * ((Fintype.card (X i) : ℝ)) := by
          calc ((Finset.univ.filter (fun j : Fin k => i < j)).card : ℝ) *
                ((η / (k : ℝ)) * ((Fintype.card (X i) : ℝ)))
              ≤ (k : ℝ) * ((η / (k : ℝ)) * ((Fintype.card (X i) : ℝ))) :=
                mul_le_mul_of_nonneg_right htcardR hcoefnn
            _ = η * ((Fintype.card (X i) : ℝ)) := by
                field_simp
        linarith [hDcardR, hcardle, hsumle, hbound]
  choose T hT using key
  refine ⟨kept438 F Xp d, T, fun i => Finset.subset_univ _, ?_, hT⟩
  intro i x hx j hij
  exact (mem_kept438.mp hx) j hij

/-- Specialisation `η = 1/(10000 d)` of `trim438`: kept mass
`≥ (1 - 1/(10000 d)) |X i|`, else a carrier of relative size
`≥ 1/(10000 d k)`. -/
theorem trim438_spec438 (F : ∀ i j, X i → X j → ℝ) (Xp : ∀ j, Finset (X j))
    (hXp : ∀ j, (Xp j).Nonempty) {d : ℝ} (hd : 0 < d) (hk : 0 < k) :
    ∃ X'' : ∀ i, Finset (X i), ∃ T : ∀ i, Finset (X i),
      (∀ i, X'' i ⊆ Finset.univ) ∧
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j → 1 - 1 / d ≤ rowMean438 F Xp i j x) ∧
      ∀ i, ((1 - 1 / (10000 * d)) * ((Fintype.card (X i) : ℝ)) ≤
          ((X'' i).card : ℝ)) ∨
        ∃ j, i < j ∧ (1 / (10000 * d * (k : ℝ))) *
            ((Fintype.card (X i) : ℝ)) ≤ ((T i).card : ℝ) ∧
          (∑ x ∈ T i, ∑ y ∈ Xp j, F i j x y) /
              (((T i).card : ℝ) * ((Xp j).card : ℝ)) ≤ 1 - 1 / d ∧
          ∀ x ∈ T i, rowMean438 F Xp i j x < 1 - 1 / d := by
  classical
  have hηpos : (0 : ℝ) < 1 / (10000 * d) :=
    div_pos one_pos (mul_pos (by norm_num) hd)
  obtain ⟨X'', T, hsub, hrow, hdich⟩ :=
    trim438 F Xp hXp hd hηpos hk (η := 1 / (10000 * d))
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have heq : (1 / (10000 * d)) / (k : ℝ) = 1 / (10000 * d * (k : ℝ)) := by
    rw [div_div]
  refine ⟨X'', T, hsub, hrow, fun i => ?_⟩
  rcases hdich i with hleft | ⟨j, hij, hcard, havg, hrows⟩
  · exact Or.inl hleft
  · refine Or.inr ⟨j, hij, ?_, havg, hrows⟩
    rwa [heq] at hcard

end Trim438

/-! ## §2. Arithmetic for the audit constants -/

section Arith438

/-- Carrier relative density at the handoff parameters
`η = 1/(10000 d)`, `d = 9216 k^2`: `η/k = 1/(92160000 k^3)`. -/
theorem carrier_density438 {k : ℕ} (hk : 0 < k) :
    (1 / (10000 * (9216 * (k : ℝ) ^ 2))) / (k : ℝ) =
      1 / (92160000 * (k : ℝ) ^ 3) := by
  rw [div_div]
  congr 1
  ring

/-- *If* Sub334's `τ0` were (incorrectly) identified with the carrier
relative density `1/(92160000 k^3)`, its gain constant would be
`τ0^2/2 = 1/(2 * 92160000^2 * k^6) ≈ 5.9e-17 k^{-6}`.  Recorded only
as arithmetic; the identification is unjustified (see `Cor438`). -/
theorem c0_carrier438 {k : ℕ} :
    ((1 / (92160000 * (k : ℝ) ^ 3)) ^ 2) / 2 =
      1 / (2 * (92160000 : ℝ) ^ 2 * (k : ℝ) ^ 6) := by
  rw [div_pow, one_pow, div_div]
  congr 1
  ring

/-- Under the isolated gap bound `ε * δc ≤ τE^2` of `Cor438`, at
`ε = 1/(9216 k^2)`, `δc = 1/(92160000 k^3)`, the quantitative gain
constant is `ε δc / 2 = 1/(2 * 9216 * 92160000 * k^5)`. -/
theorem eps_delta438 {k : ℕ} (hk : 0 < k) :
    (1 / (9216 * (k : ℝ) ^ 2)) * (1 / (92160000 * (k : ℝ) ^ 3)) / 2 =
      1 / (2 * 9216 * 92160000 * (k : ℝ) ^ 5) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

end Arith438

/-! ## §3. In-tree transfer: exact forms used in the audit -/

section InTree438

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The Sub300/Sub334 floor, expanded: `floor265 Γ ρ τ X` is
definitionally `(ρ * (1/2) * τ^2) / (1000000 * |Γ|^2 * (1 + T))` with
`T = 2 log (2|Bohr(Γ,ρ)|/|X|) + 2 log 2`. -/
theorem floor265_eq438 {Γ : Finset (AddChar G ℂ)} {ρ τ : ℝ} {X : Finset G} :
    floor265 Γ ρ τ X =
      (ρ * (1 / 2) * τ ^ 2) /
        (1000000 * (Γ.card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
            2 * Real.log 2))) :=
  rfl

/-- The endpoint-as-its-own-piece link: for `E ⊆ Bohr(Γ,ρ)`,
`E = (E ∩ (0 + Bohr(Γ,ρ))) - 0`, i.e. Sub334's link (ii) with
`S := E`, `X := E`, `x0 := 0`. -/
theorem link_self438 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ} {E : Finset G}
    (hEsub : E ⊆ bohrSet (Finset.univ.image γ) ρ) :
    ∃ x0 : G, E = (E ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0) := by
  refine ⟨0, ?_⟩
  have himg : (bohrSet (Finset.univ.image γ) ρ).image (fun b : G => 0 + b) =
      bohrSet (Finset.univ.image γ) ρ := by
    ext y
    simp [Finset.mem_image]
  rw [himg, Finset.inter_eq_left.mpr hEsub]
  ext y
  simp [Finset.mem_image]

/-- **In-tree gain, unconditional single-set form (`inTree_gain438`).**
Sub334 `dens_gain_of_iiiV272` packaged with Sub300
`exists_regular_ge_floor265`: given an active `χ` and
`0 < τ0 ≤ 1/4` with `τ0 ≤ ‖relCoeff264 X χ‖` and the link (ii),
there is a regular radius `ρ' ∈ [floor265, 2 * floor265]`,
`ρ' ≤ ρ`, of rank `≤ |Γ| + 1`, and a centre `x'` with
`β (1 + τ0^2/2) ≤ dens127 S (Bohr(insert χ Γ, ρ')) x'`.
Note `τ0` is a Fourier coefficient bound, not a density. -/
theorem inTree_gain438 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {S X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ∃ ρ' x', floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X ∧ ρ' ≤ ρ ∧
      0 < ρ' ∧ IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + τ0 ^ 2 / 2) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  obtain ⟨ρ', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg'⟩ :=
    exists_regular_ge_floor265 (Γ := Finset.univ.image γ) (χ := χ)
      hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB
  obtain ⟨x', hx'⟩ := dens_gain_of_iiiV272 hρ0 hρ2 hdpos hregB hX hXB
    hlink hχact hτ0pos hτ014 hτ0coeff ρ' hρ'ge hρ'le2 hreg'
  exact ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg',
    Finset.card_insert_le χ _, hx'⟩

/-- Sub310's corrected `RelTransfer267`, at scale `c₀,c₁`: proved in
tree, but its `∀` carries per-step hypotheses (i) activity +
coefficient bound, (ii) link, (iii-Q) `c₁ ≤ (|X|/|S|)τ₀²/2`, and
(iii-V) the weighted bound — the form a Sanders iteration must
supply step by step. -/
theorem relTransfer267438 (c₀ c₁ : ℝ) :
    RelTransfer267 (G := G) c₀ c₁ :=
  relTransfer267_proved c₀ c₁

/-- Chang spectrum-size control (BernsteinChang): a dissociated set
in the `η`-large spectrum has `|σ| η² ≤ 2 log (|G|/|A|)`.  This
bounds spectrum size *given* large coefficients; it does not
extract a large coefficient from a correlation discrepancy. -/
theorem chang438 {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ) {η : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ γ ∈ σ, η ≤ ‖fourierCoeff (densityOfSubset A) γ‖) :
    (σ.card : ℝ) * η ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) :=
  card_mul_sq_le_two_mul_log_of_dissociated hA hdis hη hspec

/-- Relative Chang (RelativeChang), ambient-strength form:
`|σ| δ² ≤ 2 (log (|Bohr(Γ,ρ)|/|X|) + |Γ| log (10/ρ))` — the
`|Γ| log (10/ρ)` error term is present in tree. -/
theorem relativeChang438 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {σ : Finset (AddChar G ℂ)} (hσdis : DissociatedSet σ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ γ ∈ σ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) :
    (σ.card : ℝ) * δ ^ 2 ≤
      2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
        (Γ.card : ℝ) * Real.log (10 / ρ)) :=
  card_mul_sq_le_relative hX hXne hρ0 hρ2 hσdis hδ hspec

/-- Spectral-mass bound (BohrSets, Beker A.5 eq. (19)):
`∑_χ ‖μ̂_{A₁}χ‖‖μ̂_{A₂}χ‖ ≤ |G|/√(|A₁||A₂|)`.  An upper bound on
total spectral mass; no lower-bound extraction from discrepancy. -/
theorem spectral_mass438 {A1 A2 : Finset G}
    (h1 : A1.Nonempty) (h2 : A2.Nonempty) :
    (∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ *
      ‖fourierCoeff (densityOfSubset A2) χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) :=
  sum_norm_mul_norm_fourier_le h1 h2

/-- Step count from a per-step gain factor `(1 + c0)` (Sub296
`exists_rel_dom_le264`): domination within
`log (4/β₀)/log (1+c0) + 1` steps. -/
theorem steps438 {β : ℕ → ℝ} {c0 : ℝ} {Dom : ℕ → Prop}
    (hβpos : 0 < β 0) (hβle : ∀ j, β j ≤ 1) (hc0 : 0 < c0)
    (hstep : ∀ j, Dom j ∨ β j * (1 + c0) ≤ β (j + 1)) :
    ∃ j, Dom j ∧ (j : ℝ) ≤ Real.log (4 / β 0) / Real.log (1 + c0) + 1 :=
  exists_rel_dom_le264 hβpos hβle hc0 hstep

end InTree438

/-! ## §4. The isolated gap `Cor438` and `gain438` modulo it -/

section Cor438Audit

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **The exact gap: Beker Cor. 3.5 spectral extraction (`Cor438`).**
Carrier `T ⊆ C` of relative density `δc ≤ |T|/|C|`, endpoints
`W, X' ⊆ Bohr(Γ,ρ)` of relative density `≥ α > 0` (`Γ = univ.image γ`,
`ρ` regular), and normalised negative discrepancy

  `(1/(|T||X'|)) ∑_{x∈T} ∑_{y∈X'} 1_W(x+y)/γ_W ≤ 1 - ε`,
  `γ_W = |W|/|Bohr(Γ,ρ)|`

(the `trim438` carrier average for `F_ij(x,y) = 1_W(x+y)/γ_W`, with
`ε = 1/d`), imply: some endpoint `E ∈ {W, X'}` carries an active
character `χ` (`∃ y ∈ coordKer γ, χ y ≠ 1`) with
`0 < τE ≤ 1/4`, `τE ≤ ‖relCoeff264 E χ‖`, and `ε * δc ≤ τE^2`.

STATUS: **not proved, not in tree**.  BernsteinChang/RelativeChang
bound the size of dissociated subsets of a large spectrum given
large coefficients; BohrSets bounds total spectral mass from above;
neither extracts `χ, τE` from the discrepancy, and neither gives
the either-endpoint dichotomy.  The coefficient `τE` here is a
Fourier coefficient of an endpoint density — it is not the carrier
density `δc`.  The bound `ε * δc ≤ τE^2` is the quantitative form
that makes the Sub334 finish (§5) run; its verification against
Beker Prop. 3.4 / Cor. 3.5 constants is the remaining gap. -/
def Cor438 (ε δc : ℝ) : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T C : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hC : C.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ) (hTsub : T ⊆ C)
    {α : ℝ} (hα : 0 < α)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hε : 0 < ε) (hδc : 0 < δc) (hTdens : δc ≤ (T.card : ℝ) / (C.card : ℝ))
    (hDisc : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then
          (((W.card : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε),
    ∃ E, (E = W ∨ E = X') ∧ ∃ (χ : AddChar G ℂ) (τE : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 E χ‖ ∧ ε * δc ≤ τE ^ 2 ∧ E.Nonempty ∧
      E ⊆ bohrSet (Finset.univ.image γ) ρ

/-- **Endpoint gain modulo `Cor438` (`gain438`).**  `Cor438` supplies
`(E, χ, τE)`; the finish is in-tree: `inTree_gain438` at `S := E`,
`X := E` (link `link_self438` with `x0 = 0`).  Conclusion: a regular
floor radius `ρ' ∈ [floor265 Γ ρ τE E, 2 * floor265 Γ ρ τE E]`,
`ρ' ≤ ρ`, rank `≤ |Γ| + 1`, and a centre `x'` with density gain
`(|E|/|Bohr(Γ,ρ)|) (1 + τE^2/2) ≤ dens127 E (Bohr(insert χ Γ)ρ') x'`,
in quantitative form `α (1 + εδc/2) ≤ dens127 E ... x'`. -/
theorem gain438 {ε δc : ℝ} (hCor : Cor438 (G := G) ε δc)
    {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T C : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hC : C.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ) (hTsub : T ⊆ C)
    {α : ℝ} (hα : 0 < α)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hε : 0 < ε) (hδc : 0 < δc) (hTdens : δc ≤ (T.card : ℝ) / (C.card : ℝ))
    (hDisc : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then
          (((W.card : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε) :
    ∃ E, (E = W ∨ E = X') ∧ ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 E χ‖ ∧ ε * δc ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE E ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE E ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      α ≤ (E.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ∧
      ((E.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + τE ^ 2 / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ∧
      α * (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  obtain ⟨E, hEcases, χ, τE, hχact, hτEpos, hτE14, hτEcoeff, hτEbound,
    hEne, hEsub⟩ :=
    hCor γ hρ0 hρ2 hreg hdpos hW hX' hT hC hWsub hX'sub hTsub hα
      hWdens hX'dens hε hδc hTdens hDisc
  obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrank, hdense⟩ :=
    inTree_gain438 hρ0 hρ2 hdpos hreg hEne hEsub (link_self438 hEsub) hχact
      hτEpos hτE14 hτEcoeff
  have hαE : α ≤ (E.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    rcases hEcases with rfl | rfl
    · exact hWdens
    · exact hX'dens
  have hfac : (1 : ℝ) + ε * δc / 2 ≤ 1 + τE ^ 2 / 2 := by
    linarith [hτEbound]
  have hεδnn : (0 : ℝ) ≤ 1 + ε * δc / 2 := by
    have h := mul_pos hε hδc
    linarith
  have hαquant : α * (1 + ε * δc / 2) ≤
      ((E.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 + τE ^ 2 / 2) :=
    mul_le_mul hαE hfac hεδnn (le_trans hα.le hαE)
  exact ⟨E, hEcases, χ, τE, ρ', x', hχact, hτEpos, hτE14, hτEcoeff,
    hτEbound, hρ'pos, hρ'le, hρ'ge, hρ'le2, hreg', hrank, hαE, hdense,
    le_trans hαquant hdense⟩

end Cor438Audit

end Erdos787Analytic.Sub438Trim

#print axioms Erdos787Analytic.Sub438Trim.trim438
#print axioms Erdos787Analytic.Sub438Trim.trim438_spec438
#print axioms Erdos787Analytic.Sub438Trim.floor265_eq438
#print axioms Erdos787Analytic.Sub438Trim.inTree_gain438
#print axioms Erdos787Analytic.Sub438Trim.gain438
#print axioms Erdos787Analytic.Sub438Trim.steps438
