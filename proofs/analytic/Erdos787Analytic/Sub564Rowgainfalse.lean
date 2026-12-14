import Erdos787Analytic.Sub559Iter
import Erdos787Analytic.Sub562Rowcarrier

/-!
# Sub498 — RowGain497 (Sub559) is FALSE: the γ = 1 cap obstruction

Scratch only: `C:\Temp\opencode\sub498_rowgainfalse.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub564Rowgainfalse`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub498_rowgainfalse.lean` (retry once).
No `sorry`. Never edit `proofs/`.

## Exact form read (Sub559Iter:374-378, 354-367, 137)

`RowGain497`: ∀ {k N} [NeZero N] (S) (α) (s), `Inv497 S α s →
RowFail497 s → ∃ j X'' W'' B'' gam'', SuccBundle497 S s j X'' W'' B''
gam'' (dR497 k) 2`, where `dR497 k = c496 / (9216k²)²` and
`SuccBundle497` includes (i) gain `s.gam j * (1 + δ) ≤ gam'' j`,
(ii) cap `∀ ℓ, gam'' ℓ ≤ 1`, (iii) monotone `∀ ℓ, s.gam ℓ ≤ gam'' ℓ`,
(iv) ratio `gam'' ℓ = |W'' ℓ| / |B'' ℓ|`, (v) update shape at `j`
only, (vi) `X'' ⊆ S`, `W''` doubled-from-`S`, (vii) volumes
`(s.gam j)^2 * |X'_j| ≤ |X''_j|` and `≤ |B''_j|`, (viii) `B''` nonempty.
No Bohr/regularity/centre condition on `B''` occurs in the bundle.

## Verdict proved below

**`RowGain497` is false as stated** (`not_rowGain497_498`). At any
state with `gam ≡ 1` and `RowFail497`, no successor exists at all:
the gain coordinate `j` chosen by the successor would need
`1 * (1 + dR497 k) ≤ gam'' j ≤ 1` with `dR497 k > 0`
(`no_succ498`). Such a state is exhibited concretely in §2: the
Sub560 digit cube in `ZMod 25` (`X0fin497`/`W0fin497`,
Sub560Maxshift:905-915, transcribed here as `Xfin498`/`Wfin498`)
with the gauge `B_j := W_j`, so `gam_j = |W|/|W| = 1` for all `j`,
`S = Xfin498`, `α = 1/2`, `m = 1` (`inv_digit1_498`), and RowFail at
`(i,j) = (0,1)`, `x = 1`: row count `2`, kernel expectation `2/9`
(via Sub562 `disc_eq_weighted497`/`disc_eq_div497`), well below
`1 - 1/(9216·2²)`.

The Sub562 `ZMod 2 × ZMod 4` parity countermodel does **not** by
itself refute `RowGain497`: there `γ = 1/2`, and the arbitrary-finset
successor `B'' = W_j` (allowed by `SuccBundle497`, which imposes no
Bohr condition on `B''`) gives `γ'' = 1`, a huge gain satisfying the
volume bounds. Sub562 refutes only the same-Γ Bohr-translate
restriction. The fatal point is saturation at `γ = 1`, §3-§4.

## Salvage and loop (§3-§4)

The `B'' = W_j` trick (`X'' = X'` frozen, `W'' = W_j ∩ W_j`,
`γ''_j = 1`) **does** give a `SuccBundle497` successor under two
extra hypotheses not in `Inv497`: the cap room
`γ_j (1 + δ) ≤ 1` and the volume `γ_j²|X'_j| ≤ |W_j|`
(`succBundle_trick498`; `trickState498`). Applied to the
pre-gauge digit state `B = univ`, `γ = 9/25`
(`succ_trick_digit0_498`). But the trick freezes `X'`, `W`:
at the `γ ≡ 1` digit state it is the identity
(`trickState498_eq_self_of_498`), every iterate is the same state
(`trick_iterate_digit1_498`), `RowFail497` persists at every
iterate and `Term497` never holds
(`rowFail_trick_iterate_digit1_498`, `not_term_trick_iterate_digit1_498`).
Hence even a restricted `RowGain497'` (only when
`γ_j < (1+δ)⁻¹`) cannot feed Sub559's assembly as written
(`step497_of_not_term`, Sub559:692-703, applies `RowGain497` at
every RowFail step with no guard; the product machine at
Sub559:904-923 needs a strict product gain at *every* nonterminal
step): after the trick saturates all coordinates to `γ = 1` the
assembly is stuck at a RowFail state with no successor at all.
`config497_of_gains` (Sub559:850) modulo `RowGain497` is therefore
vacuous; the Row branch of the 435 iterator is dead. (The identical
cap argument applies to Sub561's `Successor497`/`RowGain497`
interface — gain clause Sub561Stepspec:284 against the `γ ≤ 1`
field of its `Inv497` — at any `γ ≡ 1` RowFail state; see `.md`
for the clause-by-clause audit, including the thin-accounting
disjunct at Sub561:290-291 matching the volume hypothesis above.)
-/

open Erdos787Analytic
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub559Iter
open Erdos787Analytic.Sub562Rowcarrier

namespace Erdos787Analytic.Sub564Rowgainfalse

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Exact-form audits -/

/-- `RowGain497` verbatim (Sub559Iter:374-378). -/
theorem rowGain497_sub559_exact :
    RowGain497 ↔
      ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ)
        (s : State497 k N), Inv497 S α s → RowFail497 s →
        ∃ j X'' W'' B'' gam'',
          SuccBundle497 S s j X'' W'' B'' gam'' (dR497 k) 2 :=
  Iff.rfl

/-- Generic cap form: a factor `1 + δ`, `δ > 0`, on a density
already equal to `1` exceeds every allowed density `≤ 1`. This is
the one-line obstruction for both the Sub559 bundle (gain +
`gam'' ≤ 1` clauses) and the Sub561 `Successor497` form. -/
theorem no_gain_factor_at_one498 {δ a b : ℝ} (hδ : 0 < δ) (ha : a = 1)
    (hb : b ≤ 1) : ¬ a * (1 + δ) ≤ b := by
  intro h
  rw [ha] at h
  linarith [h, hb, hδ]

/-! ## §1. No successor at a `γ ≡ 1` state (any successor shape) -/

/-- **Cap obstruction** (`no_succ498`): at a state with
`s.gam ℓ = 1` for all `ℓ`, there is no `SuccBundle497` successor
with the Row gain `dR497 k`, `0 < k` — whatever `j`, `X''`, `W''`,
`B''` the successor chooses. Only the gain clause, the cap clause
`gam'' ≤ 1`, and `dR497_pos` are used. -/
theorem no_succ498 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {S : Finset (ZMod N)} {s : State497 k N} (h1 : ∀ ℓ, s.gam ℓ = 1) :
    ¬ ∃ j X'' W'' B'' gam'',
      SuccBundle497 S s j X'' W'' B'' gam'' (dR497 k) 2 := by
  rintro ⟨j, X'', W'', B'', gam'', hb⟩
  obtain ⟨-, hgain, -, hle1, -, -, -, -, -, -, -, -, -, -⟩ := hb
  have hd : 0 < dR497 k := dR497_pos hk
  have hle : gam'' j ≤ 1 := hle1 j
  rw [h1 j] at hgain
  linarith [hgain, hle, hd]

/-! ## §2. The countermodel: Sub560 digit cube, gauge `B := W`

`k = 2`, `N = 25`, constant families `X'_ℓ = Xfin498`,
`W_ℓ = B_ℓ = Wfin498`, `γ_ℓ = 1`, `m = 1`, `S = Xfin498`,
`α = 1/2`. `Xfin498`/`Wfin498` are Sub560Maxshift's
`X0fin497`/`W0fin497` (`{0,1,2,5,6,7,10,11,12}` and its double
`{0,2,4,10,12,14,20,22,24}`); with `B := W` the density is
`γ = 9/9 = 1` (Sub560's original gauge `B = univ` gives
`γ = 9/25`, used in §3). -/

/-- Digit cube in `ZMod 25` (Sub560 `X0fin497`). -/
def Xfin498 : Finset (ZMod 25) := {0, 1, 2, 5, 6, 7, 10, 11, 12}

/-- Its double in `ZMod 25` (Sub560 `W0fin497`). -/
def Wfin498 : Finset (ZMod 25) := {0, 2, 4, 10, 12, 14, 20, 22, 24}

theorem Xfin498_card : Xfin498.card = 9 := by decide

theorem Wfin498_card : Wfin498.card = 9 := by decide

theorem Wfin498_eq_double :
    Wfin498 = Xfin498.image (fun z => z + z) := by decide

theorem one_mem_Xfin498 : (1 : ZMod 25) ∈ Xfin498 := by decide

theorem zero_mem_Wfin498 : (0 : ZMod 25) ∈ Wfin498 := by decide

/-- The `γ ≡ 1` digit state: `B_j := W_j` for both coordinates. -/
def stateDigit1_498 : State497 2 25 :=
  ⟨fun _ => Xfin498, fun _ => Wfin498, fun _ => Wfin498, fun _ => 1, 1⟩

/-- The pre-gauge digit state: `B_j = univ`, `γ_j = 9/25`. -/
def stateDigit0_498 : State497 2 25 :=
  ⟨fun _ => Xfin498, fun _ => Wfin498, fun _ => Finset.univ, fun _ => 9 / 25, 1⟩

/-- `Inv497 Xfin498 (1/2)` at the `γ ≡ 1` digit state: `m = 1 ≤ 9`,
`X' = S`, `W = 2·Xfin` (doubled-from-`S`), `γ = 9/9 = 1 ∈ (0,1]`,
floor `(1/2)²/2 = 1/8 ≤ 1`, ratio `1 = |W|/|W|`, `B = W` nonempty. -/
theorem inv_digit1_498 : Inv497 Xfin498 (1 / 2) stateDigit1_498 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : ℕ) < 1
    exact one_pos
  · intro i
    show (1 : ℕ) ≤ Xfin498.card
    rw [Xfin498_card]
    norm_num
  · intro i
    show Xfin498 ⊆ Xfin498
    exact Finset.Subset.refl _
  · intro j w hw
    have hww : w ∈ Wfin498 := hw
    rw [Wfin498_eq_double] at hww
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hww
    exact ⟨z, hz, rfl⟩
  · intro j
    show (0 : ℝ) < 1
    norm_num
  · intro j
    show (1 : ℝ) ≤ 1
    exact le_refl 1
  · intro j
    show ((1 / 2 : ℝ)) ^ 2 / 2 ≤ 1
    norm_num
  · intro j
    show (1 : ℝ) = ((Wfin498.card : ℝ)) / ((Wfin498.card : ℝ))
    rw [Wfin498_card]
    norm_num
  · intro j
    show Wfin498.Nonempty
    exact ⟨0, zero_mem_Wfin498⟩

/-- `Inv497 Xfin498 (1/2)` at the pre-gauge digit state
(`γ = 9/25 = |W|/|univ|`, floor `1/8 ≤ 9/25`). -/
theorem inv_digit0_498 : Inv497 Xfin498 (1 / 2) stateDigit0_498 := by
  haveI : NeZero (25 : ℕ) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : ℕ) < 1
    exact one_pos
  · intro i
    show (1 : ℕ) ≤ Xfin498.card
    rw [Xfin498_card]
    norm_num
  · intro i
    show Xfin498 ⊆ Xfin498
    exact Finset.Subset.refl _
  · intro j w hw
    have hww : w ∈ Wfin498 := hw
    rw [Wfin498_eq_double] at hww
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hww
    exact ⟨z, hz, rfl⟩
  · intro j
    show (0 : ℝ) < 9 / 25
    norm_num
  · intro j
    show (9 / 25 : ℝ) ≤ 1
    norm_num
  · intro j
    show ((1 / 2 : ℝ)) ^ 2 / 2 ≤ 9 / 25
    norm_num
  · intro j
    show (9 / 25 : ℝ) =
      ((Wfin498.card : ℝ)) / (((Finset.univ : Finset (ZMod 25)).card : ℝ))
    rw [Wfin498_card, Finset.card_univ, ZMod.card 25]
    norm_num
  · intro j
    show (Finset.univ : Finset (ZMod 25)).Nonempty
    exact ⟨0, Finset.mem_univ 0⟩

/-- `gamma497 Wfin Wfin = 1` (the `B := W` gauge density). -/
theorem gamma_Wfin498 : gamma497 Wfin498 Wfin498 = 1 := by
  show ((Wfin498.card : ℝ)) / ((Wfin498.card : ℝ)) = 1
  rw [Wfin498_card]
  norm_num

/-- Row count at `x = 1` over the digit target into `W` is `2`
(the `y` with `1 + y ∈ Wfin` are `y = 1, 11`). -/
theorem inter_piece_card498 :
    (Wfin498 ∩ piece497 (1 : ZMod 25) Xfin498).card = 2 := by
  decide

/-- **RowFail at the `γ ≡ 1` digit state** (`rowFail_digit1_498`):
pair `(0, 1)`, row `x = 1`. The kernel expectation is the disc at
`{1}` (Sub562 `disc_eq_weighted497`, at `γ = |W|/|W| = 1`), i.e.
by `disc_eq_div497` the ratio `2 / (1 · 9) = 2/9`, and
`2/9 < 1 - 1/(9216·2²)`. -/
theorem rowFail_digit1_498 : RowFail497 stateDigit1_498 := by
  set i0 : Fin 2 := ⟨0, by norm_num⟩ with hi0def
  set i1 : Fin 2 := ⟨1, by norm_num⟩ with hi1def
  have h01 : i0 < i1 := by decide
  have hxmem : (1 : ZMod 25) ∈ stateDigit1_498.X' i0 := by
    show (1 : ZMod 25) ∈ Xfin498
    exact one_mem_Xfin498
  set xsub : ↥(stateDigit1_498.X' i0) := ⟨1, hxmem⟩ with hxsubdef
  refine ⟨i0, i1, h01, xsub, ?_⟩
  have hdisc := disc_eq_weighted497 (B := Wfin498) (W := Wfin498)
    (X' := Xfin498) (1 : ZMod 25)
  have hfun : kernel455 stateDigit1_498.X' stateDigit1_498.W
        stateDigit1_498.gam i0 i1 xsub =
      (fun y : ↥Xfin498 => if (1 : ZMod 25) + (y : ZMod 25) ∈ Wfin498
        then (gamma497 Wfin498 Wfin498)⁻¹ else 0) := by
    funext y
    simp [kernel455, stateDigit1_498, gamma_Wfin498, hxsubdef]
  have heq : weightedExpect uniformWeight
        (kernel455 stateDigit1_498.X' stateDigit1_498.W
          stateDigit1_498.gam i0 i1 xsub) =
      Erdos787Analytic.Sub446Cor.discNorm442 Wfin498 Wfin498 Xfin498 {1} := by
    rw [hfun]
    exact hdisc.symm
  rw [heq, disc_eq_div497, inter_piece_card498, gamma_Wfin498,
    Xfin498_card]
  norm_num

/-- **Verdict: `RowGain497` is false** (`not_rowGain497_498`).
Instantiate the universal at `k = 2`, `N = 25`, the digit state
above (`Inv497` + `RowFail497` proved), and apply the cap
obstruction `no_succ498`: every `gam''` is `≤ 1` but the gain
clause at the successor's coordinate demands `> 1`. -/
theorem not_rowGain497_498 : ¬ RowGain497 := by
  haveI : NeZero (25 : ℕ) := ⟨by norm_num⟩
  intro hRow
  obtain ⟨j, X'', W'', B'', gam'', hb⟩ :=
    hRow Xfin498 (1 / 2) stateDigit1_498 inv_digit1_498 rowFail_digit1_498
  exact no_succ498 (by norm_num) (s := stateDigit1_498)
    (fun ℓ => rfl) ⟨j, X'', W'', B'', gam'', hb⟩

/-! ## §3. The `B'' = W_j` trick: a conditional successor

`trickState498 s j` replaces, at coordinate `j` only: `B_j ↦ W_j`,
`W_j ↦ W_j ∩ W_j`, `γ_j ↦ 1`, `X'` frozen (written as the update
with its own value), `m` unchanged. `succBundle_trick498` shows
this is a `SuccBundle497` successor under exactly the two extra
hypotheses `Inv497` does not supply: cap room
`γ_j (1 + δ) ≤ 1` and volume `γ_j²|X'_j| ≤ |W_j|`
(equivalently `γ_j|X'_j| ≤ |B_j|` when `γ_j = |W_j|/|B_j|` with
`|B_j| > 0`). -/

/-- Updating a function at `a` with its own value there is the
identity (so the frozen `X'` has update shape). -/
theorem update_eq_self498 {α β : Type*} [DecidableEq α] (f : α → β)
    (a : α) : Function.update f a (f a) = f := by
  funext x
  by_cases hx : x = a
  · subst hx
    rw [Function.update_self]
  · rw [Function.update_of_ne hx]

/-- The `B'' = W_j` trick state (coordinate `j`: `B ↦ W`,
`W ↦ W ∩ W`, `γ ↦ 1`, `X'` and `m` frozen). -/
def trickState498 {k N : ℕ} (s : State497 k N) (j : Fin k) :
    State497 k N :=
  ⟨Function.update s.X' j (s.X' j),
    Function.update s.W j (s.W j ∩ s.W j),
    Function.update s.B j (s.W j),
    Function.update s.gam j 1, s.m⟩

/-- **Conditional trivial successor** (`succBundle_trick498`):
under `Inv497`, cap room `γ_j (1 + δ) ≤ 1`, `W_j` nonempty, and
the volume `γ_j²|X'_j| ≤ |W_j|`, the explicit components of
`trickState498 s j` form a `SuccBundle497` successor at `j` with
gain parameter `δ` and volume exponent `2`
(`γ''_j = |W_j|/|W_j| = 1`). -/
theorem succBundle_trick498 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : State497 k N}
    (hsInv : Inv497 S α s) (j : Fin k) (δ : ℝ)
    (hgain1 : s.gam j * (1 + δ) ≤ 1) (hWne : (s.W j).Nonempty)
    (hvolB : (s.gam j) ^ 2 * ((s.X' j).card : ℝ) ≤ ((s.W j).card : ℝ)) :
    SuccBundle497 S s j
      (Function.update s.X' j (s.X' j))
      (Function.update s.W j (s.W j ∩ s.W j))
      (Function.update s.B j (s.W j))
      (Function.update s.gam j 1) δ 2 := by
  obtain ⟨-, -, hXS, hWS, hgpos, hg1, -, hratio, hBne⟩ := hsInv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- monotone
    intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, Function.update_self]
      exact hg1 j
    · rw [Function.update_of_ne hℓ]
  · -- gain
    rw [Function.update_self]
    exact hgain1
  · -- gam'' positive
    intro ℓ
    by_cases hℓ : ℓ = j
    · subst hℓ
      rw [Function.update_self]
      norm_num
    · rw [Function.update_of_ne hℓ]
      exact hgpos ℓ
  · -- gam'' ≤ 1
    intro ℓ
    by_cases hℓ : ℓ = j
    · subst hℓ
      rw [Function.update_self]
    · rw [Function.update_of_ne hℓ]
      exact hg1 ℓ
  · -- ratio preserved
    intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, Function.update_self, Function.update_self, Function.update_self,
        Finset.inter_self]
      have hc : ((s.W j).card : ℝ) ≠ 0 :=
        by exact_mod_cast (Finset.card_pos.mpr hWne).ne'
      exact (div_self hc).symm
    · rw [Function.update_of_ne hℓ, Function.update_of_ne hℓ,
        Function.update_of_ne hℓ]
      exact hratio ℓ
  · -- X'' update shape
    rw [Function.update_self]
  · -- W'' update shape
    rw [Function.update_self]
  · -- B'' update shape
    rw [Function.update_self]
  · -- gam'' update shape
    rw [Function.update_self]
  · -- X'' ⊆ S
    intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, Function.update_self]
      exact hXS j
    · rw [Function.update_of_ne hℓ]
      exact hXS ℓ
  · -- W'' doubled-from-S
    intro ℓ w hw
    by_cases hℓ : ℓ = j
    · rw [hℓ, Function.update_self] at hw
      exact hWS j w (Finset.mem_of_mem_inter_left hw)
    · rw [Function.update_of_ne hℓ] at hw
      exact hWS ℓ w hw
  · -- volume for |X''_j|
    rw [Function.update_self]
    calc (s.gam j) ^ 2 * ((s.X' j).card : ℝ)
        ≤ 1 * ((s.X' j).card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_one₀ (hgpos j).le (hg1 j)) (Nat.cast_nonneg _)
      _ = ((s.X' j).card : ℝ) := one_mul _
  · -- volume for |B''_j| = |W_j| (the extra hypothesis)
    rw [Function.update_self]
    exact hvolB
  · -- B'' nonempty
    intro ℓ
    by_cases hℓ : ℓ = j
    · subst hℓ
      rw [Function.update_self]
      exact hWne
    · rw [Function.update_of_ne hℓ]
      exact hBne ℓ

/-- `succBundle_trick498` in `trickState498` projection form. -/
theorem succBundle_trickState498 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s : State497 k N}
    (hsInv : Inv497 S α s) (j : Fin k) (δ : ℝ)
    (hgain1 : s.gam j * (1 + δ) ≤ 1) (hWne : (s.W j).Nonempty)
    (hvolB : (s.gam j) ^ 2 * ((s.X' j).card : ℝ) ≤ ((s.W j).card : ℝ)) :
    SuccBundle497 S s j (trickState498 s j).X' (trickState498 s j).W
      (trickState498 s j).B (trickState498 s j).gam δ 2 :=
  succBundle_trick498 hsInv j δ hgain1 hWne hvolB

/-- The trick fires at the pre-gauge digit state (`γ = 9/25 < 1`,
`B = univ`): gain `(9/25)(1 + dR497 2) ≤ 1` since `dR497 2 ≤ 1`,
volume `(9/25)²·9 ≤ 9`. One trick step at the failing coordinate
`j = 1` therefore *does* produce a `SuccBundle497` successor —
the obstruction is only that it freezes `X'`, `W` (§4). -/
theorem succ_trick_digit0_498 :
    SuccBundle497 Xfin498 stateDigit0_498 ⟨1, by norm_num⟩
      (trickState498 stateDigit0_498 ⟨1, by norm_num⟩).X'
      (trickState498 stateDigit0_498 ⟨1, by norm_num⟩).W
      (trickState498 stateDigit0_498 ⟨1, by norm_num⟩).B
      (trickState498 stateDigit0_498 ⟨1, by norm_num⟩).gam
      (dR497 2) 2 := by
  haveI : NeZero (25 : ℕ) := ⟨by norm_num⟩
  apply succBundle_trickState498 inv_digit0_498 _ (dR497 2)
  · show (9 / 25 : ℝ) * (1 + dR497 2) ≤ 1
    have hd : dR497 2 ≤ 1 := dR497_le_one (by norm_num)
    calc (9 / 25 : ℝ) * (1 + dR497 2) ≤ (9 / 25) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ 1 := by norm_num
  · show Wfin498.Nonempty
    exact ⟨0, zero_mem_Wfin498⟩
  · show ((9 / 25 : ℝ)) ^ 2 * ((Xfin498.card : ℝ)) ≤
      ((Wfin498.card : ℝ))
    rw [Xfin498_card, Wfin498_card]
    norm_num

/-! ## §4. The loop: the trick is the identity at `γ ≡ 1`, `B = W`

At a state already in the `B_j = W_j`, `γ_j = 1` gauge, every
component of `trickState498 s j` equals the corresponding
component of `s` (`X'` by `update_eq_self498`, `W` by
`Finset.inter_self`, `B` and `γ` by the gauge hypotheses): the
trick is the identity. Iterating it therefore never changes the
state, `RowFail497` persists forever, and `Term497` (which
requires `RowPass497`) never holds. -/

/-- **Fixed point** (`trickState498_eq_self_of_498`): if
`s.B j = s.W j` and `s.gam j = 1`, then `trickState498 s j = s`. -/
theorem trickState498_eq_self_of_498 {k N : ℕ} {s : State497 k N}
    {j : Fin k} (hB : s.B j = s.W j) (hg : s.gam j = 1) :
    trickState498 s j = s := by
  obtain ⟨X', W, B, gam, m⟩ := s
  have hBj : B j = W j := hB
  have hgj : gam j = 1 := hg
  have hXupd : Function.update X' j (X' j) = X' :=
    update_eq_self498 X' j
  have hWupd : Function.update W j (W j ∩ W j) = W := by
    rw [Finset.inter_self]
    exact update_eq_self498 W j
  have hBupd : Function.update B j (W j) = B := by
    rw [← hBj]
    exact update_eq_self498 B j
  have hGamupd : Function.update gam j (1 : ℝ) = gam := by
    rw [← hgj]
    exact update_eq_self498 gam j
  unfold trickState498
  rw [hXupd, hWupd, hBupd, hGamupd]

/-- Nonterminality from RowFail: `Term497` requires the Row pass,
contradicting a failing row. -/
theorem not_term_of_rowFail498 {k N : ℕ} {s : State497 k N}
    (h : RowFail497 s) : ¬ Term497 s := by
  intro hT
  obtain ⟨hrow, -, -⟩ := hT
  obtain ⟨i, j, hij, x, hx⟩ := h
  have hpass := hrow i j hij x
  linarith [hx, hpass]

/-- **Loop** (`trick_iterate_digit1_498`): iterating the trick at
any fixed coordinate `j` from the `γ ≡ 1` digit state never moves:
every iterate equals the state itself. -/
theorem trick_iterate_digit1_498 (j : Fin 2) (n : ℕ) :
    ((fun s => trickState498 s j)^[n] stateDigit1_498) =
      stateDigit1_498 := by
  have hfix : trickState498 stateDigit1_498 j = stateDigit1_498 :=
    trickState498_eq_self_of_498 rfl rfl
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply', ih, hfix]

/-- RowFail persists at every trick iterate. -/
theorem rowFail_trick_iterate_digit1_498 (j : Fin 2) (n : ℕ) :
    RowFail497 ((fun s => trickState498 s j)^[n] stateDigit1_498) := by
  rw [trick_iterate_digit1_498]
  exact rowFail_digit1_498

/-- Hence the trick iteration never reaches a terminal state:
the `B'' = W` "successor" loops forever at the saturated state,
with `X'`, `W` frozen and `γ ≡ 1` — no product gain is available
to any ledger argument. -/
theorem not_term_trick_iterate_digit1_498 (j : Fin 2) (n : ℕ) :
    ¬ Term497 ((fun s => trickState498 s j)^[n] stateDigit1_498) :=
  not_term_of_rowFail498 (rowFail_trick_iterate_digit1_498 j n)

#print axioms rowGain497_sub559_exact
#print axioms no_succ498
#print axioms inv_digit1_498
#print axioms rowFail_digit1_498
#print axioms not_rowGain497_498
#print axioms succBundle_trick498
#print axioms succ_trick_digit0_498
#print axioms trickState498_eq_self_of_498
#print axioms trick_iterate_digit1_498
#print axioms rowFail_trick_iterate_digit1_498
#print axioms not_term_trick_iterate_digit1_498

end
end Erdos787Analytic.Sub564Rowgainfalse
