import Erdos787Analytic.Sub512Uniform2
import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub366Bridge

/-!
# Sub488 (scratch): SSV maximality does not equidistribute — the exported
SSV/Produced fields do not imply `UniformInt252`, while `YTransfer253`
and the (analogue) weighted sum can hold at the same scaled loss

Scratch only: `C:\Temp\opencode\sub488_ssv.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub488_ssv.lean` (retry once).
No `sorry` / `native_decide`.

## Verdict (details in the `.md`)

* **No maximality is exported.** `SSV46FirstConclusion` (TuranConflict:
  645-648, spec §0) exports only `∃ X' ⊆ V`, a size bound and doubling.
  `ProducedTuple209` (Sub209:598-617, spec §0) exports for `Xp`/`X''`
  only: subsets, doubling, *diagonal* avoidance `∀ a ∈ Xp, a + a ∉ Y`,
  halving, Freiman iso and the `N` range. There is no sum-freeness wrt
  `Y`, no maximality, and no equidistribution field for `X1`, `Xp` or
  `X''`. Maximality lives inside the greedy proofs (`exists_maximal_
  sumfree253` style partners, §0 `maximal_partner488`) and at most
  counts *`Y`-pairs* `#{x ∈ A∖S} ≤ yPairCount A Y`; by Sub497
  (`yPair_not_good484`) those pairs are disjoint from the good
  `2S`-pairs `intPairCount` counts, so maximality counting points the
  wrong way for `UniformInt252`.
* **Finite separation (scaled constants).** With
  `L = {5,6,7,8}`, `V = 30 + {0,1,3,4,9,10,12,13}` (Stanley₃),
  `X = Xp = X'' = Y0 = L ∪ V`, `Y = X ∪ (L+V)`, `kf = 9`, `Dd = 5`,
  `N = 1001`, `f = cast`: the scaled `FiniteProduced488` package (§2,
  `Threshold488` = `ThresholdData` fields at small `kf` analogue:
  `X ⊆ Y`, `0 ∉ Y`, `hno` at `kf = 9`, near-ambient `|Y| ≤ 3|X|`,
  `(Y∖X).card ≤ d ≤ |Y|−|X|`; the raw-scale fields `3kf ≤ |X|`,
  `hkbig`, `oneThirteenthThreshold` are replaced by `kf ≤ |X|`) holds,
  and at the *same* loss `8`:
  `¬ UniformInt252 X 8` (witness `A = X`: `|X|² = 144 > 8·16`,
  `intPairCount X X = 16`, §3) while `YTransfer253 X Y 8` holds
  (every `Y`-pair in `A ⊆ X` is mixed `L×V`, so
  `yPair ≤ 2|A∩L||A∩V| ≤ 8·intPairCount`, §3) and the analogue
  weighted sum `FiniteWeighted488 r` (`1 ≤ r`, `τ₁ = tau1Canon S = 2/3`,
  analogue `K = 5`) holds for every `r` by the diagonal bound
  `pairEnergy ≥ |Ext|` (§4). Python brute force over all `2^12`
  subsets: worst `UniformInt` ratio `10`, worst `YTransfer` ratio `4`
  (at `A = X`), `intPairCount X V = |V| = 8`, `yPairCount V Y = 0`.
* **Literal small-`kf` caveat (proved, §5):** `WeightedAt 9` holds
  *vacuously*: `ThresholdData.hkbig` (`115200·C₁² ≤ kf`) is false at
  `kf = 9`, so no literal threshold data exists there. Hence the
  weighted check above is necessarily with analogue parameters.
* **Asymptotic caveat (in the `.md`, not a theorem here):** the finite
  separation uses `kf_an = 9 > |V| = 8`, so `hno` never sees a
  `V`-internal `kf`-subset and `yPairCount V Y = 0` is consistent.
  At produced scale `kf ≪ |X''|` (in-tree Sub501:
  `(Dd kf)^198 < |X''|`), so a produced Stanley-shaped
  `V ⊆ X''` with `|V| ≥ 4kf` would force
  `yPairCount V Y ≥ |V|²/(4kf)` (Sub253/Sub497
  `yPair_lower484`), hence `YTransfer` ratio `≥ |V|/(4kf)` — there
  the separation collapses and *both* `UniformInt252` and
  `YTransfer253` at loss `≪ |V|/kf` would fail. Realisability of
  such a `V` inside a literal produced tuple (near-ambient
  `1 + kf^-29`, `hno`, doubling, diagonal, `hp1`) is *not* decided
  by this finite analogue; what is decided is that the exported
  SSV/Produced fields, at scaled constants, do not imply
  `UniformInt252`, and maximality/equidistribution is not among
  the exported consequences.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub516Ssv

set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

/-! ## §0. Verbatim specs: no maximality / sum-freeness is exported -/

/-- **Verbatim `SSV46FirstConclusion`** (TuranConflict:645-648): only
existence of `X' ⊆ V` with a size bound and doubling. No maximality,
no sum-freeness wrt any `Y`, no equidistribution field. -/
theorem ssv46_spec488 {V : Finset ℤ} {k : ℕ} :
    SSV46FirstConclusion V k ↔
      ∃ X' ⊆ V, (V.card : ℝ) / (4 * (3 * (k : ℝ) / 2)) ≤ (X'.card : ℝ)
        ∧ (((X' + X').card) : ℝ)
            ≤ (2 ^ 36 * (3 * (k : ℝ) / 2) ^ 13) * (X'.card : ℝ) :=
  Iff.rfl

/-- **`SSV46FirstConclusion_of_no_k_sumfree`** (TuranConflict:6423-6429),
aliased: from `hno` ("no `k`-sumfree subset of `V` wrt `Y`") only the
size+doubling conclusion above is exported. -/
theorem ssv46_of_no_k_sumfree488 {k : ℕ} (hk : 0 < k) {V Y : Finset ℤ}
    (hV : 3 * k ≤ V.card)
    (hno : ∀ K ⊆ V, K.card = k →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hY : Y.card ≤ 2 * V.card) :
    SSV46FirstConclusion V k :=
  SSV46FirstConclusion_of_no_k_sumfree hk hV hno hY

/-- **Verbatim `ProducedTuple209`** (Sub209Hp1Prod:598-617), as an
Iff spec: for `Xp`/`X''` the fields are subsets, doubling, diagonal
avoidance `∀ a ∈ Xp, a + a ∉ Y` (not distinct-pair sum-freeness),
`Xp.Nonempty`, halving, Freiman iso, `N` range — nothing maximal,
nothing equidistributed. -/
theorem produced_spec488 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N} :
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f ↔
      Sub39FinalAssembly.ThresholdData kf X Y d ∧
      oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) ∧
      Y0 ⊆ Y ∧
      (∀ y ∈ Y0, y + y ∉ Y) ∧
      Xp ⊆ Y0 ∩ X ∧
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) ∧
      (∀ a ∈ Xp, a + a ∉ Y) ∧
      Xp.Nonempty ∧
      oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
          * (Xp.card : ℝ) ∧
      X'' ⊆ Xp ∧
      ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f ∧
      4 * (2 • Xp - 2 • Xp).card < N ∧
      N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
      ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) ∧
      Odd N :=
  Iff.rfl

/-- **Maximality gives `Y`-partners (what maximality actually says)**:
a card-maximal `Y`-sum-free `S ⊆ A` (Sub253
`exists_maximal_sumfree253`) blocks every `x ∈ A ∖ S` by a partner
`s ∈ S` with `x + s ∈ Y`, hence `|A ∖ S| ≤ yPairCount253 A Y`:
`|A∖S|` ordered *`Y`-pairs*, counted by `yPairCount253`, not by
`intPairCount`. (Sub497 `yPair_not_good484`: at produced tuples such
pairs are never good `2S`-pairs.) -/
theorem maximal_partner488 {A Y : Finset ℤ} :
    ∃ S ⊆ A, Sub253UniformHno.SumFreeY253 Y S
      ∧ (∀ x ∈ A, x ∉ S → ∃ s ∈ S, x + s ∈ Y)
      ∧ ((A \ S).card : ℝ) ≤ Sub253UniformHno.yPairCount253 A Y := by
  classical
  obtain ⟨S, hSsub, hSfree, _hSmax, hScross⟩ :=
    Sub253UniformHno.exists_maximal_sumfree253 (A := A) (Y := Y)
  refine ⟨S, hSsub, hSfree, hScross, ?_⟩
  have hpartner : ∀ x ∈ A \ S, ∃ s ∈ S, x + s ∈ Y := by
    intro x hx
    exact hScross x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  have hpartner' : ∀ x : ℤ, ∃ s : ℤ, x ∈ A \ S → s ∈ S ∧ x + s ∈ Y := by
    intro x
    by_cases hx : x ∈ A \ S
    · obtain ⟨s, hsS, hsum⟩ := hpartner x hx
      exact ⟨s, fun _ => ⟨hsS, hsum⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose σ hσ using hpartner'
  have hσS : ∀ x ∈ A \ S, σ x ∈ S := fun x hx => (hσ x hx).1
  have hσsum : ∀ x ∈ A \ S, x + σ x ∈ Y := fun x hx => (hσ x hx).2
  have hcard : (A \ S).card
      ≤ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card := by
    apply Finset.card_le_card_of_injOn (f := fun x : ℤ => (x, σ x))
    · intro x hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have hσxS : σ x ∈ S := hσS x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hxA, hSsub hσxS⟩, ?_, hσsum x hx⟩
      intro hEq
      exact hxS (by rw [hEq]; exact hσxS)
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  unfold Sub253UniformHno.yPairCount253
  exact_mod_cast hcard

/-! ## §1. The finite instance -/

/-- Low interval block `L = {5,6,7,8}`. -/
def L488 : Finset ℤ := {5, 6, 7, 8}

/-- Top block `V = 30 + Stanley₃`, `Stanley₃ = {0,1,3,4,9,10,12,13}`
(base-3 digits `0/1`; 3-AP-free, python/decide-checked in `intPair`
count below via the filter card). -/
def V488 : Finset ℤ := {30, 31, 33, 34, 39, 40, 42, 43}

/-- The host/threshold set `X = L ∪ V` (12 elements). -/
def X488 : Finset ℤ := L488 ∪ V488

/-- The ambient `Y = X ∪ (L+V)`: mixed sums `[35,51]`, disjoint from
`L+L ⊆ [10,16]`, from `V+V ⊆ [60,86]` and from all doubles `2X`
(diagonal avoidance), containing `X` (25 elements). -/
def Y488 : Finset ℤ := X488 ∪ ((L488 ×ˢ V488).image (fun p => p.1 + p.2))

/-- Embedding `f : ℤ → ZMod 1001`, the cast map. -/
def f488 : ℤ → ZMod 1001 := fun x => (x : ZMod 1001)

/-- `S = X''.image f` in `ZMod 1001`. -/
def S488 : Finset (ZMod 1001) := X488.image f488

theorem mem_L488 {x : ℤ} : x ∈ L488 ↔ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
  simp [L488]

theorem mem_V488 {x : ℤ} :
    x ∈ V488 ↔ x = 30 ∨ x = 31 ∨ x = 33 ∨ x = 34 ∨ x = 39 ∨ x = 40
      ∨ x = 42 ∨ x = 43 := by
  simp [V488]

theorem mem_X488 {x : ℤ} : x ∈ X488 ↔ x ∈ L488 ∨ x ∈ V488 := by
  simp [X488]

theorem L488_le {x : ℤ} (hx : x ∈ L488) : 5 ≤ x := by
  rw [mem_L488] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

theorem L488_ge {x : ℤ} (hx : x ∈ L488) : x ≤ 8 := by
  rw [mem_L488] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

theorem V488_le {x : ℤ} (hx : x ∈ V488) : 30 ≤ x := by
  rw [mem_V488] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem V488_ge {x : ℤ} (hx : x ∈ V488) : x ≤ 43 := by
  rw [mem_V488] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem X488_bounds {x : ℤ} (hx : x ∈ X488) : 5 ≤ x ∧ x ≤ 43 := by
  rw [mem_X488] at hx
  rcases hx with h | h
  · exact ⟨L488_le h, le_trans (L488_ge h) (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) (V488_le h), V488_ge h⟩

/-- Every element of `Y` is `≤ 8` (the `L` block) or in `[30, 51]`
(`V` block and mixed sums). In particular `Y` has no element in
`[10,16]` (the `L+L` sums) or `≥ 60` (the `V+V` sums). -/
theorem Y488_bounds {t : ℤ} (ht : t ∈ Y488) : t ≤ 8 ∨ (30 ≤ t ∧ t ≤ 51) := by
  rcases Finset.mem_union.mp ht with hX | hLV
  · rw [mem_X488] at hX
    rcases hX with h | h
    · exact Or.inl (L488_ge h)
    · exact Or.inr ⟨V488_le h, le_trans (V488_ge h) (by norm_num)⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hLV
    rw [Finset.mem_product] at hp
    exact Or.inr ⟨by have := L488_le hp.1; have := V488_le hp.2; omega,
      by have := L488_ge hp.1; have := V488_ge hp.2; omega⟩

theorem Y488_ge {t : ℤ} (ht : t ∈ Y488) : 5 ≤ t := by
  rcases Finset.mem_union.mp ht with hX | hLV
  · exact (X488_bounds hX).1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hLV
    rw [Finset.mem_product] at hp
    have := L488_le hp.1
    have := V488_le hp.2
    omega

theorem L488_card : L488.card = 4 := by decide

theorem V488_card : V488.card = 8 := by decide

theorem X488_card : X488.card = 12 := by decide

theorem Y488_card : Y488.card = 25 := by decide

theorem Ydiff_card : (Y488 \ X488).card = 13 := by decide

theorem Xadd_card : (X488 + X488).card = 50 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem Xdiff2_card : (2 • X488 - 2 • X488).card = 153 := by decide

/-- Diagonal avoidance at `X` (the produced `Xp` field): every
double `2x`, `x ∈ X`, lies outside `Y`. -/
theorem diag488 : ∀ x ∈ X488, x + x ∉ Y488 := by
  intro x hx hmem
  have hb := Y488_bounds hmem
  rw [mem_X488] at hx
  rcases hx with h | h
  · have h1 := L488_le h
    have h2 := L488_ge h
    rcases hb with hb | hb <;> omega
  · have h1 := V488_le h
    have h2 := V488_ge h
    rcases hb with hb | hb <;> omega

/-! ## §2. Scaled `FiniteProduced488` -/

/-- **`Threshold488`**: the `ThresholdData` fields at the small
`kf` analogue `kf = 9`: `0 < kf`, `X ⊆ Y`, `0 ∉ Y`, `kf ≤ |X|`
(replacing `3kf ≤ |X|` and the raw field), `0 < |Y|`, `hno` at
`kf = 9`, near-ambient at scaled constant `3` (literal: `1 + kf^-29`),
`(Y∖X).card ≤ d`, `d ≤ |Y| − |X|`. -/
def Threshold488 (X Y : Finset ℤ) (d : ℕ) : Prop :=
  0 < 9 ∧ X ⊆ Y ∧ (0 : ℤ) ∉ Y ∧ 9 ≤ X.card ∧ 0 < Y.card ∧
    (∀ K ⊆ X, K.card = 9 →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
    ((Y.card : ℝ) ≤ 3 * (X.card : ℝ)) ∧
    (Y \ X).card ≤ d ∧
    ((d : ℝ) ≤ (Y.card : ℝ) - (X.card : ℝ)) ∧
    ((9 : ℝ) ≤ (X.card : ℝ))

/-- **`hno` at `kf = 9`**: every 9-subset of `X` meets both blocks
(`|L| = 4 < 9`, `|V| = 8 < 9`), hence contains a mixed pair
`λ + ν ∈ L + V ⊆ Y`. Note `9 > |V|`: `hno` never sees a
`V`-internal subset — the exact finite-scale feature that produced
scale excludes (see `.md`). -/
theorem hno488 : ∀ K ⊆ X488, K.card = 9 →
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y488 := by
  intro K hKX hKcard
  obtain ⟨l, hlK, hlV⟩ : ∃ x ∈ K, x ∉ V488 := by
    by_contra h
    push Not at h
    have hle := Finset.card_le_card h
    rw [hKcard, V488_card] at hle
    omega
  obtain ⟨v, hvK, hvL⟩ : ∃ x ∈ K, x ∉ L488 := by
    by_contra h
    push Not at h
    have hle := Finset.card_le_card h
    rw [hKcard, L488_card] at hle
    omega
  have hlX : l ∈ X488 := hKX hlK
  have hvX : v ∈ X488 := hKX hvK
  rw [mem_X488] at hlX hvX
  have hlL : l ∈ L488 := by
    rcases hlX with h | h
    · exact h
    · exact absurd h hlV
  have hvV : v ∈ V488 := by
    rcases hvX with h | h
    · exact absurd h hvL
    · exact h
  have hne : l ≠ v := by
    have h1 := L488_ge hlL
    have h2 := V488_le hvV
    omega
  refine ⟨l, hlK, v, hvK, hne, ?_⟩
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(l, v), Finset.mem_product.mpr ⟨hlL, hvV⟩, rfl⟩

/-- **`FiniteProduced488`**: `ProducedTuple209` at the scaled
constants `X = Y0 = Xp = X'' = X488`, `kf = 9`, `Dd = 5`, `N = 1001`,
`f = cast`, with the raw/threshold scale fields replaced by
`9 ≤ |X|` (see `Threshold488`). -/
def FiniteProduced488 : Prop :=
  Threshold488 X488 Y488 13 ∧
  X488 ⊆ Y488 ∧
  (∀ y ∈ X488, y + y ∉ Y488) ∧
  X488 ⊆ X488 ∩ X488 ∧
  ((X488 + X488).card : ℝ) ≤ 5 * (X488.card : ℝ) ∧
  (∀ a ∈ X488, a + a ∉ Y488) ∧
  X488.Nonempty ∧
  ((9 : ℝ) ≤ (X488.card : ℝ)) ∧
  X488 ⊆ X488 ∧
  ((X488.card : ℝ) / 2 ≤ (X488.card : ℝ)) ∧
  IsAddFreimanIso 2 (↑X488 : Set ℤ) (↑(X488.image f488) : Set (ZMod 1001)) f488 ∧
  4 * (2 • X488 - 2 • X488).card < 1001 ∧
  1001 ≤ 8 * (2 • X488 - 2 • X488).card + 1 ∧
  ((1001 : ℝ) ≤ 8 * 5 ^ 4 * (X488.card : ℝ) + 1) ∧
  Odd 1001

theorem freiman488 :
    IsAddFreimanIso 2 (↑X488 : Set ℤ) (↑(X488.image f488) : Set (ZMod 1001))
      f488 := by
  apply Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval
    (S := X488) (N := 1001) (lo := 5) (hi := 43)
  · intro x hx
    exact X488_bounds hx
  · norm_num

theorem threshold488_proved : Threshold488 X488 Y488 13 := by
  refine ⟨by norm_num, Finset.subset_union_left, ?_, ?_, ?_, hno488, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := Y488_ge h0
    omega
  · rw [X488_card]
    norm_num
  · rw [Y488_card]
    norm_num
  · rw [Y488_card, X488_card]
    norm_num
  · rw [Ydiff_card]
  · rw [Y488_card, X488_card]
    norm_num
  · rw [X488_card]
    norm_num

theorem finiteProduced488_proved : FiniteProduced488 := by
  refine ⟨threshold488_proved, Finset.subset_union_left, diag488,
    Finset.Subset.refl _, ?_, diag488, ?_, ?_, Finset.Subset.refl _, ?_,
    freiman488, ?_, ?_, ?_, ⟨500, by norm_num⟩⟩
  · rw [Xadd_card, X488_card]
    norm_num
  · exact ⟨5, by rw [mem_X488]; exact Or.inl (by rw [mem_L488]; exact Or.inl rfl)⟩
  · rw [X488_card]; norm_num
  · rw [X488_card]; norm_num
  · rw [Xdiff2_card]; norm_num
  · rw [Xdiff2_card]; norm_num
  · rw [X488_card]; norm_num

/-! ## §3. Separation at loss `8`: `¬UniformInt252` ∧ `YTransfer253` -/

/-- `intPairCount X X = 16`: the `L`-block contributes its 8
same-parity pairs, the Stanley block only its 8 diagonal pairs,
mixed pairs have no midpoint in `X` (filter card computed directly). -/
theorem intPair488_self : Sub252MainTerm.intPairCount X488 X488 = 16 := by
  have hnat : ((X488 ×ˢ X488).filter
        (fun p => p.1 + p.2 ∈ X488.image (fun z => z + z))).card = 16 := by
    decide
  unfold Sub252MainTerm.intPairCount
  rw [hnat]
  norm_num

/-- **Failure of `UniformInt252 X 8`** (witness `A = X`):
`|X|² = 144 > 8 · 16 = 128`. -/
theorem not_uniformInt488 : ¬ Sub252MainTerm.UniformInt252 X488 8 := by
  intro hU
  have h := hU X488 (Finset.Subset.refl _)
  rw [intPair488_self, X488_card] at h
  norm_num at h

/-- **`YTransfer253 X Y 8` holds**: every `Y`-pair in `A ⊆ X` is a
mixed `L×V` pair (both-`L` sums lie in `[10,16]`, both-`V` sums are
`≥ 60`, both outside `Y`), so
`yPairCount253 A Y ≤ 2|A∩L||A∩V| ≤ 8|A∩V| ≤ 8·intPairCount X A`,
using `|A∩L| ≤ 4` and `|A| ≤ intPairCount X A` (diagonal pairs). -/
theorem yTransfer488 : Sub253UniformHno.YTransfer253 X488 Y488 8 := by
  intro A hA
  have hsub : (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y488)
      ⊆ ((A ∩ L488) ×ˢ (A ∩ V488)) ∪ ((A ∩ V488) ×ˢ (A ∩ L488)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpAA, _hne, hsum⟩ := hp
    rw [Finset.mem_product] at hpAA
    have haX : p.1 ∈ X488 := hA hpAA.1
    have hbX : p.2 ∈ X488 := hA hpAA.2
    rw [mem_X488] at haX hbX
    have hb := Y488_bounds hsum
    rcases haX with ha | ha <;> rcases hbX with hb' | hb'
    · exfalso
      have h1 := L488_le ha
      have h2 := L488_ge ha
      have h3 := L488_le hb'
      have h4 := L488_ge hb'
      rcases hb with hb | hb <;> omega
    · apply Finset.mem_union_left
      rw [Finset.mem_product]
      exact ⟨Finset.mem_inter.mpr ⟨hpAA.1, ha⟩, Finset.mem_inter.mpr ⟨hpAA.2, hb'⟩⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_product]
      exact ⟨Finset.mem_inter.mpr ⟨hpAA.1, ha⟩, Finset.mem_inter.mpr ⟨hpAA.2, hb'⟩⟩
    · exfalso
      have h1 := V488_le ha
      have h2 := V488_le hb'
      rcases hb with hb | hb <;> omega
  have hycard : Sub253UniformHno.yPairCount253 A Y488
      ≤ 2 * ((A ∩ L488).card : ℝ) * ((A ∩ V488).card : ℝ) := by
    have h1 : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y488)).card
        ≤ (((A ∩ L488) ×ˢ (A ∩ V488)) ∪ ((A ∩ V488) ×ˢ (A ∩ L488))).card :=
      Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((A ∩ L488) ×ˢ (A ∩ V488))
      ((A ∩ V488) ×ˢ (A ∩ L488))
    rw [Finset.card_product, Finset.card_product] at h2
    have hnat : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y488)).card
        ≤ 2 * ((A ∩ L488).card * (A ∩ V488).card) := by
      have h3 : (A ∩ L488).card * (A ∩ V488).card
          + (A ∩ V488).card * (A ∩ L488).card
        = 2 * ((A ∩ L488).card * (A ∩ V488).card) := by ring
      omega
    unfold Sub253UniformHno.yPairCount253
    have hcast : (((A ×ˢ A).filter
          (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y488)).card : ℝ)
        ≤ ((2 * ((A ∩ L488).card * (A ∩ V488).card) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith [hcast]
  have hu : (A ∩ L488).card ≤ 4 := by
    have h : (A ∩ L488).card ≤ L488.card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [L488_card] at h
    exact h
  have hv_int : ((A ∩ V488).card : ℝ)
      ≤ Sub252MainTerm.intPairCount X488 A := by
    have h1 : (A.card : ℝ) ≤ Sub252MainTerm.intPairCount X488 A :=
      Sub253UniformHno.card_le_intPairCount253 hA
    have h2 : (A ∩ V488).card ≤ A.card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2R : ((A ∩ V488).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h2
    linarith [h1, h2R]
  have huR : ((A ∩ L488).card : ℝ) ≤ 4 := by exact_mod_cast hu
  have hvnn : (0 : ℝ) ≤ ((A ∩ V488).card : ℝ) := Nat.cast_nonneg _
  calc Sub253UniformHno.yPairCount253 A Y488
      ≤ 2 * ((A ∩ L488).card : ℝ) * ((A ∩ V488).card : ℝ) := hycard
    _ ≤ 8 * ((A ∩ V488).card : ℝ) := by
        have hmul := mul_nonneg hvnn (show (0 : ℝ) ≤ 4 - ((A ∩ L488).card : ℝ)
          by linarith [huR])
        nlinarith [hmul]
    _ ≤ 8 * Sub252MainTerm.intPairCount X488 A :=
        mul_le_mul_of_nonneg_left hv_int (by norm_num)

/-- The separation at the same scaled loss `8`, packaged. -/
theorem separation488 :
    FiniteProduced488 ∧ ¬ Sub252MainTerm.UniformInt252 X488 8
      ∧ Sub253UniformHno.YTransfer253 X488 Y488 8 :=
  ⟨finiteProduced488_proved, not_uniformInt488, yTransfer488⟩

/-! ## §4. Weighted-sum analogue at the finite tuple -/

theorem S488_card : S488.card = 12 := by
  have h := Sub13Freiman.card_image_eq_card_of_freimanIso freiman488
    (Set.Subset.refl _)
  rw [X488_card] at h
  exact h

/-- `midRepSum44 S = 16` (the `intPairCount X X` triple count,
transported along the Freiman iso). Hence
`tau1Canon S = 16 / (2·12) = 2/3`. -/
theorem midRep488 : Sub44Propagation.midRepSum44 S488 = 16 := by
  have hnat : (∑ z ∈ X488,
        ((X488 ×ˢ X488).filter (fun p => p.1 + p.2 = z + z)).card) = 16 := by
    decide
  have h := Sub166AssemblyScale.midRepSum44_image_freiman_166 freiman488
  show Sub44Propagation.midRepSum44 (X488.image f488) = 16
  rw [h, ← Nat.cast_sum, hnat]
  norm_num

theorem tau1Canon488 : Sub57FinalAssembly.tau1Canon S488 = 2 / 3 := by
  unfold Sub57FinalAssembly.tau1Canon
  rw [midRep488, S488_card]
  norm_num

/-- Diagonal bound: `pairEnergy38 S r y ≥ |Ext(y)|` (the pairs
`(a,a)`, `a ∈ Ext(y) ⊆ S`, are compatible). -/
theorem pairEnergy_ge_ext488 (r : ℕ) (y : Fin r → ZMod 1001) :
    (Sub38ExtensionEnergy.extSet38 S488 r y).card
      ≤ Sub38ExtensionEnergy.pairEnergy38 S488 r y := by
  unfold Sub38ExtensionEnergy.pairEnergy38
  apply Finset.card_le_card_of_injOn (f := fun a : ZMod 1001 => (a, a))
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, ha⟩,
      ⟨a, Sub38ExtensionEnergy.extSet38_subset S488 r y ha, rfl⟩⟩
  · intro a _ b _ hab
    exact congrArg Prod.fst hab

theorem extCard_pos_of_mem_good488 {r : ℕ} (hr : 1 ≤ r) {y : Fin r → ZMod 1001}
    (hy : y ∈ goodPrefixes S488 (Sub44Propagation.tau44
      (Sub57FinalAssembly.tau1Canon S488) 5) r) :
    0 < (Sub38ExtensionEnergy.extSet38 S488 r y).card := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [goodPrefixes_succ] at hy
  obtain ⟨_, hτ⟩ := Finset.mem_filter.mp hy
  rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38] at hτ
  have hτpos : (0 : ℝ) < Sub44Propagation.tau44
      (Sub57FinalAssembly.tau1Canon S488) 5 (r' + 1) :=
    Sub44Propagation.tau44_pos (by rw [tau1Canon488]; norm_num) (by norm_num) _
  have hpos : (0 : ℝ)
      < ((Sub38ExtensionEnergy.extSet38 S488 (r' + 1) y).card : ℝ) :=
    lt_of_lt_of_le hτpos hτ
  exact_mod_cast hpos

/-- **`FiniteWeighted488 r`**: the `WeightedAt` conclusion sum at
this tuple with analogue parameters (`K = 5`, literal
`tau1Canon`): for `1 ≤ r < 9`,
`(2·tau44(τ₁,5,r+1))·|goodPrefixes_r| ≤ Σ_{y} pairEnergy/|Ext|`,
the exact shape of `Sub366Bridge.WeightedAt` (TuranConflict/Sub366:
144-157) at `S = X488.image f488`. -/
def FiniteWeighted488 (r : ℕ) : Prop :=
  (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S488) 5 (r + 1))
    * ((goodPrefixes S488 (Sub44Propagation.tau44
        (Sub57FinalAssembly.tau1Canon S488) 5) r).card : ℝ)
  ≤ ∑ y ∈ goodPrefixes S488 (Sub44Propagation.tau44
        (Sub57FinalAssembly.tau1Canon S488) 5) r,
      ((Sub38ExtensionEnergy.pairEnergy38 S488 r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S488 r y).card : ℝ)

/-- **Weighted-sum check (all `1 ≤ r`)**: each summand is `≥ 1` by
the diagonal bound (`extCard ≥ τ(r) > 0` on good prefixes), so the
sum is `≥ |goodPrefixes_r|`; the prefactor
`2·tau44(2/3,5,r+1) = (4/3)/10^r ≤ 1`. (At this finite scale
`τ₁ = 2/3 ≤ K = 5`, so the check is in the trivial regime; at
produced scale `τ₁ ≍ |S|/(16 e^{363kf})` via `hp1` is not.) -/
theorem finiteWeighted488 {r : ℕ} (hr : 1 ≤ r) : FiniteWeighted488 r := by
  unfold FiniteWeighted488
  set GP := goodPrefixes S488 (Sub44Propagation.tau44
    (Sub57FinalAssembly.tau1Canon S488) 5) r with hGPdef
  have hterm : ∀ y ∈ GP, (1 : ℝ)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S488 r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S488 r y).card : ℝ) := by
    intro y hy
    have hpos : 0 < (Sub38ExtensionEnergy.extSet38 S488 r y).card :=
      extCard_pos_of_mem_good488 hr hy
    rw [one_le_div (by exact_mod_cast hpos :
      (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S488 r y).card : ℝ))]
    exact_mod_cast pairEnergy_ge_ext488 r y
  have hsum : (GP.card : ℝ)
      ≤ ∑ y ∈ GP, ((Sub38ExtensionEnergy.pairEnergy38 S488 r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S488 r y).card : ℝ) := by
    have hcard1 : (GP.card : ℝ) = ∑ _y ∈ GP, (1 : ℝ) := by simp
    rw [hcard1]
    exact Finset.sum_le_sum hterm
  have hfac : 2 * Sub44Propagation.tau44
      (Sub57FinalAssembly.tau1Canon S488) 5 (r + 1) ≤ 1 := by
    rw [tau1Canon488]
    unfold Sub44Propagation.tau44
    simp only [Nat.add_sub_cancel]
    rw [show (2 : ℝ) * 5 = 10 by norm_num]
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ r := by
      calc (10 : ℝ) = (10 : ℝ) ^ 1 := by norm_num
        _ ≤ (10 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    have hdiv : (2 / 3 : ℝ) / (10 : ℝ) ^ r ≤ (2 / 3 : ℝ) / 10 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h10
    have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at hmul ⊢
    linarith [hmul]
  calc (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S488) 5 (r + 1))
        * (GP.card : ℝ)
      ≤ 1 * (GP.card : ℝ) :=
        mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
    _ = (GP.card : ℝ) := one_mul _
    _ ≤ ∑ y ∈ GP, ((Sub38ExtensionEnergy.pairEnergy38 S488 r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S488 r y).card : ℝ) := hsum

/-! ## §5. Literal `WeightedAt 9` is vacuous -/

/-- **`WeightedAt 9` holds vacuously**: `ThresholdData.hkbig`
requires `115200 · (2^36 (3/2)^13)^2 ≤ (9 : ℝ)`, which is false, so
the `∀`-statement has no inputs at `kf = 9`. (The analogue check in
§4 is therefore the meaningful finite statement.) -/
theorem weightedAt_nine488 : Sub366Bridge.WeightedAt 9 := by
  intro X Y d hdata _hthrX _Y0 _Xp _hY0Y _hY0diag _hXpsub _hdouble _hXpdiag
    _hXpne _hthrXp _N _instN _X'' _f _hXsub _hhalf _hf _hNgt _hNle _hNbound
    _hNodd _r _hr1 _hr9
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hkbig⟩ := hdata
  exfalso
  have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
          mul_le_mul h2 h1 zero_le_one (le_trans zero_le_one h2)
  have h4 : (1 : ℝ) ≤ ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 :=
    one_le_pow₀ h3
  have h5 : (115200 : ℝ) * 1
      ≤ 115200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  push_cast at hkbig
  linarith [hkbig, h5]

end Erdos787Analytic.Sub516Ssv

#print axioms Erdos787Analytic.Sub516Ssv.ssv46_spec488
#print axioms Erdos787Analytic.Sub516Ssv.ssv46_of_no_k_sumfree488
#print axioms Erdos787Analytic.Sub516Ssv.produced_spec488
#print axioms Erdos787Analytic.Sub516Ssv.maximal_partner488
#print axioms Erdos787Analytic.Sub516Ssv.hno488
#print axioms Erdos787Analytic.Sub516Ssv.finiteProduced488_proved
#print axioms Erdos787Analytic.Sub516Ssv.not_uniformInt488
#print axioms Erdos787Analytic.Sub516Ssv.yTransfer488
#print axioms Erdos787Analytic.Sub516Ssv.separation488
#print axioms Erdos787Analytic.Sub516Ssv.tau1Canon488
#print axioms Erdos787Analytic.Sub516Ssv.finiteWeighted488
#print axioms Erdos787Analytic.Sub516Ssv.weightedAt_nine488
