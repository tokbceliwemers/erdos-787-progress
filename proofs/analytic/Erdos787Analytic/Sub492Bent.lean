import Erdos787Analytic.Sub487Rowl2
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub449OutSpan
import Erdos787Analytic.Sub456OutSpan
import Erdos787Analytic.Sub463LayerCake

/-!
# Sub483 — bent-family level-set repair attempt (scratch)

Scratch only: `C:\Temp\opencode\sub483_bent.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub492Bent`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub483_bent.lean` (retry once). No `sorry`.

Context: Sub487Rowl2 bent family `G482 t`, `B482`, `W482`, `X482 = B∖W`,
`T482={0}`, `discNorm442=0`, `g(0)=0`, centred energy `0`, out-of-span
`‖rel_W‖≤2^{-t}`.  Gap: `T={0}` vs trim carrier size for large `t`.

This file first computes `g = rowMean460` exactly on `W`
(`g(0)=0`, `g(x)=1` for `x∈W∖{0}`), hence the level set
`{x∈W : g(x) < 1-1/9216}` is `{0}` again, computes
`discNorm442`, scaled deviation, `inSum448/inSum452` (centred part `0`,
`rel_B` part `1`, total norm `1`), and proves:
* no nonempty `T⊆W` with pointwise `g<1-1/9216` has upper scaled
  deviation `1+εs ≤ scaledDisc455` (`εs>0`) — so the bent family does
  **not** repair Sub485Prodcond's `ProdCond482` hypotheses;
* the sharp `OutSpanDev452` (Sub454) conclusion fails for every
  `T⊆W` at its exact densities (max RHS `= ε ≤ Δ ≤ 1/2 < 1 = ‖inSum‖`);
* nevertheless under the *absolute*-deviation + prompt (non-sharp)
  in-span bound variant (`GainAbs483` below, mirroring
  `ProdCond482` with `εs ≤ |scaledDisc-1|`), the level set at `t=6`
  satisfies every hypothesis (size included: `2^{-12} ≫ 1/92160000`)
  but every active `‖rel_W‖² ≤ 2^{-12} < 1/1024`, so `GainAbs483`
  is false (`not_gainAbs483`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub487Rowl2
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub463LayerCake
open Erdos787Analytic.Sub454Final

namespace Erdos787Analytic.Sub492Bent

noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! ## §1. Coordinate descriptions of `W482` and `X482` -/

theorem mem_W483 {t : ℕ} {v : G482 t} :
    v ∈ W482 t ↔ v.2.2.2 = 0 ∧ v.2.2.1 = dot482 v.1 v.2.1 := by
  constructor
  · intro hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨rfl, rfl⟩
  · rintro ⟨hs, hz⟩
    unfold W482
    refine Finset.mem_image.mpr ⟨(v.1, v.2.1), Finset.mem_univ _, ?_⟩
    obtain ⟨x, y, z, s⟩ := v
    simp only [bentPt482] at hz hs ⊢
    rw [hs, hz]

theorem mem_X483 {t : ℕ} {v : G482 t} :
    v ∈ X482 t ↔ v.2.2.2 = 0 ∧ v.2.2.1 ≠ dot482 v.1 v.2.1 := by
  unfold X482
  rw [Finset.mem_sdiff, mem_B482, mem_W483]
  constructor
  · rintro ⟨hs, hnot⟩
    exact ⟨hs, fun hz => hnot ⟨hs, hz⟩⟩
  · rintro ⟨hs, hz⟩
    exact ⟨hs, fun h => hz h.2⟩

theorem zmod2_add_self483 (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases482 a with rfl | rfl <;> decide

theorem zmod2_ne_iff483 {a b : ZMod 2} : a ≠ b ↔ a = 1 + b := by
  rcases zmod2_cases482 a with rfl | rfl <;>
    · rcases zmod2_cases482 b with rfl | rfl <;> decide

/-- `X482` as the image of the complementary graph `z = 1 + x·y`. -/
theorem X483_eq_image (t : ℕ) :
    X482 t = Finset.univ.image
      (fun p : (Fin t → ZMod 2) × (Fin t → ZMod 2) =>
        (p.1, p.2, 1 + dot482 p.1 p.2, 0)) := by
  ext v
  obtain ⟨x, y, z, s⟩ := v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [mem_X483]
  constructor
  · rintro ⟨hs, hz⟩
    dsimp only at hs hz
    have hz' : z = 1 + dot482 x y := zmod2_ne_iff483.mp hz
    refine ⟨(x, y), ?_⟩
    simp [hs, hz']
  · rintro ⟨p, hp⟩
    have h1 : p.1 = x := congrArg (fun v : G482 t => v.1) hp
    have h2 : p.2 = y := congrArg (fun v : G482 t => v.2.1) hp
    have h3 : (1 : ZMod 2) + dot482 p.1 p.2 = z :=
      congrArg (fun v : G482 t => v.2.2.1) hp
    have h4 : (0 : ZMod 2) = s := congrArg (fun v : G482 t => v.2.2.2) hp
    subst h1; subst h2
    refine ⟨h4.symm, ?_⟩
    rw [← h3, zmod2_ne_iff483]

/-! ## §2. Dot-product lemmas over `ZMod 2` -/

theorem dot482_add_left483 {t : ℕ} (a b y : Fin t → ZMod 2) :
    dot482 (a + b) y = dot482 a y + dot482 b y := by
  unfold dot482
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, add_mul]

theorem dot482_add_right483 {t : ℕ} (x a b : Fin t → ZMod 2) :
    dot482 x (a + b) = dot482 x a + dot482 x b := by
  unfold dot482
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, mul_add]

theorem dot482_zero_left483 {t : ℕ} (y : Fin t → ZMod 2) :
    dot482 (0 : Fin t → ZMod 2) y = 0 := by
  simp [dot482]

theorem dot482_zero_right483 {t : ℕ} (x : Fin t → ZMod 2) :
    dot482 x (0 : Fin t → ZMod 2) = 0 := by
  simp [dot482]

theorem dot482_single_left483 {t : ℕ} (i : Fin t) (y : Fin t → ZMod 2) :
    dot482 (Pi.single i (1 : ZMod 2)) y = y i := by
  unfold dot482
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · simp

theorem dot482_comm483 {t : ℕ} (a b : Fin t → ZMod 2) :
    dot482 a b = dot482 b a := by
  unfold dot482
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot482_single_right483 {t : ℕ} (x : Fin t → ZMod 2) (i : Fin t) :
    dot482 x (Pi.single i (1 : ZMod 2)) = x i := by
  unfold dot482
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · simp

/-- Membership condition for a translate of a bent point by a
complementary-graph point: `x₀·y + y₀·?` — precisely,
`bentPt(x₀,y₀) + (a,b,1+a·b,0) ∈ W ↔ a·y₀ + b·x₀ = 1`. -/
theorem bent_add_mem_W_iff483 {t : ℕ} (x₀ y₀ a b : Fin t → ZMod 2) :
    (bentPt482 (x₀, y₀) + (a, b, 1 + dot482 a b, 0) : G482 t) ∈ W482 t ↔
      dot482 a y₀ + dot482 b x₀ = 1 := by
  rw [mem_W483]
  have hexp : dot482 (x₀ + a) (y₀ + b) =
      (dot482 x₀ y₀ + dot482 a b) + (dot482 a y₀ + dot482 b x₀) := by
    rw [dot482_add_left483, dot482_add_right483, dot482_add_right483,
      dot482_comm483 x₀ b]
    ring
  constructor
  · rintro ⟨-, hz⟩
    have hz' : dot482 x₀ y₀ + (1 + dot482 a b) =
        (dot482 x₀ y₀ + dot482 a b) + (dot482 a y₀ + dot482 b x₀) := by
      rw [← hexp]
      exact hz
    have h1 : (dot482 x₀ y₀ + dot482 a b) + 1 =
        (dot482 x₀ y₀ + dot482 a b) + (dot482 a y₀ + dot482 b x₀) := by
      linear_combination hz'
    have := add_left_cancel h1
    rw [this]
  · intro h
    refine ⟨rfl, ?_⟩
    show dot482 x₀ y₀ + (1 + dot482 a b) = dot482 (x₀ + a) (y₀ + b)
    rw [hexp, h]
    ring

/-! ## §3. The linear form count and the exact row mean on `W482` -/

theorem pair_add_self483 {t : ℕ} (p : (Fin t → ZMod 2) × (Fin t → ZMod 2)) :
    p + p = 0 := by
  have hpi : ∀ u : Fin t → ZMod 2, u + u = 0 := by
    intro u
    funext i
    simp [Pi.add_apply, zmod2_add_self483 (u i)]
  obtain ⟨a, b⟩ := p
  exact Prod.ext (hpi a) (hpi b)

/-- The linear form `L(a,b) = a·y₀ + b·x₀` on pairs. -/
def linForm483 {t : ℕ} (x₀ y₀ : Fin t → ZMod 2)
    (p : (Fin t → ZMod 2) × (Fin t → ZMod 2)) : ZMod 2 :=
  dot482 p.1 y₀ + dot482 p.2 x₀

theorem linForm_add483 {t : ℕ} (x₀ y₀ : Fin t → ZMod 2)
    (p q : (Fin t → ZMod 2) × (Fin t → ZMod 2)) :
    linForm483 x₀ y₀ (p + q) = linForm483 x₀ y₀ p + linForm483 x₀ y₀ q := by
  unfold linForm483
  simp only [Prod.fst_add, Prod.snd_add]
  rw [dot482_add_left483, dot482_add_left483]
  ring

theorem exists_linForm_eq_one483 {t : ℕ} {x₀ y₀ : Fin t → ZMod 2}
    (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    ∃ v : (Fin t → ZMod 2) × (Fin t → ZMod 2), linForm483 x₀ y₀ v = 1 := by
  rcases h with hx | hy
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi1 : x₀ i = 1 :=
      (zmod2_cases482 (x₀ i)).resolve_left (by simpa using hi)
    exact ⟨(0, Pi.single i 1), by
      simp [linForm483, dot482_zero_left483, dot482_single_left483, hi1]⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hi1 : y₀ i = 1 :=
      (zmod2_cases482 (y₀ i)).resolve_left (by simpa using hi)
    exact ⟨(Pi.single i 1, 0), by
      simp [linForm483, dot482_zero_left483,
        dot482_single_left483, hi1]⟩

/-- **Half the pairs satisfy `L = 1`** when `L` is nonzero: translation
by a vector with `L v = 1` bijects `{L=0}` and `{L=1}`. -/
theorem two_mul_card_filter_linForm483 {t : ℕ} {x₀ y₀ : Fin t → ZMod 2}
    (h : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    2 * ((Finset.univ.filter (fun p => linForm483 x₀ y₀ p = 1)).card) =
      2 ^ (2 * t) := by
  classical
  obtain ⟨v, hv⟩ := exists_linForm_eq_one483 h
  have hcard01 : (Finset.univ.filter (fun p => linForm483 x₀ y₀ p = 0)).card =
      (Finset.univ.filter (fun p => linForm483 x₀ y₀ p = 1)).card := by
    refine Finset.card_bij' (fun p _ => p + v) (fun p _ => p + v) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [linForm_add483, hp, hv, zero_add]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [linForm_add483, hp, hv]
      rcases zmod2_cases482 (1 : ZMod 2) with h1 | h1
      · exact absurd h1 (by decide)
      · decide
    · intro p _
      rw [add_assoc, pair_add_self483 v, add_zero]
    · intro p _
      rw [add_assoc, pair_add_self483 v, add_zero]
  have hnot : Finset.univ.filter (fun p => ¬ linForm483 x₀ y₀ p = 1) =
      Finset.univ.filter (fun p => linForm483 x₀ y₀ p = 0) := by
    refine Finset.filter_congr fun p _ => ?_
    rcases zmod2_cases482 (linForm483 x₀ y₀ p) with hh | hh <;> simp [hh]
  have hpart : (Finset.univ.filter (fun p => linForm483 x₀ y₀ p = 1)).card +
        (Finset.univ.filter (fun p => ¬ linForm483 x₀ y₀ p = 1)).card =
      (Finset.univ : Finset ((Fin t → ZMod 2) × (Fin t → ZMod 2))).card :=
    Finset.card_filter_add_card_filter_not _
  rw [hnot, hcard01] at hpart
  have huniv : (Finset.univ :
      Finset ((Fin t → ZMod 2) × (Fin t → ZMod 2))).card = 2 ^ (2 * t) := by
    have hW := card_W482 t
    unfold W482 at hW
    rwa [Finset.card_image_of_injective _ bentPt482_injective] at hW
  rw [huniv] at hpart
  omega

theorem complGraph_inj483 {t : ℕ} :
    Function.Injective
      (fun p : (Fin t → ZMod 2) × (Fin t → ZMod 2) =>
        ((p.1, p.2, 1 + dot482 p.1 p.2, 0) : G482 t)) := by
  intro p q h
  exact Prod.ext (congrArg (fun v : G482 t => v.1) h)
    (congrArg (fun v : G482 t => v.2.1) h)

/-- **Exact row mean on `W∖{0}`:** `g(x) = 1`. -/
theorem row_eq_one_of_mem_W_ne483 {t : ℕ} {x : G482 t}
    (hx : x ∈ W482 t) (hx0 : x ≠ 0) :
    rowMean460 (B482 t) (W482 t) (X482 t) x = 1 := by
  classical
  obtain ⟨⟨x₀, y₀⟩, _, hxb⟩ := Finset.mem_image.mp hx
  have hne : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx0
    rw [← hxb]
    simp [bentPt482, dot482, hc.1, hc.2]
  have hc2 : (((W482 t).card : ℝ) / ((B482 t).card : ℝ))⁻¹ = 2 := by
    rw [gammaW482 t]
    norm_num
  have hsum : (∑ u ∈ X482 t,
        if x + u ∈ W482 t then
          (((W482 t).card : ℝ) / ((B482 t).card : ℝ))⁻¹ else 0) =
      ((Finset.univ.filter (fun p => linForm483 x₀ y₀ p = 1)).card : ℝ) * 2 := by
    rw [X483_eq_image, Finset.sum_image
      (fun a _ b _ hab => complGraph_inj483 hab), hc2]
    have hcond : ∀ p : (Fin t → ZMod 2) × (Fin t → ZMod 2),
        (if x + (p.1, p.2, 1 + dot482 p.1 p.2, 0) ∈ W482 t
          then (2 : ℝ) else 0) =
        (if linForm483 x₀ y₀ p = 1 then (2 : ℝ) else 0) := by
      rintro ⟨a, b⟩
      rw [← hxb]
      by_cases hc : dot482 a y₀ + dot482 b x₀ = 1
      · have hcL : linForm483 x₀ y₀ (a, b) = 1 := hc
        rw [if_pos ((bent_add_mem_W_iff483 x₀ y₀ a b).mpr hc),
          if_pos hcL]
      · have hcL : ¬ linForm483 x₀ y₀ (a, b) = 1 := hc
        rw [if_neg (fun hm => hc ((bent_add_mem_W_iff483 x₀ y₀ a b).mp hm)),
          if_neg hcL]
    rw [Finset.sum_congr rfl (fun p _ => hcond p), ← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcardR : ((Finset.univ.filter
        (fun p => linForm483 x₀ y₀ p = 1)).card : ℝ) * 2 =
      ((2 : ℕ) ^ (2 * t) : ℝ) := by
    have hnat := two_mul_card_filter_linForm483 hne
    have hcast : ((2 * (Finset.univ.filter
        (fun p => linForm483 x₀ y₀ p = 1)).card : ℕ) : ℝ) =
        (((2 : ℕ) ^ (2 * t) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith [hcast]
  unfold rowMean460
  rw [hsum, hcardR, card_X482]
  push_cast
  exact div_self (pow_ne_zero _ (by norm_num : ((2 : ℝ)) ≠ 0))

/-- **Exact row mean on `W`:** `g(0)=0`, `g(x)=1` for `x≠0`. -/
theorem row_W483 {t : ℕ} {x : G482 t} (hx : x ∈ W482 t) :
    rowMean460 (B482 t) (W482 t) (X482 t) x = if x = 0 then 0 else 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [row482 t]
  · simp [hx0, row_eq_one_of_mem_W_ne483 hx hx0]

/-! ## §4. The level set, `discNorm442` as an average of `g`, and size -/

/-- The proposed repaired carrier: `{x ∈ W : g(x) < 1 - 1/9216}`. -/
def level483 (t : ℕ) : Finset (G482 t) :=
  (W482 t).filter
    (fun x => rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 9216)

theorem mem_level483 {t : ℕ} {x : G482 t} :
    x ∈ level483 t ↔ x ∈ W482 t ∧
      rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 9216 := by
  simp [level483]

/-- **The level set collapses:** `level483 t = {0}` for every `t`,
because `g` is `0` at `0` and `1` at every other point of `W`. -/
theorem level_eq_singleton483 (t : ℕ) : level483 t = {0} := by
  ext x
  rw [mem_level483, Finset.mem_singleton]
  constructor
  · rintro ⟨hxW, hg⟩
    by_contra hx0
    rw [row_W483 hxW, if_neg hx0] at hg
    norm_num at hg
  · rintro rfl
    refine ⟨zero_mem_W482 t, ?_⟩
    rw [row482 t]
    norm_num

theorem level_subset_W483 (t : ℕ) : level483 t ⊆ W482 t :=
  Finset.filter_subset _ _

theorem level_card483 (t : ℕ) : (level483 t).card = 1 := by
  rw [level_eq_singleton483]
  simp

theorem eq_zero_of_mem_W_row_lt483 {t : ℕ} {x : G482 t} (hxW : x ∈ W482 t)
    (hg : rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 9216) :
    x = 0 := by
  by_contra hx0
  rw [row_W483 hxW, if_neg hx0] at hg
  norm_num at hg

/-- Any `T ⊆ W` satisfying the pointwise row condition is ⊆ `{0}`. -/
theorem subset_singleton_of_pointwise483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t)
    (hpoint : ∀ x ∈ T,
      rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 9216) :
    T ⊆ {0} := by
  intro x hx
  rw [Finset.mem_singleton]
  exact eq_zero_of_mem_W_row_lt483 (hTW hx) (hpoint x hx)

/-- A nonempty pointwise carrier in `W` is exactly `{0} = level483`. -/
theorem eq_singleton_of_pointwise483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty)
    (hpoint : ∀ x ∈ T,
      rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 9216) :
    T = {0} := by
  obtain ⟨x, hx⟩ := hT
  have hx0 : x = 0 := eq_zero_of_mem_W_row_lt483 (hTW hx) (hpoint x hx)
  subst hx0
  ext y
  simp only [Finset.mem_singleton]
  constructor
  · intro hy
    exact eq_zero_of_mem_W_row_lt483 (hTW hy) (hpoint y hy)
  · rintro rfl
    exact hx

/-- `discNorm442` is the `T`-average of the row mean `g`. -/
theorem disc_eq_avg483 {t : ℕ} {T : Finset (G482 t)} :
    discNorm442 (B482 t) (W482 t) (X482 t) T =
      (∑ x ∈ T, rowMean460 (B482 t) (W482 t) (X482 t) x) / (T.card : ℝ) := by
  unfold discNorm442 rowMean460
  rw [← Finset.sum_div, div_div,
    mul_comm (((X482 t).card : ℝ)) ((T.card : ℝ))]

theorem disc_mem_Icc483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    0 ≤ discNorm442 (B482 t) (W482 t) (X482 t) T ∧
      discNorm442 (B482 t) (W482 t) (X482 t) T ≤ 1 := by
  rw [disc_eq_avg483]
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  constructor
  · exact div_nonneg
      (Finset.sum_nonneg fun x _ => rowMean460_nonneg x) hTpos.le
  · rw [div_le_one hTpos]
    calc (∑ x ∈ T, rowMean460 (B482 t) (W482 t) (X482 t) x)
        ≤ ∑ _x ∈ T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [row_W483 (hTW hx)]
          split_ifs <;> norm_num
      _ = (T.card : ℝ) := by simp

/-- For `T ⊆ W`, the (absolute) deviation from `α_B = 1/2` is `≤ 1/2`. -/
theorem abs_disc_sub_le_half483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    |discNorm442 (B482 t) (W482 t) (X482 t) T -
      ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ)| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := disc_mem_Icc483 hTW hT
  rw [alphaB482 t, abs_le]
  constructor <;> linarith

/-- Pointwise carriers have discrepancy exactly `0` (the argmax over
pointwise subsets of `W` collapses: the only nonempty one is `{0}`). -/
theorem disc_eq_zero_of_pointwise483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty)
    (hpoint : ∀ x ∈ T,
      rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 9216) :
    discNorm442 (B482 t) (W482 t) (X482 t) T = 0 := by
  rw [eq_singleton_of_pointwise483 hTW hT hpoint]
  have h := disc482 t
  unfold T482 at h
  exact h

theorem scaledDisc_level483 (t : ℕ) :
    Erdos787Analytic.Sub456OutSpan.scaledDisc455
      (B482 t) (W482 t) (X482 t) (level483 t) = 0 := by
  unfold Erdos787Analytic.Sub456OutSpan.scaledDisc455
  rw [level_eq_singleton483]
  have h := disc482 t
  unfold T482 at h
  rw [h, mul_zero]

/-- Any level set `{x∈W : g(x) ≤ c}` with `c < 1` is ⊆ `{0}`:
no threshold `c < 1` enlarges the carrier. -/
theorem filter_row_le_subset_singleton483 {t : ℕ} {c : ℝ} (hc : c < 1) :
    (W482 t).filter
      (fun x => rowMean460 (B482 t) (W482 t) (X482 t) x ≤ c) ⊆ {0} := by
  intro x hx
  simp only [Finset.mem_filter] at hx
  rw [Finset.mem_singleton]
  by_contra hx0
  rw [row_W483 hx.1, if_neg hx0] at hx
  linarith [hx.2, hc]

/-- If `0 ∉ T ⊆ W` then `discNorm442 = 1` (every row is `1`). -/
theorem disc_eq_one483_of_zero_notMem {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) (h0 : (0 : G482 t) ∉ T) :
    discNorm442 (B482 t) (W482 t) (X482 t) T = 1 := by
  rw [disc_eq_avg483]
  have hsum : (∑ x ∈ T, rowMean460 (B482 t) (W482 t) (X482 t) x) =
      (T.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun x hx => ?_)]
    · simp
    · have hxne : x ≠ 0 := fun hx0 => h0 (hx0 ▸ hx)
      rw [row_W483 (hTW hx), if_neg hxne]
  rw [hsum]
  exact div_self (by exact_mod_cast (Finset.card_pos.mpr hT).ne')

/-- Carrier size at `t = 6` holds: `(η/1)|W| = 4096/92160000 ≤ 1 = |level|`. -/
theorem size_level6_483 :
    ((1 / (10000 * (9216 * (((1 : ℕ) : ℝ)) ^ 2))) / (((1 : ℕ) : ℝ))) *
        ((W482 6).card : ℝ) ≤
      ((level483 6).card : ℝ) := by
  rw [card_W482, level_card483]
  norm_num

/-- Carrier size fails at `t = 14`: `|W| = 2^28 > 92160000 = η^{-1}`,
so `(η/1)|W| > 1 = |level|`.  Threshold: size holds iff `2^{2t} ≤ 92160000`,
i.e. `t ≤ 13`. -/
theorem size_level14_fails483 :
    ¬ (((1 / (10000 * (9216 * (((1 : ℕ) : ℝ)) ^ 2))) / (((1 : ℕ) : ℝ))) *
        ((W482 14).card : ℝ) ≤
      ((level483 14).card : ℝ)) := by
  rw [card_W482, level_card483]
  norm_num

/-! ## §5. Span characters, `inSum448/452`, centred vs `rel_B` parts -/

theorem mem_coordKer_of_s_zero483 {t : ℕ} {v : G482 t} (hv : v.2.2.2 = 0) :
    v ∈ coordKer (gammaS482 t) := by
  rw [mem_coordKer]
  intro i
  rw [gammaS482_apply482, hv]
  simp [par482_apply482]

theorem gammaS_zero_ne483 (t : ℕ) : gammaS482 t 0 ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (bs482 (t := t))
  simp [gammaS482_apply482, bs482, par482_apply482, val_one482] at h1
  norm_num at h1

theorem span_gammaS_eq483 (t : ℕ) :
    spanChars268 (gammaS482 t) = {0, gammaS482 t 0} := by
  ext χ
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [mem_spanChars268]
  constructor
  · intro hχ
    have hbx : ∀ i, χ (bx482 i) = 1 :=
      fun i => hχ _ (mem_coordKer_of_s_zero483 rfl)
    have hby : ∀ i, χ (by482 i) = 1 :=
      fun i => hχ _ (mem_coordKer_of_s_zero483 rfl)
    have hbz : χ (bz482 (t := t)) = 1 :=
      hχ _ (mem_coordKer_of_s_zero483 rfl)
    rcases char_pm482 χ (bs482 (t := t)) with hbs | hbs
    · left
      ext v
      rw [char_formula482]
      simp [hbx, hby, hbz, hbs]
    · right
      ext v
      rw [char_formula482]
      simp [gammaS482_apply482, par482_apply482, hbx, hby, hbz, hbs]
  · rintro (rfl | rfl)
    · intro y _
      simp
    · intro y hy
      exact mem_coordKer.mp hy 0

theorem span_erase483 (t : ℕ) :
    (spanChars268 (gammaS482 t)).erase 0 = {gammaS482 t 0} := by
  rw [span_gammaS_eq483]
  ext χ
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hχ0, rfl | rfl⟩
    · exact absurd rfl hχ0
    · rfl
  · rintro rfl
    exact ⟨gammaS_zero_ne483 t, Or.inr rfl⟩

theorem rel_one_of_s_zero483 {t : ℕ} {A : Finset (G482 t)}
    (hA : A.Nonempty) (hsub : ∀ a ∈ A, a.2.2.2 = 0)
    {χ : AddChar (G482 t) ℂ} (hχ : χ ∈ spanChars268 (gammaS482 t)) :
    relCoeff264 A χ = 1 :=
  rel_eq_one_of_mem_span482 hA hsub hχ

theorem rel_W_span483 {t : ℕ} {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∈ spanChars268 (gammaS482 t)) :
    relCoeff264 (W482 t) χ = 1 :=
  rel_one_of_s_zero483 (W482_nonempty t)
    (fun a ha => (mem_W483.mp ha).1) hχ

theorem rel_X_span483 {t : ℕ} {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∈ spanChars268 (gammaS482 t)) :
    relCoeff264 (X482 t) χ = 1 :=
  rel_one_of_s_zero483 (X482_nonempty t)
    (fun a ha => (mem_X483.mp ha).1) hχ

theorem rel_B_span483 {t : ℕ} {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∈ spanChars268 (gammaS482 t)) :
    relCoeff264 (B482 t) χ = 1 :=
  rel_one_of_s_zero483 (B482_nonempty t)
    (fun a ha => mem_B482.mp ha) hχ

theorem rel_T_span483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∈ spanChars268 (gammaS482 t)) :
    relCoeff264 T χ = 1 :=
  rel_one_of_s_zero483 hT
    (fun a ha => (mem_W483.mp (hTW ha)).1) hχ

theorem gammaS_mem_span483 (t : ℕ) :
    gammaS482 t 0 ∈ spanChars268 (gammaS482 t) := by
  rw [span_gammaS_eq483]
  simp

theorem term_span483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    term448 (W482 t) (X482 t) T (gammaS482 t 0) = 1 := by
  unfold term448
  rw [rel_W_span483 (gammaS_mem_span483 t),
    rel_X_span483 (gammaS_mem_span483 t),
    rel_T_span483 hTW hT (gammaS_mem_span483 t)]
  simp

/-- **Uncentred in-span sum is exactly `1`** for every nonempty
`T ⊆ W` (the span has the single nontrivial character `γ_S`, at
which every relevant `relCoeff264` is `1`). -/
theorem inSum448_eq_one483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    inSum448 (gammaS482 t) (W482 t) (X482 t) T = 1 := by
  unfold inSum448
  rw [span_erase483]
  simp [term_span483 hTW hT]

theorem inSum452_eq_one483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    inSum452 (gammaS482 t) (W482 t) (X482 t) T = 1 := by
  rw [Erdos787Analytic.Sub456OutSpan.inSum452_eq_inSum448455]
  exact inSum448_eq_one483 hTW hT

theorem norm_inSum448483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    ‖inSum448 (gammaS482 t) (W482 t) (X482 t) T‖ = 1 := by
  rw [inSum448_eq_one483 hTW hT, norm_one]

theorem norm_inSum452483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    ‖inSum452 (gammaS482 t) (W482 t) (X482 t) T‖ = 1 := by
  rw [inSum452_eq_one483 hTW hT, norm_one]

/-- Centred in-span sum `Σ conj(rel_T rel_X') (rel_W - rel_B)`. -/
noncomputable def centredIn483 (t : ℕ) (T : Finset (G482 t)) : ℂ :=
  ∑ χ ∈ (spanChars268 (gammaS482 t)).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 (X482 t) χ) *
      (relCoeff264 (W482 t) χ - relCoeff264 (B482 t) χ)

/-- The `rel_B` part `Σ conj(rel_T rel_X') rel_B` (Sub471 part (d) sum). -/
noncomputable def bPart483 (t : ℕ) (T : Finset (G482 t)) : ℂ :=
  ∑ χ ∈ (spanChars268 (gammaS482 t)).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 (X482 t) χ) *
      relCoeff264 (B482 t) χ

/-- **Centred in-sum vanishes** (`rel_W = rel_B = 1` on span), for
every `T ⊆ W`: this is the `E = 0` centred-energy statement at the
level of the in-span sum. -/
theorem centredIn_eq_zero483 {t : ℕ} {T : Finset (G482 t)}
    (_hTW : T ⊆ W482 t) (_hT : T.Nonempty) :
    centredIn483 t T = 0 := by
  unfold centredIn483
  refine Finset.sum_eq_zero fun χ hχ => ?_
  have hχspan : χ ∈ spanChars268 (gammaS482 t) :=
    Finset.mem_of_mem_erase hχ
  rw [rel_W_span483 hχspan, rel_B_span483 hχspan]
  simp

/-- The `rel_B` part is exactly `1`, not small: all of `inSum448`
is carried by the `rel_B` part. -/
theorem bPart_eq_one483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty) :
    bPart483 t T = 1 := by
  unfold bPart483
  rw [span_erase483, Finset.sum_singleton]
  rw [rel_B_span483 (gammaS_mem_span483 t),
    rel_X_span483 (gammaS_mem_span483 t),
    rel_T_span483 hTW hT (gammaS_mem_span483 t)]
  simp

theorem inSum_decomp483 {t : ℕ} {T : Finset (G482 t)} :
    inSum448 (gammaS482 t) (W482 t) (X482 t) T =
      centredIn483 t T + bPart483 t T := by
  unfold inSum448 centredIn483 bPart483 term448
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun χ _ => by ring

theorem level_nonempty483 (t : ℕ) : (level483 t).Nonempty :=
  ⟨0, by rw [level_eq_singleton483]; simp⟩

/-- Out-of-span sum at the level set: `outSum448 = -2` (since
`scaledDisc - 1 = -1 = inSum + outSum` with `inSum = 1`). -/
theorem outSum_level483 (t : ℕ) :
    outSum448 (gammaS482 t) (W482 t) (X482 t) (level483 t) = -2 := by
  have h := Erdos787Analytic.Sub456OutSpan.scaledDisc455_sub_one_eq455
    (γ := gammaS482 t) (B := B482 t) (W := W482 t) (X' := X482 t)
    (T := level483 t) (B482_nonempty t) (W482_nonempty t)
    (X482_nonempty t) (level_nonempty483 t)
  rw [scaledDisc_level483, inSum448_eq_one483 (level_subset_W483 t)
    (level_nonempty483 t)] at h
  push_cast at h
  linear_combination -h

/-! ## §6. Regularity and an explicit out-of-span character -/

theorem image_gammaS_singleton483 (t : ℕ) :
    (Finset.univ.image (gammaS482 t)) = {gammaS482 t 0} := by
  ext χ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    congr 1
    exact Subsingleton.elim i 0
  · rintro rfl
    exact ⟨0, rfl⟩

theorem card_image_gammaS483 (t : ℕ) :
    ((Finset.univ.image (gammaS482 t)).card : ℝ) = 1 := by
  rw [image_gammaS_singleton483]
  simp

/-- For every radius `< 2`, `Bohr({γ_S}, r) = B482` (the `s`-parity
character takes values `±1`, at chordal distance `0` or `2`). -/
theorem bohr_gammaS_eq_B483 {t : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    bohrSet (Finset.univ.image (gammaS482 t)) r = B482 t := by
  ext v
  rw [mem_bohrSet, image_gammaS_singleton483, mem_B482]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · intro h
    rw [gammaS482_apply482] at h
    by_contra hs
    have hs1 : v.2.2.2 = 1 := (zmod2_cases482 v.2.2.2).resolve_left hs
    rw [hs1, par482_apply482, val_one482] at h
    have hnorm : ‖((-1 : ℂ)) ^ 1 - 1‖ = 2 := by norm_num
    rw [hnorm] at h
    linarith
  · intro hs
    rw [gammaS482_apply482, hs]
    simp [par482_apply482, hr0]

theorem regular_gammaS483 (t : ℕ) :
    IsRegularBohr (Finset.univ.image (gammaS482 t)) (1 / 2) := by
  intro δ hδ0 hδle
  rw [card_image_gammaS483] at hδle
  have hδ100 : δ ≤ 1 / 100 := by
    have h1 : (100 : ℝ) * 1 = 100 := by norm_num
    rw [h1] at hδle
    exact hδle
  have e1nn : (0 : ℝ) ≤ (1 - δ) * (1 / 2) := by linarith [hδ100, hδ0]
  have e1lt : (1 - δ) * (1 / 2 : ℝ) < 2 := by linarith [hδ100, hδ0]
  have e2nn : (0 : ℝ) ≤ (1 + δ) * (1 / 2) := by linarith [hδ100, hδ0]
  have e2lt : (1 + δ) * (1 / 2 : ℝ) < 2 := by linarith [hδ100, hδ0]
  rw [card_image_gammaS483, bohr_gammaS_eq_B483 e1nn e1lt,
    bohr_gammaS_eq_B483 e2nn e2lt,
    bohr_gammaS_eq_B483 (by norm_num) (by norm_num)]
  have hBnn : (0 : ℝ) ≤ ((B482 t).card : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith [hδ0, hBnn, mul_nonneg hδ0.le hBnn]

/-- Projection to the graph coordinate `z`. -/
def projZ483 (t : ℕ) : G482 t →+ ZMod 2 where
  toFun := fun v => v.2.2.1
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The `z`-parity character: active (nontrivial on `coordKer`). -/
noncomputable def charZ483 (t : ℕ) : AddChar (G482 t) ℂ :=
  par482.compAddMonoidHom (projZ483 t)

theorem charZ_apply483 (t : ℕ) (v : G482 t) :
    charZ483 t v = par482 v.2.2.1 := rfl

theorem charZ_notMem_span483 (t : ℕ) :
    charZ483 t ∉ spanChars268 (gammaS482 t) := by
  intro hmem
  have hbz : (bz482 (t := t)) ∈ coordKer (gammaS482 t) :=
    mem_coordKer_of_s_zero483 rfl
  have h1 := (mem_spanChars268.mp hmem) _ hbz
  rw [charZ_apply483] at h1
  simp [bz482, par482_apply482, val_one482] at h1
  norm_num at h1

theorem outspan_nonempty483 (t : ℕ) :
    (Finset.univ.filter
      (fun χ : AddChar (G482 t) ℂ => χ ∉ spanChars268 (gammaS482 t))).Nonempty :=
  ⟨charZ483 t, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, charZ_notMem_span483 t⟩⟩

theorem active_of_notMem_span483 {t : ℕ} {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∉ spanChars268 (gammaS482 t)) :
    ∃ y ∈ coordKer (gammaS482 t), χ y ≠ 1 := by
  by_contra hcon
  apply hχ
  rw [mem_spanChars268]
  intro y hy
  by_contra hy1
  exact hcon ⟨y, hy, hy1⟩

theorem notMem_span_of_active483 {t : ℕ} {χ : AddChar (G482 t) ℂ}
    (hχ : ∃ y ∈ coordKer (gammaS482 t), χ y ≠ 1) :
    χ ∉ spanChars268 (gammaS482 t) := by
  obtain ⟨y, hy, hy1⟩ := hχ
  intro hmem
  exact hy1 ((mem_spanChars268.mp hmem) y hy)

/-! ## §7. Sharp `OutSpanDev452` fails; pointwise + upper deviation impossible -/

/-- **Sharp-bound failure (Sub454 `OutSpanDev452` form).** For every
nonempty `T ⊆ W` and every admissible `ε, α, δB`, the conclusion
`∃ η ≤ (ε/2)√(αδB), ‖inSum452‖ ≤ η·(|G|/√(|T||X'|))` is false:
`‖inSum452‖ = 1` while `η·M ≤ ε ≤ |disc - α_B| ≤ 1/2`
(because `√(αδB)·M ≤ |G|/|B| = 2`).  The centred part vanishes, but
the `rel_B` part of `inSum452` is `1`, so the sharp bound fails
even though the centred energy `E = 0` (Sub487 `centred482`). -/
theorem sharp_outspan_fails483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty)
    {ε α δB : ℝ} (hε0 : 0 ≤ ε) (hα0 : 0 < α) (hδ0 : 0 < δB)
    (hα : α ≤ ((X482 t).card : ℝ) / ((B482 t).card : ℝ))
    (hδ : δB ≤ (T.card : ℝ) / ((B482 t).card : ℝ))
    (hεε : ε ≤ |discNorm442 (B482 t) (W482 t) (X482 t) T -
      ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ)|) :
    ¬ ∃ η : ℝ, 0 ≤ η ∧ η ≤ (ε / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 (gammaS482 t) (W482 t) (X482 t) T‖ ≤
        η * ((Fintype.card (G482 t) : ℝ) /
          Real.sqrt ((T.card : ℝ) * ((X482 t).card : ℝ))) := by
  rintro ⟨η, hη0, hηle, hbound⟩
  rw [norm_inSum452483 hTW hT] at hbound
  set M : ℝ := (Fintype.card (G482 t) : ℝ) /
    Real.sqrt ((T.card : ℝ) * ((X482 t).card : ℝ)) with hMdef
  have hMnn : 0 ≤ M :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hBpos : (0 : ℝ) < ((B482 t).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (B482_nonempty t)
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hXpos : (0 : ℝ) < ((X482 t).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (X482_nonempty t)
  have hGB : (Fintype.card (G482 t) : ℝ) = 2 * ((B482 t).card : ℝ) := by
    rw [card_G482, card_B482]
    push_cast
    rw [show (2 * t + 2 : ℕ) = (2 * t + 1) + 1 by ring, pow_succ]
    ring
  have hαδle : α * δB ≤
      (((X482 t).card : ℝ) / ((B482 t).card : ℝ)) *
        ((T.card : ℝ) / ((B482 t).card : ℝ)) :=
    mul_le_mul hα hδ hδ0.le
      (div_nonneg (Nat.cast_nonneg _) hBpos.le)
  have hsqrtM : Real.sqrt (α * δB) * M ≤ 2 := by
    have hM2 : M ^ 2 = ((Fintype.card (G482 t) : ℝ)) ^ 2 /
        ((T.card : ℝ) * ((X482 t).card : ℝ)) := by
      rw [hMdef, div_pow, Real.sq_sqrt (mul_nonneg hTpos.le hXpos.le)]
    have hsq : (Real.sqrt (α * δB) * M) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hα0.le hδ0.le), hM2]
      calc α * δB * (((Fintype.card (G482 t) : ℝ)) ^ 2 /
              ((T.card : ℝ) * ((X482 t).card : ℝ)))
          ≤ ((((X482 t).card : ℝ) / ((B482 t).card : ℝ)) *
              ((T.card : ℝ) / ((B482 t).card : ℝ))) *
            (((Fintype.card (G482 t) : ℝ)) ^ 2 /
              ((T.card : ℝ) * ((X482 t).card : ℝ))) :=
            mul_le_mul_of_nonneg_right hαδle
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
                (mul_nonneg hTpos.le hXpos.le))
        _ = (((Fintype.card (G482 t) : ℝ)) / ((B482 t).card : ℝ)) ^ 2 := by
            field_simp [(mul_pos hTpos hXpos).ne', hBpos.ne']
        _ = (2 : ℝ) ^ 2 := by
            rw [hGB]
            field_simp [hBpos.ne']
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  have hηM : η * M ≤ ε := by
    calc η * M ≤ ((ε / 2) * Real.sqrt (α * δB)) * M :=
          mul_le_mul_of_nonneg_right hηle hMnn
      _ = (ε / 2) * (Real.sqrt (α * δB) * M) := by ring
      _ ≤ (ε / 2) * 2 :=
          mul_le_mul_of_nonneg_left hsqrtM (by linarith [hε0])
      _ = ε := by ring
  have hΔ := abs_disc_sub_le_half483 hTW hT
  linarith [hbound, hηM, hεε, hΔ]

/-- **No pointwise carrier has upper scaled deviation:** if
`T ⊆ W` is nonempty and `g < 1-1/9216` on `T`, then `T = {0}`,
`discNorm442 = 0`, `scaledDisc455 = 0`, so `1 + εs ≤ scaledDisc455`
is impossible for every `εs > 0`.  Hence the bent family cannot
supply the upper-deviation hypothesis of `ProdCond482`
(Sub485Prodcond) with any pointwise carrier, level-set or argmin:
the argmax of `E_T[g]` over pointwise subsets of `W` is `0`. -/
theorem no_pointwise_upper483 {t : ℕ} {T : Finset (G482 t)}
    (hTW : T ⊆ W482 t) (hT : T.Nonempty)
    (hpoint : ∀ x ∈ T,
      rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 9216)
    {εs : ℝ} (hεs : 0 < εs) :
    ¬ (1 + εs ≤ Erdos787Analytic.Sub456OutSpan.scaledDisc455
      (B482 t) (W482 t) (X482 t) T) := by
  intro hle
  have hdisc := disc_eq_zero_of_pointwise483 hTW hT hpoint
  have hscaled : Erdos787Analytic.Sub456OutSpan.scaledDisc455
      (B482 t) (W482 t) (X482 t) T = 0 := by
    unfold Erdos787Analytic.Sub456OutSpan.scaledDisc455
    rw [hdisc, mul_zero]
  rw [hscaled] at hle
  linarith

/-! ## §8. The absolute-deviation + prompt variant is false at `t = 6` -/

section GainAbs483Section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Absolute-deviation prompt gain (tested variant `GainAbs483`).**
`ProdCond482` (Sub485Prodcond) with the upper scaled deviation
`1+εs ≤ scaledDisc455` replaced by the absolute scaled deviation
`εs ≤ |scaledDisc455 - 1|`, and all other produced conditions kept
verbatim (regular Bohr, carrier size `(η/k)|W| ≤ |T|` with
`η = 1/(10000·9216k²)`, pointwise rows `< 1-1/(9216k²)`, prompt
in-span bound `‖inSum448‖ ≤ (εs/2)(|G|/√(|T||X'|))`): there is an
active `χ` with
`min (1/16) ((1/1024)·εs²·(α_{X'}/α_W)) ≤ ‖rel_W χ‖²`. -/
def GainAbs483 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εs : ℝ} {k : ℕ},
    1 ≤ k → 0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ W →
    ((1 / (10000 * (9216 * (k : ℝ) ^ 2))) / (k : ℝ)) * (W.card : ℝ) ≤
      (T.card : ℝ) →
    (∀ x ∈ T,
      (∑ y ∈ X', if x + y ∈ W then
        (((W.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))⁻¹) else 0) /
        ((X'.card : ℝ)) < 1 - 1 / (9216 * (k : ℝ) ^ 2)) →
    0 < εs →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    εs ≤ |Erdos787Analytic.Sub456OutSpan.scaledDisc455
      (bohrSet (Finset.univ.image γ) ρ) W X' T - 1| →
    ‖inSum448 γ W X' T‖ ≤ (εs / 2) *
      (((Fintype.card G : ℝ)) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) →
    ∃ χ : AddChar G ℂ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      min (1 / 16)
        ((1 / 1024) * εs ^ 2 *
          (((X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
            ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))) ≤
        ‖relCoeff264 W χ‖ ^ 2

end GainAbs483Section

theorem cardG_div_cardB483 (t : ℕ) :
    (Fintype.card (G482 t) : ℝ) / ((B482 t).card : ℝ) = 2 := by
  rw [card_G482, card_B482]
  push_cast
  rw [show (2 * t + 2 : ℕ) = (2 * t + 1) + 1 by ring, pow_succ]
  field_simp [pow_ne_zero _ (show ((2 : ℝ)) ≠ 0 by norm_num)]

/-! NOTE: `B482 t` is *defined* as this Bohr set (Sub487Rowl2:273-274),
so `:= rfl` forces a whnf timeout; use the abstract §6 lemma instead
(valid for all `t` and every `r < 2`, no computation at any `t`). -/
theorem bohr_gammaS_half483 (t : ℕ) :
    bohrSet (Finset.univ.image (gammaS482 t)) (1 / 2) = B482 t :=
  bohr_gammaS_eq_B483 (by norm_num) (by norm_num)

theorem W_subset_bohr483 (t : ℕ) :
    W482 t ⊆ bohrSet (Finset.univ.image (gammaS482 t)) (1 / 2) := by
  rw [bohr_gammaS_half483 t]
  exact W482_subset_B482 t

theorem X_subset_bohr483 (t : ℕ) :
    X482 t ⊆ bohrSet (Finset.univ.image (gammaS482 t)) (1 / 2) := by
  rw [bohr_gammaS_half483 t]
  exact Finset.sdiff_subset

theorem pointwise_level_bohr483 (t : ℕ) :
    ∀ x ∈ level483 t,
      (∑ y ∈ X482 t, if x + y ∈ W482 t then
        ((((W482 t).card : ℝ) /
          ((bohrSet (Finset.univ.image (gammaS482 t)) (1 / 2)).card : ℝ))⁻¹)
        else 0) / (((X482 t).card : ℝ)) <
        1 - 1 / (9216 * (((1 : ℕ) : ℝ)) ^ 2) := by
  intro x hx
  rw [bohr_gammaS_half483 t]
  have hg := (mem_level483.mp hx).2
  have hnum : (9216 : ℝ) * (((1 : ℕ) : ℝ)) ^ 2 = 9216 := by norm_num
  rw [hnum]
  exact hg

theorem scaledDisc_bohr_level483 (t : ℕ) :
    Erdos787Analytic.Sub456OutSpan.scaledDisc455
        (bohrSet (Finset.univ.image (gammaS482 t)) (1 / 2))
        (W482 t) (X482 t) (level483 t) = 0 := by
  rw [bohr_gammaS_half483 t]
  exact scaledDisc_level483 t

/-- **Generic bent refutation of the absolute/prompt variant:**
for `6 ≤ t ≤ 13`, `GainAbs483` fails on `G482 t` at the level
carrier (size holds iff `t ≤ 13`; the active bound
`2^{-2t} < 1/1024` holds iff `t ≥ 6`).  Proved generically in `t`
to avoid numeral unfolding at `t = 6`. -/
theorem not_gainAbs483_bent {t : ℕ} (ht6 : 6 ≤ t) (ht13 : t ≤ 13) :
    ¬ @GainAbs483 (G482 t) _ _ _ := by
  intro hGain
  have hdev : (1 : ℝ) ≤
      |Erdos787Analytic.Sub456OutSpan.scaledDisc455
        (bohrSet (Finset.univ.image (gammaS482 t)) (1 / 2))
        (W482 t) (X482 t) (level483 t) - 1| := by
    rw [scaledDisc_bohr_level483]
    norm_num
  have hin : ‖inSum448 (gammaS482 t) (W482 t) (X482 t) (level483 t)‖ ≤
      (1 : ℝ) / 2 * (((Fintype.card (G482 t) : ℝ)) /
        Real.sqrt (((level483 t).card : ℝ) * ((X482 t).card : ℝ))) := by
    rw [norm_inSum448483 (level_subset_W483 t) (level_nonempty483 t),
      level_card483, card_X482, card_G482]
    have hcast : (((2 ^ (2 * t) : ℕ) : ℝ)) = ((2 : ℝ) ^ t) ^ 2 := by
      push_cast
      rw [← pow_mul, mul_comm t 2]
    have hsqrt : Real.sqrt (((1 : ℕ) : ℝ) * (((2 ^ (2 * t) : ℕ) : ℝ))) =
        (2 : ℝ) ^ t := by
      rw [Nat.cast_one, one_mul, hcast,
        Real.sqrt_sq (pow_nonneg (by norm_num) t)]
    rw [hsqrt, ← mul_div_assoc, le_div_iff₀ (pow_pos (by norm_num) t)]
    have heq2 : (1 / 2 : ℝ) * (((2 ^ (2 * t + 2) : ℕ) : ℝ)) =
        (2 : ℝ) ^ (2 * t + 1) := by
      push_cast
      rw [show (2 * t + 2 : ℕ) = (2 * t + 1) + 1 by ring, pow_succ]
      ring
    rw [heq2, one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsize : ((1 / (10000 * (9216 * (((1 : ℕ) : ℝ)) ^ 2))) /
        (((1 : ℕ) : ℝ))) * ((W482 t).card : ℝ) ≤
      ((level483 t).card : ℝ) := by
    rw [card_W482, level_card483]
    simp only [Nat.cast_one, one_pow, mul_one, div_one]
    have hpowNat : 2 ^ (2 * t) ≤ 92160000 := by
      calc 2 ^ (2 * t) ≤ 2 ^ 26 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ 92160000 := by norm_num
    have hpowR : (((2 ^ (2 * t) : ℕ) : ℝ)) ≤ 92160000 := by
      exact_mod_cast hpowNat
    calc (1 / (10000 * 9216)) * (((2 ^ (2 * t) : ℕ) : ℝ))
        ≤ (1 / (10000 * 9216)) * 92160000 :=
          mul_le_mul_of_nonneg_left hpowR (by norm_num)
      _ = 1 := by norm_num
  obtain ⟨χ, hact, hbound⟩ :=
    hGain (gammaS482 t) (ρ := 1 / 2) (εs := 1) (k := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (regular_gammaS483 t)
      (by rw [card_image_gammaS483]; norm_num)
      (W482_nonempty t) (X482_nonempty t) (level_nonempty483 t)
      (W_subset_bohr483 t) (X_subset_bohr483 t)
      (level_subset_W483 t) hsize (pointwise_level_bohr483 t)
      (by norm_num) (outspan_nonempty483 t) hdev hin
  have hχout : χ ∉ spanChars268 (gammaS482 t) :=
    notMem_span_of_active483 hact
  have hle := out_bound482 (t := t) (χ := χ) hχout
  have h4096 : (4096 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := by
    calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * t) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : ‖relCoeff264 (W482 t) χ‖ ^ 2 ≤ 1 / 4096 := by
    calc ‖relCoeff264 (W482 t) χ‖ ^ 2 ≤ (((2 : ℝ) ^ t)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ((2 : ℝ) ^ (2 * t))⁻¹ := by
          rw [inv_pow, ← pow_mul, mul_comm t 2]
      _ ≤ (4096 : ℝ)⁻¹ := by
          rw [← one_div ((2 : ℝ) ^ (2 * t)), ← one_div (4096 : ℝ)]
          exact one_div_le_one_div_of_le (by norm_num) h4096
      _ = 1 / 4096 := by norm_num
  rw [bohr_gammaS_half483 t, alphaX482 t, gammaW482 t] at hbound
  -- NOTE: do not `norm_num at hbound` here: it whnf-evaluates
  -- `‖relCoeff264 (W482 t) χ‖` through the sum over `G482 t`.
  have hmin : min (1 / 16 : ℝ) ((1 / 1024) * (1 : ℝ) ^ 2 *
      ((1 / 2) / (1 / 2))) = 1 / 1024 := by norm_num
  rw [hmin] at hbound
  linarith [hbound, hsq]

/-- **The absolute/prompt variant is false.** At `t = 6` the bent
level carrier `T = level483 6 = {0}` satisfies *every* hypothesis
of `GainAbs483` at `k = 1`, `εs = 1`, `ρ = 1/2` (carrier size
`4096/92160000 ≤ 1`, pointwise `g(0)=0`, absolute scaled deviation
`|0-1| = 1`, prompt in-span `1 ≤ (1/2)(16384/64) = 128`), but
every active `χ` has `‖rel_W χ‖² ≤ 2^{-12} = 1/4096 < 1/1024 =
min(1/16, (1/1024)·1²·1)`.  Note this uses the *absolute*
deviation and the *prompt* (non-sharp) in-span bound: the same
datum fails the upper deviation of `ProdCond482`
(`scaledDisc = 0`) and the sharp `OutSpanDev452` bound
(`sharp_outspan_fails483`). -/
theorem not_gainAbs483 : ¬ @GainAbs483 (G482 6) _ _ _ :=
  not_gainAbs483_bent (t := 6) (by norm_num) (by norm_num)

end

#print axioms row_W483
#print axioms level_eq_singleton483
#print axioms inSum448_eq_one483
#print axioms centredIn_eq_zero483
#print axioms bohr_gammaS_half483
#print axioms sharp_outspan_fails483
#print axioms no_pointwise_upper483
#print axioms not_gainAbs483_bent
#print axioms not_gainAbs483

end Erdos787Analytic.Sub492Bent
