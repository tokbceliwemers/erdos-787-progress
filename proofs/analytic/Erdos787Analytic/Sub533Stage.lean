import Mathlib

/-!
# Sub491 (scratch): stage-failure impossibility via Suen/FKG — decision

Scratch only: `C:\Temp\opencode\sub491_stage.lean` (+ `.md`).
Namespace `Sub491Stage`. Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub491_stage.lean`. No `sorry`.

## Agent A quoted (read in full)

`C:\Temp\opencode\sub491_janson.lean` (namespace `Sub491Janson`), §5:

```
theorem exists_noPair_subset491 (A Y : Finset ℤ) (k : ℕ) (α₀ : ℝ)
    (hα0 : 0 ≤ α₀) (hα1 : α₀ ≤ 1)
    (hsize : 2 * (k : ℝ) ≤ (A.card : ℝ) * α₀ ^ k)
    (hpool : ∀ S ⊆ A, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Y) → S.card < k →
      (A.card : ℝ) * α₀ ^ S.card ≤ (Pool491 (edgeZ491 Y) A S).card + (S.card : ℝ)) :
    ∃ U ⊆ A, U.card = k ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y
```

with `PoolHyp491 E A α₀ k := ∀ i < k, ∀ S ∈ Good491 E A i,
(A.card:ℝ)·α₀^i ≤ (Pool491 E A S).card + i` and `Pool491 E A S =
A.filter (fun b => b ∉ S ∧ ∀ a ∈ S, ¬ E a b)` (Agent A §§1–2). Agent A also
proved the naive fixed-size Janson bound false (`no_pairFree_complete491`,
`indep_parity_card_le_two491`). **The pool hypothesis is false at produced
tuples in general** (see `.md` §2: dense-prefix `Y`, concentrated `Ã`, even
singleton pools are empty), so Agent A's theorem does not discharge here.

## What is proved here (the FKG route, with its exact extra hypothesis)

* `fkg491`: Harris/FKG for the Bernoulli product measure over subsets of a
  finset, by coordinate induction. **No pool/dependency hypothesis** — this
  part of the prompt's sketch is correct.
* `jansonBernoulli491`: `P_B(Z=0) ≥ (1-q²)^|P|`, by FKG iteration over the
  decreasing events `¬A_e`. Also unconditional (given `e.1≠e.2`, `e⊆A`).
* `aRatio_step491`, `aRatio_mono491`: the proportion `a_k` of pair-free
  `k`-subsets is decreasing in `k` (double counting of incidences).
* `transfer491`: `a_{kf} ≥ (1-q²)^|P| − tail491 q n kf`, where
  `tail491 q n kf = P(Bin(n,q) < kf)`. This inequality is true, but it is
  **useful only under the dominance hypothesis**
  `tail491 q n kf < (1-q²)^|P|` — and that dominance is **not** implied by
  the produced scale facts (`log|Ã| ≳ kf^13/2048`, `kf ≥ 115200·C₁²`):
  with mean `K=nq`, `(1-q²)^|P| ≈ exp(−ρK²/2)` (`ρ` = `Y`-pair density)
  while the tail is `≈ exp(−K·log(K/kf))`; for `ρ` bounded away from `0`
  the lower bound is far below the tail for every `K` (`.md` §3). The
  prompt's displayed chain `exp(−kf⁴) − exp(−c·kf²)` is negative for the
  same reason. `chernoff491` formalises the tail upper bound that makes
  this comparison explicit.
* `exists_noPair491` / `stageFailureImpossible491`: existence of a pair-free
  `kf`-subset of `Ã ⊆ X`, resp. impossibility of `ThresholdData`'s `hno`
  field on `X`, **modulo the explicit dominance hypothesis `hdom`**.
* `no_unconditional_scale491`: refutation of any scale-only claim: for
  every prescribed log-threshold there are `A, Y` with `log|A|` above it,
  `2 ≤ kf ≤ |A|`, and **no** pair-free `kf`-subset (complete sum graph:
  `A = [0,N)`, `Y = [0,2N)`). Hence stage-failure impossibility from
  `log|Ã| ≫ kf⁴` alone is **false**; some density/equidistribution input
  bounding `ρ` (equivalently, discharging `hdom` for some `q`) is
  indispensable and is not among the produced facts quoted in the `.md`.
-/

namespace Erdos787Analytic.Sub533Stage

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## §1. Bernoulli product measure over subsets, expectation -/

/-- Bernoulli weight of `U ⊆ A` at inclusion probability `q`. -/
noncomputable def wt491 (q : ℝ) (A U : Finset α) : ℝ :=
  q ^ U.card * (1 - q) ^ (A.card - U.card)

/-- Expectation over `U ⊆ A` under Bernoulli(`q`) product measure. -/
noncomputable def expct491 (q : ℝ) (A : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ U ∈ A.powerset, wt491 q A U * f U

theorem wt491_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A U : Finset α) :
    0 ≤ wt491 q A U :=
  mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)

theorem expct491_congr {q : ℝ} {A : Finset α} {f g : Finset α → ℝ}
    (h : ∀ U ⊆ A, f U = g U) : expct491 q A f = expct491 q A g :=
  Finset.sum_congr rfl fun U hU => by rw [h U (Finset.mem_powerset.mp hU)]

theorem expct491_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {A : Finset α}
    {f : Finset α → ℝ} (hf : ∀ U ⊆ A, 0 ≤ f U) : 0 ≤ expct491 q A f :=
  Finset.sum_nonneg fun U hU =>
    mul_nonneg (wt491_nonneg hq0 hq1 A U) (hf U (Finset.mem_powerset.mp hU))

theorem expct491_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {A : Finset α}
    {f g : Finset α → ℝ} (h : ∀ U ⊆ A, f U ≤ g U) :
    expct491 q A f ≤ expct491 q A g :=
  Finset.sum_le_sum fun U hU =>
    mul_le_mul_of_nonneg_left (h U (Finset.mem_powerset.mp hU))
      (wt491_nonneg hq0 hq1 A U)

theorem expct491_zero (q : ℝ) (A : Finset α) :
    expct491 q A (fun _ => 0) = 0 := by
  simp [expct491]

theorem expct491_neg (q : ℝ) (A : Finset α) (f : Finset α → ℝ) :
    expct491 q A (fun U => -f U) = -expct491 q A f := by
  simp [expct491, mul_neg, Finset.sum_neg_distrib]

/-- Splitting off one coordinate: conditioning on `x ∈ U` or not. -/
theorem expct491_insert {x : α} {s : Finset α} (hx : x ∉ s) (q : ℝ)
    (f : Finset α → ℝ) :
    expct491 q (insert x s) f
      = (1 - q) * expct491 q s f
        + q * expct491 q s (fun U => f (insert x U)) := by
  have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro U hU hUim
    obtain ⟨V, -, rfl⟩ := Finset.mem_image.mp hUim
    exact hx (Finset.mem_powerset.mp hU (Finset.mem_insert_self x V))
  have hinj : Set.InjOn (insert x : Finset α → Finset α)
      (↑(s.powerset) : Set (Finset α)) := by
    intro U hU V hV heq
    have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hU) h)
    have hxV : x ∉ V := fun h => hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hV) h)
    calc U = (insert x U).erase x := (Finset.erase_insert hxU).symm
      _ = (insert x V).erase x := by rw [heq]
      _ = V := Finset.erase_insert hxV
  have hcardins : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
  unfold expct491
  rw [Finset.powerset_insert, Finset.sum_union hdisj]
  have h1 : ∑ U ∈ s.powerset, wt491 q (insert x s) U * f U
      = (1 - q) * ∑ U ∈ s.powerset, wt491 q s U * f U := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    have hcardU : U.card ≤ s.card :=
      Finset.card_le_card (Finset.mem_powerset.mp hU)
    have hexp : (insert x s).card - U.card = (s.card - U.card) + 1 := by
      rw [hcardins]; omega
    simp only [wt491, hexp, pow_succ]
    ring
  have h2 : ∑ U ∈ s.powerset.image (insert x), wt491 q (insert x s) U * f U
      = q * ∑ U ∈ s.powerset, wt491 q s U * f (insert x U) := by
    rw [Finset.mul_sum, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro U hU
    have hUs : U ⊆ s := Finset.mem_powerset.mp hU
    have hxU : x ∉ U := fun h => hx (hUs h)
    have hcardU : U.card ≤ s.card := Finset.card_le_card hUs
    have hexp : (insert x s).card - (insert x U).card = s.card - U.card := by
      rw [hcardins, Finset.card_insert_of_notMem hxU]; omega
    unfold wt491
    rw [hexp, Finset.card_insert_of_notMem hxU, pow_succ]
    ring
  rw [h1, h2]

/-- Total mass is `1`. -/
theorem expct491_one (q : ℝ) : ∀ A : Finset α,
    expct491 q A (fun _ => 1) = 1 := by
  intro A
  induction A using Finset.induction with
  | empty => simp [expct491, wt491]
  | insert x s hx ih =>
    rw [expct491_insert hx q (fun _ => 1), ih]
    simp

/-- `P(x ∉ U) = 1 - q` for `x ∈ A`. -/
theorem expct491_indicator_notMem {q : ℝ} {A : Finset α} {x : α} (hx : x ∈ A) :
    expct491 q A (fun U => if x ∈ U then (0 : ℝ) else 1) = 1 - q := by
  conv_lhs => rw [← Finset.insert_erase hx]
  rw [expct491_insert (Finset.notMem_erase x A) q]
  have e1 : expct491 q (A.erase x) (fun U => if x ∈ U then (0 : ℝ) else 1) = 1 := by
    calc expct491 q (A.erase x) (fun U => if x ∈ U then (0 : ℝ) else 1)
        = expct491 q (A.erase x) (fun _ => (1 : ℝ)) :=
          expct491_congr (fun U hU => by
            have hxU : x ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
            simp [hxU])
      _ = 1 := expct491_one q _
  have e2 : expct491 q (A.erase x)
      (fun U => (fun U => if x ∈ U then (0 : ℝ) else 1) (insert x U)) = 0 := by
    calc expct491 q (A.erase x)
          (fun U => (fun U => if x ∈ U then (0 : ℝ) else 1) (insert x U))
        = expct491 q (A.erase x) (fun _ => (0 : ℝ)) :=
          expct491_congr (fun U _ => by
            show (if x ∈ insert x U then (0 : ℝ) else 1) = 0
            rw [if_pos (Finset.mem_insert_self x U)])
      _ = 0 := expct491_zero q _
  rw [e1, e2]
  ring

/-! ## §2. FKG (Harris) inequality by coordinate induction -/

/-- Monotonicity w.r.t. `⊆` on subsets of `A`. -/
def MonoOn491 (A : Finset α) (f : Finset α → ℝ) : Prop :=
  ∀ U ⊆ A, ∀ V ⊆ A, U ⊆ V → f U ≤ f V

/-- Antitonicity w.r.t. `⊆` on subsets of `A`. -/
def AntiOn491 (A : Finset α) (f : Finset α → ℝ) : Prop :=
  ∀ U ⊆ A, ∀ V ⊆ A, U ⊆ V → f V ≤ f U

/-- **FKG/Harris:** for increasing `f, g`, `E[fg] ≥ E[f]·E[g]`.
No dependency/pool hypothesis: pure product-measure induction. -/
theorem fkg491 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (A : Finset α) (f g : Finset α → ℝ),
      MonoOn491 A f → MonoOn491 A g →
      expct491 q A f * expct491 q A g ≤ expct491 q A (fun U => f U * g U) := by
  intro A
  induction A using Finset.induction with
  | empty =>
    intro f g _ _
    simp [expct491, wt491]
  | insert x s hx ih =>
    intro f g hf hg
    have hssub : s ⊆ insert x s := Finset.subset_insert x s
    have hf0 : MonoOn491 s f :=
      fun U hU V hV hUV => hf U (hU.trans hssub) V (hV.trans hssub) hUV
    have hg0 : MonoOn491 s g :=
      fun U hU V hV hUV => hg U (hU.trans hssub) V (hV.trans hssub) hUV
    have hf1 : MonoOn491 s (fun U => f (insert x U)) := by
      intro U hU V hV hUV
      exact hf (insert x U)
        (Finset.insert_subset (Finset.mem_insert_self x s) (hU.trans hssub))
        (insert x V)
        (Finset.insert_subset (Finset.mem_insert_self x s) (hV.trans hssub))
        (Finset.insert_subset_insert x hUV)
    have hg1 : MonoOn491 s (fun U => g (insert x U)) := by
      intro U hU V hV hUV
      exact hg (insert x U)
        (Finset.insert_subset (Finset.mem_insert_self x s) (hU.trans hssub))
        (insert x V)
        (Finset.insert_subset (Finset.mem_insert_self x s) (hV.trans hssub))
        (Finset.insert_subset_insert x hUV)
    have hfg0 := ih f g hf0 hg0
    have hfg1 := ih (fun U => f (insert x U)) (fun U => g (insert x U)) hf1 hg1
    have hf01 : expct491 q s f ≤ expct491 q s (fun U => f (insert x U)) :=
      expct491_le hq0 hq1 fun U hU =>
        hf U (hU.trans hssub) (insert x U)
          (Finset.insert_subset (Finset.mem_insert_self x s) (hU.trans hssub))
          (Finset.subset_insert x U)
    have hg01 : expct491 q s g ≤ expct491 q s (fun U => g (insert x U)) :=
      expct491_le hq0 hq1 fun U hU =>
        hg U (hU.trans hssub) (insert x U)
          (Finset.insert_subset (Finset.mem_insert_self x s) (hU.trans hssub))
          (Finset.subset_insert x U)
    rw [expct491_insert hx q f, expct491_insert hx q g,
      expct491_insert hx q (fun U => f U * g U)]
    have hc0 : (0 : ℝ) ≤ (1 - q)
        * (expct491 q s (fun U => f U * g U)
          - expct491 q s f * expct491 q s g) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hfg0)
    have hc1 : (0 : ℝ) ≤ q
        * (expct491 q s (fun U => f (insert x U) * g (insert x U))
          - expct491 q s (fun U => f (insert x U))
            * expct491 q s (fun U => g (insert x U))) :=
      mul_nonneg hq0 (sub_nonneg.mpr hfg1)
    have hcross : (0 : ℝ) ≤ q * (1 - q)
        * (expct491 q s (fun U => f (insert x U)) - expct491 q s f)
        * (expct491 q s (fun U => g (insert x U)) - expct491 q s g) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg hq0 (by linarith)) (sub_nonneg.mpr hf01))
        (sub_nonneg.mpr hg01)
    nlinarith [hc0, hc1, hcross]

/-- FKG for decreasing functions (apply `fkg491` to `-f, -g`). -/
theorem fkg_decreasing491 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset α} {f g : Finset α → ℝ}
    (hf : AntiOn491 A f) (hg : AntiOn491 A g) :
    expct491 q A f * expct491 q A g ≤ expct491 q A (fun U => f U * g U) := by
  have hmono_f : MonoOn491 A (fun U => -f U) :=
    fun U hU V hV hUV => neg_le_neg (hf U hU V hV hUV)
  have hmono_g : MonoOn491 A (fun U => -g U) :=
    fun U hU V hV hUV => neg_le_neg (hg U hU V hV hUV)
  have h := fkg491 hq0 hq1 A (fun U => -f U) (fun U => -g U) hmono_f hmono_g
  rw [expct491_neg, expct491_neg] at h
  have hprod : expct491 q A (fun U => (-f U) * (-g U))
      = expct491 q A (fun U => f U * g U) :=
    expct491_congr fun U _ => by ring
  rw [hprod] at h
  linarith [h]

/-! ## §3. Bernoulli Janson bound via FKG iteration -/

/-- Indicator that the pair `{a,b}` is not inside `U`. -/
def indPair491 (a b : α) (U : Finset α) : ℝ :=
  if a ∈ U ∧ b ∈ U then 0 else 1

theorem indPair491_nonneg (a b : α) (U : Finset α) : 0 ≤ indPair491 a b U := by
  unfold indPair491
  split_ifs <;> norm_num

theorem indPair491_le_one (a b : α) (U : Finset α) : indPair491 a b U ≤ 1 := by
  unfold indPair491
  split_ifs <;> norm_num

theorem antiOn_indPair491 (A : Finset α) (a b : α) :
    AntiOn491 A (indPair491 a b) := by
  intro U _ V _ hUV
  by_cases hV : a ∈ V ∧ b ∈ V
  · have : indPair491 a b V = 0 := if_pos hV
    rw [this]
    exact indPair491_nonneg a b U
  · have hU : ¬ (a ∈ U ∧ b ∈ U) :=
      fun h => hV ⟨hUV h.1, hUV h.2⟩
    simp [indPair491, hV, hU]

/-- `P(¬A_e) = 1 - q²` for a genuine pair `a ≠ b` inside `A`. -/
theorem expct491_indPair {q : ℝ} {A : Finset α} {a b : α}
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    expct491 q A (indPair491 a b) = 1 - q ^ 2 := by
  have hb1 : b ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  conv_lhs => rw [← Finset.insert_erase ha]
  rw [expct491_insert (Finset.notMem_erase a A) q (indPair491 a b)]
  have e1 : expct491 q (A.erase a) (indPair491 a b) = 1 := by
    calc expct491 q (A.erase a) (indPair491 a b)
        = expct491 q (A.erase a) (fun _ => (1 : ℝ)) :=
          expct491_congr (fun U hU => by
            have haU : a ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
            simp [indPair491, haU])
      _ = 1 := expct491_one q _
  have e2 : expct491 q (A.erase a) (fun U => indPair491 a b (insert a U)) = 1 - q := by
    have hcong : expct491 q (A.erase a) (fun U => indPair491 a b (insert a U))
        = expct491 q (A.erase a) (fun U => if b ∈ U then (0 : ℝ) else 1) :=
      expct491_congr fun U _ => by
        by_cases hbU : b ∈ U
        · have hbI : b ∈ insert a U := Finset.mem_insert_of_mem hbU
          simp [indPair491, hbU, hbI]
        · have hbI : b ∉ insert a U := by
            simp [Finset.mem_insert, hbU, Ne.symm hab]
          simp [indPair491, hbU, hbI]
    rw [hcong]
    exact expct491_indicator_notMem hb1
  rw [e1, e2]
  ring

/-- Product of the `¬A_e` indicators over an edge set `P`. -/
def noEdgeInd491 (P : Finset (α × α)) (U : Finset α) : ℝ :=
  ∏ e ∈ P, indPair491 e.1 e.2 U

theorem antiOn_noEdgeInd491 (A : Finset α) (P : Finset (α × α)) :
    AntiOn491 A (noEdgeInd491 P) := by
  intro U hU V hV hUV
  unfold noEdgeInd491
  apply Finset.prod_le_prod₀
  · intro e _
    exact indPair491_nonneg e.1 e.2 V
  · intro e _
    exact antiOn_indPair491 A e.1 e.2 U hU V hV hUV

theorem noEdgeInd491_eq_ite (P : Finset (α × α)) (U : Finset α) :
    noEdgeInd491 P U
      = if (∀ e ∈ P, ¬ (e.1 ∈ U ∧ e.2 ∈ U)) then (1 : ℝ) else 0 := by
  by_cases hgood : ∀ e ∈ P, ¬ (e.1 ∈ U ∧ e.2 ∈ U)
  · rw [if_pos hgood]
    unfold noEdgeInd491
    apply Finset.prod_eq_one
    intro e he
    simp [indPair491, hgood e he]
  · rw [if_neg hgood]
    push_neg at hgood
    obtain ⟨e, he, heU⟩ := hgood
    unfold noEdgeInd491
    exact Finset.prod_eq_zero he (by simp [indPair491, heU])

/-- **Bernoulli Janson bound:** `P_B(Z=0) ≥ (1-q²)^|P|`, by FKG iteration.
No pool or dependency hypothesis. -/
theorem jansonBernoulli491 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset α} :
    ∀ P : Finset (α × α),
      (∀ e ∈ P, e.1 ≠ e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A) →
      (1 - q ^ 2) ^ P.card ≤ expct491 q A (noEdgeInd491 P) := by
  intro P
  induction P using Finset.induction with
  | empty =>
    intro _
    have h1 : expct491 q A (noEdgeInd491 (∅ : Finset (α × α))) = 1 := by
      calc expct491 q A (noEdgeInd491 (∅ : Finset (α × α)))
          = expct491 q A (fun _ => (1 : ℝ)) :=
            expct491_congr (fun U _ => by simp [noEdgeInd491])
        _ = 1 := expct491_one q _
    simp [h1]
  | insert e P he ih =>
    intro hedge
    have hedgeP : ∀ e' ∈ P, e'.1 ≠ e'.2 ∧ e'.1 ∈ A ∧ e'.2 ∈ A :=
      fun e' he' => hedge e' (Finset.mem_insert_of_mem he')
    obtain ⟨hne, haA, hbA⟩ := hedge e (Finset.mem_insert_self e P)
    have hsplit : expct491 q A (noEdgeInd491 (insert e P))
        = expct491 q A (fun U => indPair491 e.1 e.2 U * noEdgeInd491 P U) :=
      expct491_congr fun U _ => by
        simp [noEdgeInd491, Finset.prod_insert he]
    rw [hsplit]
    have hfkg := fkg_decreasing491 hq0 hq1 (antiOn_indPair491 A e.1 e.2)
      (antiOn_noEdgeInd491 A P)
    have hind := expct491_indPair (q := q) hne haA hbA
    have hih := ih hedgeP
    have hnn : (0 : ℝ) ≤ 1 - q ^ 2 := by
      have h2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
      linarith
    calc (1 - q ^ 2) ^ (insert e P).card
        = (1 - q ^ 2) * (1 - q ^ 2) ^ P.card := by
          rw [Finset.card_insert_of_notMem he, pow_succ']
      _ = expct491 q A (indPair491 e.1 e.2) * (1 - q ^ 2) ^ P.card := by
          rw [hind]
      _ ≤ expct491 q A (indPair491 e.1 e.2) * expct491 q A (noEdgeInd491 P) :=
          mul_le_mul_of_nonneg_left hih
            (by rw [hind]; exact hnn)
      _ ≤ expct491 q A (fun U => indPair491 e.1 e.2 U * noEdgeInd491 P U) :=
          hfkg

/-! ## §4. Good sets, the ratio `a_k`, and monotonicity in `k` -/

/-- `U` contains no `P`-pair. -/
def goodPred491 (P : Finset (α × α)) (U : Finset α) : Prop :=
  ∀ e ∈ P, ¬ (e.1 ∈ U ∧ e.2 ∈ U)

instance decidableGoodPred491 (P : Finset (α × α)) (U : Finset α) :
    Decidable (goodPred491 P U) := by
  unfold goodPred491
  infer_instance

/-- Pair-free `k`-subsets of `A`. -/
def Good491 (A : Finset α) (P : Finset (α × α)) (k : ℕ) : Finset (Finset α) :=
  (A.powersetCard k).filter (goodPred491 P)

theorem mem_good491 {A : Finset α} {P : Finset (α × α)} {k : ℕ} {U : Finset α} :
    U ∈ Good491 A P k ↔ U ⊆ A ∧ U.card = k ∧ goodPred491 P U := by
  simp [Good491, Finset.mem_powersetCard, and_assoc]

theorem goodPred491_mono {P : Finset (α × α)} {S T : Finset α}
    (hST : S ⊆ T) (hT : goodPred491 P T) : goodPred491 P S :=
  fun e he h => hT e he ⟨hST h.1, hST h.2⟩

theorem good_card_le_choose (A : Finset α) (P : Finset (α × α)) (k : ℕ) :
    (Good491 A P k).card ≤ A.card.choose k := by
  calc (Good491 A P k).card ≤ (A.powersetCard k).card :=
        Finset.card_filter_le _ _
    _ = A.card.choose k := Finset.card_powersetCard k A

/-- `a_k` = proportion of pair-free `k`-subsets. -/
noncomputable def aRatio491 (A : Finset α) (P : Finset (α × α)) (k : ℕ) : ℝ :=
  ((Good491 A P k).card : ℝ) / ((A.card.choose k : ℕ) : ℝ)

theorem aRatio491_nonneg (A : Finset α) (P : Finset (α × α)) (k : ℕ) :
    0 ≤ aRatio491 A P k :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem aRatio491_le_one {A : Finset α} {P : Finset (α × α)} {k : ℕ}
    (hk : k ≤ A.card) : aRatio491 A P k ≤ 1 := by
  unfold aRatio491
  rw [div_le_one (by exact_mod_cast Nat.choose_pos hk)]
  exact_mod_cast good_card_le_choose A P k

theorem filter_subset_eq_powersetCard491 {A : Finset α} {P : Finset (α × α)}
    {k : ℕ} {T : Finset α} (hT : T ∈ Good491 A P (k + 1)) :
    (Good491 A P k).filter (· ⊆ T) = T.powersetCard k := by
  obtain ⟨hTsub, -, hTgood⟩ := mem_good491.mp hT
  ext S
  simp only [Finset.mem_filter, mem_good491, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hcard, -⟩, hST⟩
    exact ⟨hST, hcard⟩
  · rintro ⟨hST, hcard⟩
    exact ⟨⟨hST.trans hTsub, hcard, goodPred491_mono hST hTgood⟩, hST⟩

theorem choose_succ_self491 (k : ℕ) : Nat.choose (k + 1) k = k + 1 := by
  have h := Nat.choose_symm (n := k + 1) (k := k) (by omega)
  simpa using h.symm

/-- **Incidence count:** `(k+1)·|Good_{k+1}| ≤ (n-k)·|Good_k|`. -/
theorem incidence491 {A : Finset α} {P : Finset (α × α)} {k : ℕ} :
    (k + 1) * (Good491 A P (k + 1)).card
      ≤ (A.card - k) * (Good491 A P k).card := by
  have hsum_eq : (k + 1) * (Good491 A P (k + 1)).card
      = ∑ T ∈ Good491 A P (k + 1), ((Good491 A P k).filter (· ⊆ T)).card := by
    calc (k + 1) * (Good491 A P (k + 1)).card
        = ∑ _T ∈ Good491 A P (k + 1), (k + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ T ∈ Good491 A P (k + 1), ((Good491 A P k).filter (· ⊆ T)).card := by
          apply Finset.sum_congr rfl
          intro T hT
          have hTcard : T.card = k + 1 := (mem_good491.mp hT).2.1
          rw [filter_subset_eq_powersetCard491 hT, Finset.card_powersetCard,
            hTcard, choose_succ_self491]
  have hswap : ∑ T ∈ Good491 A P (k + 1), ((Good491 A P k).filter (· ⊆ T)).card
      = ∑ S ∈ Good491 A P k,
          ((Good491 A P (k + 1)).filter (fun T => S ⊆ T)).card := by
    calc ∑ T ∈ Good491 A P (k + 1), ((Good491 A P k).filter (· ⊆ T)).card
        = ∑ T ∈ Good491 A P (k + 1), ∑ S ∈ Good491 A P k,
            (if S ⊆ T then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun T _ => Finset.card_filter _ _
      _ = ∑ S ∈ Good491 A P k, ∑ T ∈ Good491 A P (k + 1),
            (if S ⊆ T then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ S ∈ Good491 A P k,
            ((Good491 A P (k + 1)).filter (fun T => S ⊆ T)).card :=
          Finset.sum_congr rfl fun S _ => (Finset.card_filter _ _).symm
  have hbound : ∀ S ∈ Good491 A P k,
      ((Good491 A P (k + 1)).filter (fun T => S ⊆ T)).card ≤ A.card - k := by
    intro S hS
    obtain ⟨hSsub, hScard, -⟩ := mem_good491.mp hS
    calc ((Good491 A P (k + 1)).filter (fun T => S ⊆ T)).card
        ≤ ((A \ S).powersetCard 1).card := by
          apply Finset.card_le_card_of_injOn (fun T => T \ S)
          · intro T hT
            obtain ⟨hTgood, hST⟩ := Finset.mem_filter.mp hT
            obtain ⟨hTsub, hTcard, -⟩ := mem_good491.mp hTgood
            refine Finset.mem_powersetCard.mpr
              ⟨Finset.sdiff_subset_sdiff hTsub (Finset.Subset.refl S), ?_⟩
            rw [Finset.card_sdiff_of_subset hST, hTcard, hScard]
            omega
          · intro T1 h1 T2 h2 heq
            obtain ⟨-, hS1⟩ := Finset.mem_filter.mp h1
            obtain ⟨-, hS2⟩ := Finset.mem_filter.mp h2
            have heq' : T1 \ S = T2 \ S := heq
            calc T1 = (T1 \ S) ∪ S := (Finset.sdiff_union_of_subset hS1).symm
              _ = (T2 \ S) ∪ S := by rw [heq']
              _ = T2 := Finset.sdiff_union_of_subset hS2
      _ = (A \ S).card := by
          rw [Finset.card_powersetCard, Nat.choose_one_right]
      _ = A.card - k := by
          rw [Finset.card_sdiff_of_subset hSsub, hScard]
  calc (k + 1) * (Good491 A P (k + 1)).card
      = ∑ S ∈ Good491 A P k,
          ((Good491 A P (k + 1)).filter (fun T => S ⊆ T)).card := by
        rw [hsum_eq, hswap]
    _ ≤ ∑ _S ∈ Good491 A P k, (A.card - k) :=
        Finset.sum_le_sum hbound
    _ = (A.card - k) * (Good491 A P k).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Monotonicity step:** `a_{k+1} ≤ a_k`. -/
theorem aRatio_step491 {A : Finset α} {P : Finset (α × α)} {k : ℕ}
    (hk : k < A.card) : aRatio491 A P (k + 1) ≤ aRatio491 A P k := by
  have hinc : ((k + 1 : ℕ) : ℝ) * ((Good491 A P (k + 1)).card : ℝ)
      ≤ ((A.card - k : ℕ) : ℝ) * ((Good491 A P k).card : ℝ) := by
    exact_mod_cast incidence491 (A := A) (P := P) (k := k)
  have hid : ((A.card.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
      = ((A.card.choose k : ℕ) : ℝ) * ((A.card - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq A.card k
  have hC1 : (0 : ℝ) < ((A.card.choose (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hC0 : (0 : ℝ) < ((A.card.choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk.le
  unfold aRatio491
  rw [div_le_div_iff₀ hC1 hC0]
  have hmul : ((k + 1 : ℕ) : ℝ)
        * (((Good491 A P (k + 1)).card : ℝ) * ((A.card.choose k : ℕ) : ℝ))
      ≤ ((k + 1 : ℕ) : ℝ)
        * (((Good491 A P k).card : ℝ) * ((A.card.choose (k + 1) : ℕ) : ℝ)) := by
    calc ((k + 1 : ℕ) : ℝ)
          * (((Good491 A P (k + 1)).card : ℝ) * ((A.card.choose k : ℕ) : ℝ))
        = ((A.card.choose k : ℕ) : ℝ)
          * (((k + 1 : ℕ) : ℝ) * ((Good491 A P (k + 1)).card : ℝ)) := by ring
      _ ≤ ((A.card.choose k : ℕ) : ℝ)
          * (((A.card - k : ℕ) : ℝ) * ((Good491 A P k).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hinc hC0.le
      _ = ((k + 1 : ℕ) : ℝ)
          * (((Good491 A P k).card : ℝ) * ((A.card.choose (k + 1) : ℕ) : ℝ)) := by
          linear_combination -((Good491 A P k).card : ℝ) * hid
  exact le_of_mul_le_mul_left hmul (by exact_mod_cast Nat.succ_pos k)

theorem aRatio_add_le491 {A : Finset α} {P : Finset (α × α)} {kf : ℕ} :
    ∀ d : ℕ, kf + d ≤ A.card → aRatio491 A P (kf + d) ≤ aRatio491 A P kf := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hle
    have hstep := aRatio_step491 (A := A) (P := P) (k := kf + d) (by omega)
    have hih := ih (by omega)
    have heq : kf + (d + 1) = (kf + d) + 1 := by ring
    rw [heq]
    exact le_trans hstep hih

/-- **`a_k` decreasing:** `kf ≤ k ≤ n → a_k ≤ a_{kf}`. -/
theorem aRatio_mono491 {A : Finset α} {P : Finset (α × α)} {kf k : ℕ}
    (hkk : kf ≤ k) (hk : k ≤ A.card) :
    aRatio491 A P k ≤ aRatio491 A P kf := by
  have h := aRatio_add_le491 (A := A) (P := P) (kf := kf) (k - kf) (by omega)
  rwa [Nat.add_sub_cancel' hkk] at h

/-! ## §5. Binomial probabilities, transfer, Chernoff bound -/

/-- Binomial probability `P(Bin(n,q) = k)`. -/
noncomputable def binomProb491 (q : ℝ) (n k : ℕ) : ℝ :=
  ((n.choose k : ℕ) : ℝ) * q ^ k * (1 - q) ^ (n - k)

theorem binomProb491_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n k : ℕ) :
    0 ≤ binomProb491 q n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
    (pow_nonneg (by linarith) _)

/-- Lower-tail probability `P(Bin(n,q) < kf)`. -/
noncomputable def tail491 (q : ℝ) (n kf : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (· < kf), binomProb491 q n k

theorem sum_binomProb491 (q : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomProb491 q n k = 1 := by
  calc ∑ k ∈ Finset.range (n + 1), binomProb491 q n k
      = ∑ k ∈ Finset.range (n + 1),
          q ^ k * (1 - q) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        unfold binomProb491
        ring
    _ = (q + (1 - q)) ^ n := (add_pow q (1 - q) n).symm
    _ = 1 := by simp

/-- Grouping subsets by cardinality. -/
theorem expct491_eq_sum_card {q : ℝ} {A : Finset α} (f : Finset α → ℝ) :
    expct491 q A f
      = ∑ k ∈ Finset.range (A.card + 1),
          ∑ U ∈ A.powersetCard k, wt491 q A U * f U := by
  unfold expct491
  have hmaps : ∀ U ∈ A.powerset, U.card ∈ Finset.range (A.card + 1) :=
    fun U hU => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hU)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun U => wt491 q A U * f U)]
  apply Finset.sum_congr rfl
  intro k _
  have hfilter : A.powerset.filter (fun U => U.card = k) = A.powersetCard k := by
    ext U
    simp [Finset.mem_powersetCard]
  rw [hfilter]

/-- Decomposition of `P_B(Z=0)` over `k = |U|`. -/
theorem expct491_noEdgeInd_eq_sum {q : ℝ} {A : Finset α}
    {P : Finset (α × α)} :
    expct491 q A (noEdgeInd491 P)
      = ∑ k ∈ Finset.range (A.card + 1),
          binomProb491 q A.card k * aRatio491 A P k := by
  rw [expct491_eq_sum_card]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ A.card := by
    have := Finset.mem_range.mp hk
    omega
  have hCne : (((A.card.choose k : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk_le).ne'
  have hwt : ∑ U ∈ A.powersetCard k, wt491 q A U * noEdgeInd491 P U
      = (q ^ k * (1 - q) ^ (A.card - k))
        * ∑ U ∈ A.powersetCard k, noEdgeInd491 P U := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    have hcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
    unfold wt491
    rw [hcard]
  have hindsum : ∑ U ∈ A.powersetCard k, noEdgeInd491 P U
      = ((Good491 A P k).card : ℝ) := by
    calc ∑ U ∈ A.powersetCard k, noEdgeInd491 P U
        = ∑ U ∈ A.powersetCard k,
            (if goodPred491 P U then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro U _
          rw [noEdgeInd491_eq_ite]
          by_cases h : ∀ e ∈ P, ¬ (e.1 ∈ U ∧ e.2 ∈ U) <;> simp [h, goodPred491]
      _ = ((Good491 A P k).card : ℝ) := by
          unfold Good491
          rw [Finset.card_filter, Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro U _
          by_cases h : goodPred491 P U <;> simp [h]
  rw [hwt, hindsum]
  unfold binomProb491 aRatio491
  field_simp

/-- **`P_B(Z=0) ≤ tail + a_{kf}`** (grouping + monotonicity of `a_k`). -/
theorem expct491_noEdgeInd_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset α} {P : Finset (α × α)} {kf : ℕ} (hkf : kf ≤ A.card) :
    expct491 q A (noEdgeInd491 P) ≤ tail491 q A.card kf + aRatio491 A P kf := by
  rw [expct491_noEdgeInd_eq_sum]
  have hsplit : ∑ k ∈ Finset.range (A.card + 1),
        binomProb491 q A.card k * aRatio491 A P k
      = (∑ k ∈ (Finset.range (A.card + 1)).filter (· < kf),
          binomProb491 q A.card k * aRatio491 A P k)
        + ∑ k ∈ (Finset.range (A.card + 1)).filter (fun k => ¬ k < kf),
          binomProb491 q A.card k * aRatio491 A P k :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hsmall : ∑ k ∈ (Finset.range (A.card + 1)).filter (· < kf),
        binomProb491 q A.card k * aRatio491 A P k
      ≤ tail491 q A.card kf := by
    unfold tail491
    apply Finset.sum_le_sum
    intro k hk
    have hk_le : k ≤ A.card := by
      have h1 : k ∈ Finset.range (A.card + 1) := (Finset.mem_filter.mp hk).1
      have := Finset.mem_range.mp h1
      omega
    calc binomProb491 q A.card k * aRatio491 A P k
        ≤ binomProb491 q A.card k * 1 :=
          mul_le_mul_of_nonneg_left (aRatio491_le_one hk_le)
            (binomProb491_nonneg hq0 hq1 _ _)
      _ = binomProb491 q A.card k := mul_one _
  have hlarge : ∑ k ∈ (Finset.range (A.card + 1)).filter (fun k => ¬ k < kf),
        binomProb491 q A.card k * aRatio491 A P k
      ≤ aRatio491 A P kf := by
    calc ∑ k ∈ (Finset.range (A.card + 1)).filter (fun k => ¬ k < kf),
          binomProb491 q A.card k * aRatio491 A P k
        ≤ ∑ k ∈ (Finset.range (A.card + 1)).filter (fun k => ¬ k < kf),
          binomProb491 q A.card k * aRatio491 A P kf := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : k ∈ Finset.range (A.card + 1) := (Finset.mem_filter.mp hk).1
          have hk2 : ¬ k < kf := (Finset.mem_filter.mp hk).2
          have hk_le : k ≤ A.card := by
            have := Finset.mem_range.mp hk1
            omega
          exact mul_le_mul_of_nonneg_left
            (aRatio_mono491 (by omega) hk_le) (binomProb491_nonneg hq0 hq1 _ _)
      _ = aRatio491 A P kf
          * ∑ k ∈ (Finset.range (A.card + 1)).filter (fun k => ¬ k < kf),
            binomProb491 q A.card k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ aRatio491 A P kf
          * ∑ k ∈ Finset.range (A.card + 1), binomProb491 q A.card k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ => binomProb491_nonneg hq0 hq1 _ _))
            (aRatio491_nonneg A P kf)
      _ = aRatio491 A P kf := by rw [sum_binomProb491]; ring
  linarith [hsmall, hlarge]

/-- **Transfer inequality:** combining FKG bound and grouping,
`a_{kf} ≥ (1-q²)^|P| − P(Bin(n,q) < kf)`. Useful only under dominance. -/
theorem transfer491 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset α} {P : Finset (α × α)}
    (hedge : ∀ e ∈ P, e.1 ≠ e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A)
    {kf : ℕ} (hkf : kf ≤ A.card) :
    (1 - q ^ 2) ^ P.card - tail491 q A.card kf ≤ aRatio491 A P kf := by
  have h1 := jansonBernoulli491 hq0 hq1 P hedge
  have h2 := expct491_noEdgeInd_le hq0 hq1 (A := A) (P := P) (kf := kf) hkf
  linarith

/-- **Chernoff lower-tail bound (exponential Markov):**
`P(Bin(n,q) < kf) ≤ exp(t·kf + n·q·(exp(−t) − 1))` for `t ≥ 0`. -/
theorem chernoff491 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (n kf : ℕ) :
    tail491 q n kf
      ≤ Real.exp ((t * (kf : ℝ)) + (n : ℝ) * q * (Real.exp (-t) - 1)) := by
  have hexp_pow : ∀ k : ℕ, (Real.exp (-t)) ^ k = Real.exp (-t * (k : ℝ)) := by
    intro k
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (· < kf),
      binomProb491 q n k
        ≤ Real.exp (t * (kf : ℝ))
          * (binomProb491 q n k * Real.exp (-t * (k : ℝ))) := by
    intro k hk
    have hklt : k < kf := (Finset.mem_filter.mp hk).2
    have hnn := binomProb491_nonneg hq0 hq1 n k
    have h1 : (1 : ℝ) ≤ Real.exp (t * ((kf : ℝ) - (k : ℝ))) :=
      Real.one_le_exp (mul_nonneg ht (by
        have : (k : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hklt.le
        linarith))
    have h2 : binomProb491 q n k * 1
        ≤ binomProb491 q n k * Real.exp (t * ((kf : ℝ) - (k : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 hnn
    have h3 : t * ((kf : ℝ) - (k : ℝ)) = t * (kf : ℝ) + (-t * (k : ℝ)) := by ring
    rw [h3, Real.exp_add] at h2
    calc binomProb491 q n k = binomProb491 q n k * 1 := (mul_one _).symm
      _ ≤ binomProb491 q n k
          * (Real.exp (t * (kf : ℝ)) * Real.exp (-t * (k : ℝ))) := h2
      _ = Real.exp (t * (kf : ℝ))
          * (binomProb491 q n k * Real.exp (-t * (k : ℝ))) := by ring
  have hsum1 : tail491 q n kf
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (· < kf),
          Real.exp (t * (kf : ℝ))
            * (binomProb491 q n k * Real.exp (-t * (k : ℝ))) :=
    Finset.sum_le_sum hterm
  have hsum2 : (∑ k ∈ (Finset.range (n + 1)).filter (· < kf),
          Real.exp (t * (kf : ℝ))
            * (binomProb491 q n k * Real.exp (-t * (k : ℝ))))
      ≤ ∑ k ∈ Finset.range (n + 1),
          Real.exp (t * (kf : ℝ))
            * (binomProb491 q n k * Real.exp (-t * (k : ℝ))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (binomProb491_nonneg hq0 hq1 _ _) (Real.exp_nonneg _)))
  have hinner : ∑ k ∈ Finset.range (n + 1),
        binomProb491 q n k * Real.exp (-t * (k : ℝ))
      = (1 - q + q * Real.exp (-t)) ^ n := by
    calc ∑ k ∈ Finset.range (n + 1),
          binomProb491 q n k * Real.exp (-t * (k : ℝ))
        = ∑ k ∈ Finset.range (n + 1),
            (q * Real.exp (-t)) ^ k * (1 - q) ^ (n - k)
              * ((n.choose k : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          unfold binomProb491
          rw [← hexp_pow k, mul_pow]
          ring
      _ = (q * Real.exp (-t) + (1 - q)) ^ n :=
          (add_pow (q * Real.exp (-t)) (1 - q) n).symm
      _ = (1 - q + q * Real.exp (-t)) ^ n := by ring_nf
  have hsum3 : (∑ k ∈ Finset.range (n + 1),
        Real.exp (t * (kf : ℝ))
          * (binomProb491 q n k * Real.exp (-t * (k : ℝ))))
      = Real.exp (t * (kf : ℝ)) * (1 - q + q * Real.exp (-t)) ^ n := by
    rw [← Finset.mul_sum, hinner]
  have hbase_nn : (0 : ℝ) ≤ 1 - q + q * Real.exp (-t) :=
    add_nonneg (by linarith) (mul_nonneg hq0 (Real.exp_nonneg _))
  have hbase_le : 1 - q + q * Real.exp (-t)
      ≤ Real.exp (q * (Real.exp (-t) - 1)) := by
    have h := Real.add_one_le_exp (q * (Real.exp (-t) - 1))
    have heq : (1 : ℝ) - q + q * Real.exp (-t)
        = 1 + q * (Real.exp (-t) - 1) := by ring
    rw [heq]
    linarith [h]
  have hpow_le : (1 - q + q * Real.exp (-t)) ^ n
      ≤ Real.exp ((n : ℝ) * (q * (Real.exp (-t) - 1))) := by
    have h := pow_le_pow_left₀ hbase_nn hbase_le n
    rw [← Real.exp_nat_mul] at h
    exact h
  calc tail491 q n kf
      ≤ Real.exp (t * (kf : ℝ)) * (1 - q + q * Real.exp (-t)) ^ n := by
        rw [← hsum3]
        exact le_trans hsum1 hsum2
    _ ≤ Real.exp (t * (kf : ℝ))
        * Real.exp ((n : ℝ) * (q * (Real.exp (-t) - 1))) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg _)
    _ = Real.exp ((t * (kf : ℝ)) + (n : ℝ) * q * (Real.exp (-t) - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ## §6. Sum graph: existence and stage-failure impossibility (conditional) -/

/-- Unordered `Y`-pairs in `A`. -/
def pairSetStage491 (A Y : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 ∈ Y)

theorem mem_pairSetStage491 {A Y : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ pairSetStage491 A Y ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 ∈ Y := by
  simp [pairSetStage491, Finset.mem_product, and_assoc]

theorem pairSetStage491_edges (A Y : Finset ℤ) :
    ∀ e ∈ pairSetStage491 A Y, e.1 ≠ e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A := by
  intro e he
  obtain ⟨h1, h2, hlt, -⟩ := mem_pairSetStage491.mp he
  exact ⟨ne_of_lt hlt, h1, h2⟩

/-- **Existence (conditional):** if the FKG lower bound dominates the
binomial lower tail (`hdom`), a pair-free `kf`-subset of `A` exists.
`hdom` is the exact extra hypothesis; it is *not* implied by size alone. -/
theorem exists_noPair491 (A Y : Finset ℤ) (kf : ℕ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hkf : kf ≤ A.card)
    (hdom : tail491 q A.card kf < (1 - q ^ 2) ^ (pairSetStage491 A Y).card) :
    ∃ U ⊆ A, U.card = kf ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y := by
  have htrans := transfer491 hq0 hq1 (pairSetStage491_edges A Y) hkf
  have ha_pos : 0 < aRatio491 A (pairSetStage491 A Y) kf :=
    lt_of_lt_of_le (sub_pos.mpr hdom) htrans
  have hCpos : (0 : ℝ) < ((A.card.choose kf : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkf
  have hGpos : (0 : ℝ) < ((Good491 A (pairSetStage491 A Y) kf).card : ℝ) := by
    have heq : ((Good491 A (pairSetStage491 A Y) kf).card : ℝ)
        = aRatio491 A (pairSetStage491 A Y) kf * ((A.card.choose kf : ℕ) : ℝ) := by
      unfold aRatio491
      rw [div_mul_cancel₀ _ (ne_of_gt hCpos)]
    rw [heq]
    exact mul_pos ha_pos hCpos
  have hcardpos : 0 < (Good491 A (pairSetStage491 A Y) kf).card := by
    exact_mod_cast hGpos
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hcardpos
  obtain ⟨hUsub, hUcard, hUgood⟩ := mem_good491.mp hU
  refine ⟨U, hUsub, hUcard, ?_⟩
  intro a ha b hb hab hsum
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have he : (a, b) ∈ pairSetStage491 A Y :=
      mem_pairSetStage491.mpr ⟨hUsub ha, hUsub hb, hlt, hsum⟩
    exact hUgood (a, b) he ⟨ha, hb⟩
  · have he : (b, a) ∈ pairSetStage491 A Y :=
      mem_pairSetStage491.mpr ⟨hUsub hb, hUsub ha, hgt, by rw [add_comm]; exact hsum⟩
    exact hUgood (b, a) he ⟨hb, ha⟩

/-- **Stage-failure impossibility (conditional):** `hno` on `X` is false
provided the dominance hypothesis `hdom` holds for some `Ã ⊆ X`.
This is exactly the negation of `ThresholdData`'s `hno` field
(`∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y`)
under the hypotheses stated; see the `.md` for why `hdom` is not
discharged at produced tuples by the quoted scale facts. -/
theorem stageFailureImpossible491 {X A Y : Finset ℤ} {kf : ℕ} {q : ℝ}
    (hAX : A ⊆ X) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hkf : kf ≤ A.card)
    (hdom : tail491 q A.card kf < (1 - q ^ 2) ^ (pairSetStage491 A Y).card) :
    ¬ ∀ K ⊆ X, K.card = kf →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y := by
  intro hno
  obtain ⟨U, hUsub, hUcard, hUno⟩ := exists_noPair491 A Y kf q hq0 hq1 hkf hdom
  obtain ⟨a, ha, b, hb, hab, hsum⟩ := hno U (hUsub.trans hAX) hUcard
  exact hUno a ha b hb hab hsum

/-! ## §7. Counterexample: no scale-only unconditional statement -/

/-- **Complete-graph refutation:** for every prescribed threshold `C`
there are `A, Y` with `log|A| ≥ C`, `2 = kf ≤ |A|`, and no pair-free
`kf`-subset. Hence no hypothesis of the form "`log|A|` large depending
only on `kf`" can imply existence. -/
theorem no_unconditional_scale491 :
    ¬ ∀ (A Y : Finset ℤ) (kf : ℕ), 2 ≤ kf → kf ≤ A.card →
      (kf : ℝ) ^ 4 ≤ Real.log (A.card : ℝ) →
      ∃ U ⊆ A, U.card = kf ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y := by
  intro hforall
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Real.exp 16) 3)
  have hN3 : (3 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNexp : Real.exp 16 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  set A : Finset ℤ := (Finset.range N).image (fun i : ℕ => (i : ℤ)) with hAdef
  set Y : Finset ℤ := (Finset.range (2 * N)).image (fun i : ℕ => (i : ℤ)) with hYdef
  have hAcard : A.card = N := by
    rw [hAdef, Finset.card_image_of_injOn, Finset.card_range]
    intro i _ j _ hij
    change (i : ℤ) = (j : ℤ) at hij
    exact_mod_cast hij
  have hlog : (2 : ℝ) ^ 4 ≤ Real.log (A.card : ℝ) := by
    have h16 : (16 : ℝ) = Real.log (Real.exp 16) := (Real.log_exp 16).symm
    have hle : Real.log (Real.exp 16) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Real.exp_pos 16) hNexp.le
    rw [hAcard]
    have h24 : (2 : ℝ) ^ 4 = 16 := by norm_num
    rw [h24, h16]
    exact hle
  obtain ⟨U, hUsub, hUcard, hUno⟩ :=
    hforall A Y 2 (le_refl 2) (by rw [hAcard]; exact hN2) hlog
  obtain ⟨a, b, hab, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have haU : a ∈ U := by rw [hUeq]; exact Finset.mem_insert_self a {b}
  have hbU : b ∈ U := by rw [hUeq]; simp
  have haA : a ∈ A := hUsub haU
  have hbA : b ∈ A := hUsub hbU
  rw [hAdef] at haA hbA
  obtain ⟨i, hi, hai⟩ := Finset.mem_image.mp haA
  obtain ⟨j, hj, hbj⟩ := Finset.mem_image.mp hbA
  have hiN : i < N := Finset.mem_range.mp hi
  have hjN : j < N := Finset.mem_range.mp hj
  have hsumY : a + b ∈ Y := by
    rw [hYdef]
    refine Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← hai, ← hbj, Nat.cast_add]
  exact hUno a haU b hbU hab hsumY

#print axioms fkg491
#print axioms jansonBernoulli491
#print axioms transfer491
#print axioms exists_noPair491
#print axioms stageFailureImpossible491
#print axioms no_unconditional_scale491

end Erdos787Analytic.Sub533Stage
