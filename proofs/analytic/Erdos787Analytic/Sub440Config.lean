import Erdos787Analytic.Sub437Scaled435
import Erdos787Analytic.Sub426Window425
import Erdos787Analytic.Sub431Faces429
import Erdos787Analytic.Sub252MainTerm
import Erdos787Analytic.GraphCount

/- Sub438 (scratch): collision bound, config-of-count, Dom438 arithmetic, and
   the density-iteration ledger, modulo the hypotheses stated verbatim in
   `Gain438`, `Vol438`, `Dom438` below. Scratch only; verify from
   proofs\analytic with `lake env lean C:\Temp\opencode\sub438_config.lean`.

   Reused notation/results: `Sub437Scaled435.Config` (line 19),
   `oneThirteenthThreshold C k = exp (C * k^13 * (log (2k) + 1)^9)`,
   Sub426 `q S r = (goodTuples (midpointGoodPred S) r).card` over the
   unfiltered good tuples, Sub91 `CollisionPair`/`prodGoodTuples` and the
   fiber injection `card_fiber_mul_card_le_prod`, GraphCount
   `weightedExpect`/`uniformWeight`, Sub252 `log_Dd_le252`. -/
open Erdos787Analytic Erdos787Analytic.Sub91SamplerGlue
open Erdos787Analytic.Sub31ZModConfig
open Classical

namespace Erdos787Analytic.Sub440Config
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Sample space: tuples in the product `∏ i, X' i`, as a fintype. -/
abbrev Ω438 {k N : ℕ} (X' : Fin k → Finset (ZMod N)) : Type :=
  ↥(Fintype.piFinset X')

/-- Product of the per-target densities over ordered pairs `i < j`:
    `∏_{i<j} γ_j`, with `γ_j` attached to the larger endpoint `j`. -/
def gammaProd438 {k : ℕ} (γ : Fin k → ℝ) : ℝ :=
  ∏ p : CollisionPair k, γ p.j

/-- Oriented kernel `F_ij(x,y) = 1_{W_j}(x_i + x_j) / γ_j` for `i < j`. -/
def kernel438 {k N : ℕ} (W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ)
    (x : Fin k → ZMod N) (p : CollisionPair k) : ℝ :=
  if x p.i + x p.j ∈ W p.j then (γ p.j)⁻¹ else 0

/-- Two-sided graph count `Z_[k] = E[∏_{i<j} F_ij]` for independent uniform
    coordinates on the parts `X' i`. -/
def Z438 {k N : ℕ} (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) : ℝ :=
  weightedExpect (uniformWeight (Ω := Ω438 X'))
    (fun x => ∏ p : CollisionPair k, kernel438 W γ x.val p)

/-- Collision domination hypothesis (verbatim form): the crude collision
    reserve `|pairs| / m` (with `|pairs| = Fintype.card (CollisionPair k)`,
    bounded by `k^2` below; this is `binom(k,2)` up to the crude bound)
    is `< 2^{-k} ∏_{i<j} γ_j`, where `m ≤ |X' i|` for all `i`. -/
def Dom438 {k N : ℕ} (_X' : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ) : Prop :=
  (Fintype.card (CollisionPair k) : ℝ) / (m : ℝ) <
    (1 / (2 : ℝ) ^ k) * gammaProd438 γ

/-- Bohr-volume hypothesis (verbatim form): the common part-size floor `m`
    is at least `N * α * exp (-C1 * k^10 * (log (2k) + 1)^7)`. Here `C1` is
    the absolute constant in the total-rank target `O(k^10 H^7)`,
    `H = log (2k) + 1` (handoff §4). -/
def Vol438 (C1 α : ℝ) (k N m : ℕ) : Prop :=
  (N : ℝ) * α *
      Real.exp (-(C1 * (k : ℝ) ^ 10 * (Real.log (2 * (k : ℝ)) + 1) ^ 7)) ≤
    (m : ℝ)

/-- Explicit threshold constant: `C438 = C1 + 20000` absorbs the
    `O(k^2 log (1/α))` density cost and the `C1 * k^10 * H^7` volume cost
    into `C438 * k^13 * H^9` (see `dom438_arith`). -/
def C438Of (C1 : ℝ) : ℝ := C1 + 20000

/-- Per-step gain hypothesis (verbatim form). At a density-iteration step
    with density vector `γ` (entries `γ_j ∈ (0,1]`, `γ_j = |W_j|/|B_j|`)
    passing to a sub-Bohr piece with density vector `γ'` dominating `γ`
    coordinatewise, failure of any of the three graph tests (handoff §2/§3:
    Row with tolerance `1/d`, `d = 9216 k^2`; C2; G2k) produces a coordinate
    gaining the stated factor:
    RowFail `⇒` factor `1 + c/d`, C2Fail `⇒` factor `1 + c/d`,
    G2kFail `⇒` factor `1 + c/k`, for an absolute `c > 0`. The three failure
    predicates are the graph-test failures of the step data; they are taken
    as parameters here and are not unfolded in this file. -/
def Gain438 (k : ℕ) (c : ℝ)
    (RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop) : Prop :=
  ∀ γ γ' : Fin k → ℝ,
    (∀ j, 0 < γ j) → (∀ j, γ' j ≤ 1) → (∀ j, γ j ≤ γ' j) →
      (RowFail γ → ∃ j, γ j * (1 + c / (9216 * (k : ℝ) ^ 2)) ≤ γ' j) ∧
      (C2Fail γ → ∃ j, γ j * (1 + c / (9216 * (k : ℝ) ^ 2)) ≤ γ' j) ∧
      (G2kFail γ → ∃ j, γ j * (1 + c / (k : ℝ)) ≤ γ' j)

/-! ## Expectation helpers -/

theorem expect_mono438 {Ω : Type*} [Fintype Ω] {μ f g : Ω → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hfg : ∀ x, f x ≤ g x) :
    weightedExpect μ f ≤ weightedExpect μ g := by
  unfold weightedExpect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hμ x)

theorem expect_pos_exists438 {Ω : Type*} [Fintype Ω] {μ f : Ω → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hf : 0 < weightedExpect μ f) :
    ∃ x, 0 < f x := by
  by_contra h
  push_neg at h
  have hle : weightedExpect μ f ≤ 0 := by
    unfold weightedExpect
    exact le_trans (Finset.sum_le_sum fun x _ =>
      mul_nonpos_of_nonneg_of_nonpos (hμ x) (h x)) (Finset.sum_nonpos fun x _ => le_rfl)
  exact (not_lt_of_ge hle) hf

theorem expect_indicator438 {Ω : Type*} [Fintype Ω]
    (hcard : 0 < Fintype.card Ω) (P : Ω → Prop) [DecidablePred P] :
    weightedExpect uniformWeight (fun x => if P x then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
  have hsum : (∑ x : Ω, if P x then (1 : ℝ) else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  unfold weightedExpect uniformWeight
  rw [← Finset.mul_sum, hsum, one_div, div_eq_mul_inv, mul_comm]

theorem card_Ω438 {k N : ℕ} (X' : Fin k → Finset (ZMod N)) :
    Fintype.card (Ω438 X') = ∏ i, (X' i).card := by
  simp [Ω438, Fintype.card_coe, Fintype.card_piFinset]

theorem card_filter_Ω438 {k N : ℕ} {X' : Fin k → Finset (ZMod N)}
    (P : (Fin k → ZMod N) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : Ω438 X' => P x.val)).card =
      ((Fintype.piFinset X').filter P).card := by
  refine Finset.card_bij' (fun x _ => x.val)
    (fun y hy => ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro x _
    rfl
  · intro y _
    rfl

/-! ## (1) Collision bound -/

/-- Pair probability bound: for `p = (i,j)`, `i < j`,
    `P(x_i = x_j) ≤ 1 / max(|X'_i|, |X'_j|) ≤ 1 / m`.
    (The exact count is `|X'_i ∩ X'_j| / (|X'_i| |X'_j|) ≤ 1/max`;
    the formalized input is the Sub91 fiber injection
    `card_fiber_mul_card_le_prod`, i.e. `|fiber| * |X'_i| ≤ ∏_l |X'_l|`,
    which is the same inequality after `|X'_i ∩ X'_j| ≤ min`.) -/
theorem pair_prob_le438 {k N m : ℕ} {X' : Fin k → Finset (ZMod N)}
    (hmpos : 0 < m) (hm : ∀ i, m ≤ (X' i).card) (p : CollisionPair k) :
    ((Finset.univ.filter
        (fun x : Ω438 X' => x.val p.i = x.val p.j)).card : ℝ) /
        (Fintype.card (Ω438 X') : ℝ) ≤
      1 / ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ) ∧
    ((Finset.univ.filter
        (fun x : Ω438 X' => x.val p.i = x.val p.j)).card : ℝ) /
        (Fintype.card (Ω438 X') : ℝ) ≤ 1 / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hprodpos : (0 : ℝ) < ∏ i, ((X' i).card : ℝ) :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le hmR (by exact_mod_cast hm i)
  have hΩ : (Fintype.card (Ω438 X') : ℝ) = ∏ i, ((X' i).card : ℝ) := by
    rw [card_Ω438]
    push_cast
    rfl
  have hfiber : ∀ {a b : Fin k}, a ≠ b →
      (((Fintype.piFinset X').filter (fun x => x a = x b)).card : ℝ) *
        ((X' a).card : ℝ) ≤ ∏ i, ((X' i).card : ℝ) := by
    intro a b hab
    have h := card_fiber_mul_card_le_prod X' hab
    have hcast : ((((Fintype.piFinset X').filter
        (fun x => x a = x b)).card * (X' a).card : ℕ) : ℝ) ≤
        ((∏ i, (X' i).card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    exact hcast
  have hfilEq : (Fintype.piFinset X').filter (fun x => x p.j = x p.i) =
      (Fintype.piFinset X').filter (fun x => x p.i = x p.j) := by
    apply Finset.filter_congr
    intro x _
    rw [eq_comm]
  have hci : (((Fintype.piFinset X').filter
        (fun x => x p.i = x p.j)).card : ℝ) * ((X' p.i).card : ℝ) ≤
      ∏ l, ((X' l).card : ℝ) :=
    hfiber (ne_of_lt p.hij)
  have hcj : (((Fintype.piFinset X').filter
        (fun x => x p.i = x p.j)).card : ℝ) * ((X' p.j).card : ℝ) ≤
      ∏ l, ((X' l).card : ℝ) := by
    rw [← hfilEq]
    exact hfiber (ne_of_gt p.hij)
  have hcardEq := card_filter_Ω438 (X' := X') (fun x => x p.i = x p.j)
  have hfiberR : ∀ {t : ℕ}, t = (X' p.i).card ∨ t = (X' p.j).card →
      (((Fintype.piFinset X').filter (fun x => x p.i = x p.j)).card : ℝ) *
        (t : ℝ) ≤ ∏ l, ((X' l).card : ℝ) := by
    intro t ht
    rcases ht with rfl | rfl
    · exact hci
    · exact hcj
  have hmaxpos : (0 : ℝ) < ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ) := by
    have hmaxge : m ≤ max (X' p.i).card (X' p.j).card :=
      le_trans (hm p.i) (Nat.le_max_left _ _)
    exact lt_of_lt_of_le hmR (by exact_mod_cast hmaxge)
  have hmaxR : (((max (X' p.i).card (X' p.j).card : ℕ) : ℝ)) =
      max ((X' p.i).card : ℝ) ((X' p.j).card : ℝ) := by
    rw [Nat.cast_max]
  have hfiberMax : (((Fintype.piFinset X').filter
        (fun x => x p.i = x p.j)).card : ℝ) *
        ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ) ≤
      ∏ l, ((X' l).card : ℝ) := by
    rw [hmaxR]
    rcases le_total ((X' p.i).card : ℝ) ((X' p.j).card : ℝ) with hle | hle
    · rw [max_eq_right hle]
      exact hfiberR (Or.inr rfl)
    · rw [max_eq_left hle]
      exact hfiberR (Or.inl rfl)
  have hfiberM : (((Fintype.piFinset X').filter
        (fun x => x p.i = x p.j)).card : ℝ) * (m : ℝ) ≤
      ∏ l, ((X' l).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm p.i)
      (Nat.cast_nonneg _)) hci
  rw [hΩ, hcardEq]
  constructor
  · exact (div_le_div_iff₀ hprodpos hmaxpos).mpr (by simpa using hfiberMax)
  · exact (div_le_div_iff₀ hprodpos hmR).mpr (by simpa using hfiberM)

/-- Collision438 (sum form): `P(∃ i<j, x_i = x_j) ≤ Σ_{i<j} 1/max(|X'_i|,|X'_j|)`. -/
theorem collision438_sum {k N m : ℕ} {X' : Fin k → Finset (ZMod N)}
    (hmpos : 0 < m) (hm : ∀ i, m ≤ (X' i).card) :
    weightedExpect (uniformWeight (Ω := Ω438 X'))
        (fun x => if ∃ p : CollisionPair k, x.val p.i = x.val p.j
          then (1 : ℝ) else 0) ≤
      ∑ p : CollisionPair k,
        1 / ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hcardpos : 0 < Fintype.card (Ω438 X') := by
    rw [card_Ω438]
    exact Finset.prod_pos fun i _ => lt_of_lt_of_le hmpos (hm i)
  have hΩR : (0 : ℝ) < (Fintype.card (Ω438 X') : ℝ) := by exact_mod_cast hcardpos
  have hBad := expect_indicator438 hcardpos
    (fun x : Ω438 X' => ∃ p : CollisionPair k, x.val p.i = x.val p.j)
  have hcover : Finset.univ.filter
        (fun x : Ω438 X' => ∃ p : CollisionPair k, x.val p.i = x.val p.j) ⊆
      Finset.univ.biUnion (fun p : CollisionPair k =>
        Finset.univ.filter (fun x : Ω438 X' => x.val p.i = x.val p.j)) := by
    intro x hx
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hcardle : (Finset.univ.filter
        (fun x : Ω438 X' => ∃ p : CollisionPair k,
          x.val p.i = x.val p.j)).card ≤
      ∑ p : CollisionPair k, (Finset.univ.filter
        (fun x : Ω438 X' => x.val p.i = x.val p.j)).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  rw [hBad]
  calc (((Finset.univ.filter
          (fun x : Ω438 X' => ∃ p : CollisionPair k,
            x.val p.i = x.val p.j)).card : ℝ) /
        (Fintype.card (Ω438 X') : ℝ))
      ≤ (∑ p : CollisionPair k, ((Finset.univ.filter
          (fun x : Ω438 X' => x.val p.i = x.val p.j)).card : ℝ)) /
          (Fintype.card (Ω438 X') : ℝ) := by
        apply div_le_div_of_nonneg_right _ hΩR.le
        exact_mod_cast hcardle
    _ = ∑ p : CollisionPair k, (((Finset.univ.filter
          (fun x : Ω438 X' => x.val p.i = x.val p.j)).card : ℝ) /
          (Fintype.card (Ω438 X') : ℝ)) := by
        rw [Finset.sum_div]
    _ ≤ ∑ p : CollisionPair k,
          1 / ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ) :=
        Finset.sum_le_sum fun p _ => (pair_prob_le438 hmpos hm p).1

/-- Collision438: `P(∃ i<j, x_i = x_j) ≤ |pairs| / m ≤ binom(k,2) / m`
    (only `|pairs| ≤ k^2` is used downstream). -/
theorem collision438 {k N m : ℕ} {X' : Fin k → Finset (ZMod N)}
    (hmpos : 0 < m) (hm : ∀ i, m ≤ (X' i).card) :
    weightedExpect (uniformWeight (Ω := Ω438 X'))
        (fun x => if ∃ p : CollisionPair k, x.val p.i = x.val p.j
          then (1 : ℝ) else 0) ≤
      (Fintype.card (CollisionPair k) : ℝ) / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  refine le_trans (collision438_sum hmpos hm) ?_
  have hterm : ∀ p : CollisionPair k,
      1 / ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
    intro p
    have hmaxge : m ≤ max (X' p.i).card (X' p.j).card :=
      le_trans (hm p.i) (Nat.le_max_left _ _)
    have hmaxpos : (0 : ℝ) < ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ) :=
      lt_of_lt_of_le hmR (by exact_mod_cast hmaxge)
    exact one_div_le_one_div_of_le hmR (by exact_mod_cast hmaxge)
  calc (∑ p : CollisionPair k,
        1 / ((max (X' p.i).card (X' p.j).card : ℕ) : ℝ))
      ≤ ∑ _p : CollisionPair k, 1 / (m : ℝ) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = (Fintype.card (CollisionPair k) : ℝ) / (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Edge-count identity: `P(all edges present) = (∏_{i<j} γ_j) * Z_[k]`,
    from `F_ij(x_i,x_j) = 1_{W_j}(x_i + x_j) / γ_j` (each pair counted once,
    with target `W_j`). -/
theorem expect_edges438 {k N : ℕ} {X' W : Fin k → Finset (ZMod N)}
    {γ : Fin k → ℝ} (hγ : ∀ j, 0 < γ j) :
    weightedExpect (uniformWeight (Ω := Ω438 X'))
        (fun x => ∏ p : CollisionPair k,
          if x.val p.i + x.val p.j ∈ W p.j then (1 : ℝ) else 0) =
      gammaProd438 γ * Z438 X' W γ := by
  have hpt : ∀ x : Ω438 X',
      (∏ p : CollisionPair k,
          if x.val p.i + x.val p.j ∈ W p.j then (1 : ℝ) else 0) =
        gammaProd438 γ *
          ∏ p : CollisionPair k, kernel438 W γ x.val p := by
    intro x
    unfold gammaProd438 kernel438
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    by_cases h : x.val p.i + x.val p.j ∈ W p.j
    · rw [if_pos h, if_pos h, mul_inv_cancel₀ (hγ p.j).ne']
    · rw [if_neg h, if_neg h, mul_zero]
  unfold Z438 weightedExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    show uniformWeight x *
        (∏ p : CollisionPair k,
          if x.val p.i + x.val p.j ∈ W p.j then (1 : ℝ) else 0) =
      gammaProd438 γ * (uniformWeight x *
        ∏ p : CollisionPair k, kernel438 W γ x.val p)
    rw [hpt x]; ring

theorem prod_indicator_all438 {ι : Type*} [Fintype ι] {P : ι → Prop}
    [DecidablePred P] :
    (∏ i, if P i then (1 : ℝ) else 0) = if ∀ i, P i then 1 else 0 := by
  by_cases h : ∀ i, P i
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => if_pos (h i)
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    rw [if_neg (by push_neg; exact ⟨i, hi⟩)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-! ## (2) Config438_of_count -/

/-- Config438_of_count: given one-translate parts `X' i ⊆ S`, witness sets
    `W j` with `W j ⊆ 2S` (i.e. every `w ∈ W j` is `z + z` for some `z ∈ S` —
    in the application `W j = 2·(A' ∩ (B_j/2))`),
    kernels `F_ij = 1_{W_j}/γ_j`, the two-sided count hypothesis
    `Z_[k] ≥ 2^{-k}`, and the domination hypothesis `Dom438`
    `|pairs|/m < 2^{-k} ∏_{i<j} γ_j`, there is an injective ordered
    `k`-tuple in `S` with all pairwise midpoints in `S`. -/
theorem config438_of_count {k N m : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {X' W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ}
    (hmpos : 0 < m) (hm : ∀ i, m ≤ (X' i).card)
    (hγ : ∀ j, 0 < γ j)
    (hXS : ∀ i, X' i ⊆ S)
    (hWS : ∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z)
    (hZ : 1 / (2 : ℝ) ^ k ≤ Z438 X' W γ)
    (hDom : Dom438 X' γ m) :
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j : Fin k, i < j → ∃ z ∈ S, a i + a j = z + z := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hnonempty : ∀ i, (X' i).Nonempty :=
    fun i => Finset.card_pos.mp (lt_of_lt_of_le hmpos (hm i))
  set indAll : Ω438 X' → ℝ := fun x =>
    if ∀ p : CollisionPair k, x.val p.i + x.val p.j ∈ W p.j then 1 else 0 with
    hAlldef
  set indBad : Ω438 X' → ℝ := fun x =>
    if ∃ p : CollisionPair k, x.val p.i = x.val p.j then 1 else 0 with
    hBaddef
  have hEgood : weightedExpect (uniformWeight (Ω := Ω438 X')) indAll =
      gammaProd438 γ * Z438 X' W γ := by
    have hfun : indAll = fun x => ∏ p : CollisionPair k,
        if x.val p.i + x.val p.j ∈ W p.j then (1 : ℝ) else 0 := by
      funext x
      rw [hAlldef]
      exact (prod_indicator_all438).symm
    rw [hfun]
    exact expect_edges438 hγ
  have hgamma0 : 0 ≤ gammaProd438 γ := by
    unfold gammaProd438
    exact Finset.prod_nonneg fun p _ => (hγ p.j).le
  have hgoodge : (1 / (2 : ℝ) ^ k) * gammaProd438 γ ≤
      weightedExpect (uniformWeight (Ω := Ω438 X')) indAll := by
    rw [hEgood, mul_comm]
    exact mul_le_mul_of_nonneg_left hZ hgamma0
  have hbadle : weightedExpect (uniformWeight (Ω := Ω438 X')) indBad ≤
      (Fintype.card (CollisionPair k) : ℝ) / (m : ℝ) := by
    rw [hBaddef]
    exact collision438 hmpos hm
  have hdiff : weightedExpect (uniformWeight (Ω := Ω438 X'))
        (fun x => indAll x - indBad x) =
      weightedExpect (uniformWeight (Ω := Ω438 X')) indAll -
        weightedExpect (uniformWeight (Ω := Ω438 X')) indBad := by
    unfold weightedExpect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hpos : 0 < weightedExpect (uniformWeight (Ω := Ω438 X'))
      (fun x => indAll x - indBad x) := by
    rw [hdiff]
    have hlt : weightedExpect (uniformWeight (Ω := Ω438 X')) indBad <
        weightedExpect (uniformWeight (Ω := Ω438 X')) indAll :=
      lt_of_lt_of_le (lt_of_le_of_lt hbadle hDom) hgoodge
    linarith
  obtain ⟨x, hxpos⟩ := expect_pos_exists438
    (μ := uniformWeight (Ω := Ω438 X'))
    (fun x => uniformWeight_nonneg x) hpos
  have hAll01 : indAll x = 0 ∨ indAll x = 1 := by
    by_cases h : ∀ p : CollisionPair k, x.val p.i + x.val p.j ∈ W p.j
    · exact Or.inr (by simp [hAlldef, h])
    · exact Or.inl (by simp [hAlldef, h])
  have hBad01 : indBad x = 0 ∨ indBad x = 1 := by
    by_cases h : ∃ p : CollisionPair k, x.val p.i = x.val p.j
    · exact Or.inr (by simp [hBaddef, h])
    · exact Or.inl (by simp [hBaddef, h])
  have hAll1 : indAll x = 1 := by
    rcases hAll01 with h0 | h1
    · rcases hBad01 with hb | hb <;> rw [h0, hb] at hxpos <;> norm_num at hxpos
    · exact h1
  have hBad0 : indBad x = 0 := by
    rcases hBad01 with h0 | h1
    · exact h0
    · rcases hAll01 with ha | ha <;> rw [ha, h1] at hxpos <;> norm_num at hxpos
  have hAll : ∀ p : CollisionPair k, x.val p.i + x.val p.j ∈ W p.j := by
    by_contra h
    obtain ⟨p, hp⟩ := not_forall.mp h
    have hnot : ¬ ∀ p : CollisionPair k, x.val p.i + x.val p.j ∈ W p.j :=
      fun hall => hp (hall p)
    have hzero : indAll x = 0 := by simp [hAlldef, hnot]
    rw [hzero] at hAll1
    norm_num at hAll1
  have hNotBad : ¬ ∃ p : CollisionPair k, x.val p.i = x.val p.j := by
    intro h
    have : indBad x = 1 := by simp [hBaddef, h]
    rw [this] at hBad0
    norm_num at hBad0
  have hxmem : ∀ i, x.val i ∈ X' i :=
    Fintype.mem_piFinset.mp x.property
  refine ⟨x.val, fun i => hXS i (hxmem i), ?_, ?_⟩
  · intro i j hijeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hNotBad ⟨⟨i, j, hlt⟩, hijeq⟩
    · exact hNotBad ⟨⟨j, i, hgt⟩, hijeq.symm⟩
  · intro i j hij
    exact hWS j _ (hAll ⟨i, j, hij⟩)

/-- The tuple from `config438_of_count` lies in Sub426's unfiltered good
    set `Q_k = goodTuples (midpointGoodPred S) k`, so `q S k ≥ 1`. -/
theorem config438_mem_goodTuples438 {k N m : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {X' W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ}
    (hmpos : 0 < m) (hm : ∀ i, m ≤ (X' i).card)
    (hγ : ∀ j, 0 < γ j)
    (hXS : ∀ i, X' i ⊆ S)
    (hWS : ∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z)
    (hZ : 1 / (2 : ℝ) ^ k ≤ Z438 X' W γ)
    (hDom : Dom438 X' γ m) :
    ∃ a ∈ goodTuples (midpointGoodPred S) k, Function.Injective a ∧
      (1 : ℝ) ≤ Sub426Window425.q S k := by
  obtain ⟨a, haS, hinj, hpair⟩ :=
    config438_of_count hmpos hm hγ hXS hWS hZ hDom
  have ha : a ∈ goodTuples (midpointGoodPred S) k :=
    mem_goodTuples_midpointGoodPred_of_forall haS hpair
  refine ⟨a, ha, hinj, ?_⟩
  unfold Sub426Window425.q
  exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨a, ha⟩)

/-! ## (3a) Dom438 arithmetic -/

theorem gammaProd_ge_pow438 {k : ℕ} {γ : Fin k → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hγlow : ∀ j, α ^ 2 / 2 ≤ γ j) :
    (α ^ 2 / 2) ^ (Fintype.card (CollisionPair k)) ≤ gammaProd438 γ := by
  unfold gammaProd438
  calc (α ^ 2 / 2) ^ (Fintype.card (CollisionPair k))
      = ∏ _p : CollisionPair k, α ^ 2 / 2 := by
        rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ p : CollisionPair k, γ p.j :=
        Finset.prod_le_prod₀
          (fun p _ => div_nonneg (pow_nonneg hα0 2) (by norm_num))
          (fun p _ => hγlow p.j)

/-- Dom438 arithmetic (explicit constant `C438 = C1 + 20000`): for `k ≥ 2`,
    threshold `N ≥ oneThirteenthThreshold (C438Of C1) k
    = exp ((C1+20000) k^13 (log (2k)+1)^9)`, density floor
    `α ≥ 1/(17 Dd(k)^4)` (using `log Dd ≤ 250 log k + 700`,
    Sub252 `log_Dd_le252`), volume floor `Vol438`, and `γ_j ≥ α^2/2`,
    collision domination `Dom438` holds. The `∏γ_j ≥ (α^2/2)^{|pairs|}`
    bound costs `O(k^2 log (1/α))` in logarithms, absorbed by
    `k^13 (log (2k)+1)^9`. -/
theorem dom438_arith (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∀ {k N : ℕ} [NeZero N]
      {X' : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
      2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
      Vol438 C1 α k N m →
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
      (∀ j, α ^ 2 / 2 ≤ γ j) →
      oneThirteenthThreshold (C438Of C1) k ≤ (N : ℝ) →
      Dom438 X' γ m := by
  intro k N _ X' γ α m hk2 hmpos hm hVol hαlow hα1 hγlow hthr
  -- Abbreviations: `H = log (2k) + 1`, `E = C1 k^10 H^7`.
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd k :=
    Sub69MdblBound.one_le_Dd (by omega)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k := lt_of_lt_of_le one_pos hDd1
  have hαpos : 0 < α :=
    lt_of_lt_of_le (by positivity) hαlow
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold Vol438 at hVol
  unfold oneThirteenthThreshold at hthr
  set H : ℝ := Real.log (2 * (k : ℝ)) + 1 with hHdef
  set E : ℝ := C1 * (k : ℝ) ^ 10 * H ^ 7 with hEdef
  have hlogkH : Real.log (k : ℝ) ≤ H := by
    have h1 : Real.log (k : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
      Real.log_le_log hkposR (by linarith)
    rw [hHdef]
    linarith
  have hH1 : (1 : ℝ) ≤ H := by
    have h0 : 0 ≤ Real.log (2 * (k : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k))
    rw [hHdef]
    linarith
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le one_pos hH1
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2e
    rwa [Real.log_exp] at h
  have hlogDd : Real.log (Sub69MdblBound.Dd k) ≤
      250 * Real.log (k : ℝ) + 700 :=
    Sub252MainTerm.log_Dd_le252 hk2
  have hlog17 : Real.log 17 ≤ 5 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h17le : (17 : ℝ) ≤ Real.exp 5 := by
      calc (17 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 :=
            pow_le_pow_left₀ (by norm_num) hexp1 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 17) h17le
    rwa [Real.log_exp] at h
  have hlogαinv : Real.log α⁻¹ ≤ 4000 * H := by
    have hαge : (17 * (Sub69MdblBound.Dd k) ^ 4)⁻¹ ≤ α := by
      rwa [one_div] at hαlow
    have h17pos : (0 : ℝ) < 17 * (Sub69MdblBound.Dd k) ^ 4 := by positivity
    have hlogαge : -Real.log (17 * (Sub69MdblBound.Dd k) ^ 4) ≤
        Real.log α := by
      have h := Real.log_le_log (inv_pos.mpr h17pos) hαge
      rwa [Real.log_inv] at h
    have hlog17Dd : Real.log (17 * (Sub69MdblBound.Dd k) ^ 4) =
        Real.log 17 + 4 * Real.log (Sub69MdblBound.Dd k) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'),
        Real.log_pow]
      push_cast
      ring
    rw [Real.log_inv]
    linarith
  -- The cleared-form target `R < N`.
  set Rr : ℝ := (k : ℝ) ^ 2 * (2 : ℝ) ^ k *
    ((2 : ℝ) / α ^ 2) ^ (k * k) * α⁻¹ * Real.exp E with hRdef
  have hRpos : 0 < Rr := by
    rw [hRdef]
    positivity
  have hlog2α : Real.log (2 / α ^ 2) = Real.log 2 + 2 * Real.log α⁻¹ := by
    rw [Real.log_div (by norm_num) (pow_ne_zero 2 hαpos.ne'),
      Real.log_pow, Real.log_inv]
    ring
  have hlogR_eq : Real.log Rr = 2 * Real.log (k : ℝ) +
      (k : ℝ) * Real.log 2 +
      ((k : ℝ) * (k : ℝ)) * Real.log (2 / α ^ 2) +
      Real.log α⁻¹ + E := by
    have h1 : ((k : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hkposR.ne'
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have hB : (((2 : ℝ) / α ^ 2) ^ (k * k)) ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (by norm_num) (pow_ne_zero 2 hαpos.ne'))
    have hαi : α⁻¹ ≠ 0 := inv_ne_zero hαpos.ne'
    have hexp : Real.exp E ≠ 0 := (Real.exp_pos E).ne'
    rw [hRdef,
      Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) hB) hαi) hexp,
      Real.log_mul (mul_ne_zero (mul_ne_zero h1 h2) hB) hαi,
      Real.log_mul (mul_ne_zero h1 h2) hB,
      Real.log_mul h1 h2,
      Real.log_pow, Real.log_pow, Real.log_exp, Real.log_pow]
    push_cast
    ring
  have hk13ge : (k : ℝ) ≤ (k : ℝ) ^ 13 := by
    have h := pow_le_pow_right₀ hk1R (show 1 ≤ 13 by norm_num)
    simpa using h
  have hk2le13 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 13 :=
    pow_le_pow_right₀ hk1R (by norm_num)
  have hk10le13 : (k : ℝ) ^ 10 ≤ (k : ℝ) ^ 13 :=
    pow_le_pow_right₀ hk1R (by norm_num)
  have hH9ge : H ≤ H ^ 9 := by
    have h := pow_le_pow_right₀ hH1 (show 1 ≤ 9 by norm_num)
    simpa using h
  have hH7le9 : H ^ 7 ≤ H ^ 9 := pow_le_pow_right₀ hH1 (by norm_num)
  have hKHgeH : H ≤ (k : ℝ) ^ 13 * H ^ 9 :=
    le_trans hH9ge (le_mul_of_one_le_left (pow_nonneg hHpos.le 9)
      (one_le_pow₀ hk1R))
  have hKHgek : (k : ℝ) ≤ (k : ℝ) ^ 13 * H ^ 9 :=
    le_trans hk13ge (le_mul_of_one_le_right (pow_nonneg hkposR.le 13)
      (one_le_pow₀ hH1))
  have hkkH : ((k : ℝ) * (k : ℝ)) * H ≤ (k : ℝ) ^ 13 * H ^ 9 := by
    have h := mul_le_mul hk2le13 hH9ge hHpos.le (pow_nonneg hkposR.le 13)
    rw [pow_two] at h
    exact h
  have hEle : E ≤ C1 * ((k : ℝ) ^ 13 * H ^ 9) := by
    rw [hEdef]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hk10le13 hC1) hH7le9
      (pow_nonneg hHpos.le 7)
      (mul_nonneg hC1 (pow_nonneg hkposR.le 13))
    calc C1 * (k : ℝ) ^ 10 * H ^ 7 ≤ (C1 * (k : ℝ) ^ 13) * H ^ 9 := h
      _ = C1 * ((k : ℝ) ^ 13 * H ^ 9) := by ring
  have hlogRle : Real.log Rr ≤ (C1 + 15000) * ((k : ℝ) ^ 13 * H ^ 9) := by
    have hterm1 : ((k : ℝ) * (k : ℝ)) * Real.log (2 / α ^ 2) ≤
        8001 * ((k : ℝ) ^ 13 * H ^ 9) := by
      have hlogle : Real.log (2 / α ^ 2) ≤ 1 + 8000 * H := by
        rw [hlog2α]
        linarith
      calc ((k : ℝ) * (k : ℝ)) * Real.log (2 / α ^ 2)
          ≤ ((k : ℝ) * (k : ℝ)) * (1 + 8000 * H) :=
            mul_le_mul_of_nonneg_left hlogle (by positivity)
        _ ≤ ((k : ℝ) * (k : ℝ)) * (8001 * H) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 8001 * (((k : ℝ) * (k : ℝ)) * H) := by ring
        _ ≤ 8001 * ((k : ℝ) ^ 13 * H ^ 9) :=
            mul_le_mul_of_nonneg_left hkkH (by norm_num)
    have hklog2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) :=
      calc (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2le1 hkposR.le
        _ = (k : ℝ) := mul_one _
    have hKH0 : (0 : ℝ) ≤ (k : ℝ) ^ 13 * H ^ 9 := by positivity
    rw [hlogR_eq]
    nlinarith only [hlogkH, hH1, hklog2, hterm1, hlogαinv, hEle, hKHgeH,
      hKHgek, hKH0]
  have hKHpos : (0 : ℝ) < (k : ℝ) ^ 13 * H ^ 9 := by positivity
  have hloglt : Real.log Rr < C438Of C1 * ((k : ℝ) ^ 13 * H ^ 9) := by
    refine lt_of_le_of_lt hlogRle ?_
    unfold C438Of
    exact mul_lt_mul_of_pos_right (by linarith) hKHpos
  have hRltExp : Rr < Real.exp (C438Of C1 * ((k : ℝ) ^ 13 * H ^ 9)) :=
    (Real.log_lt_iff_lt_exp hRpos).mp hloglt
  have hthr2 : Real.exp (C438Of C1 * ((k : ℝ) ^ 13 * H ^ 9)) ≤ (N : ℝ) := by
    have h := hthr
    rwa [show C438Of C1 * (k : ℝ) ^ 13 * H ^ 9 =
      C438Of C1 * ((k : ℝ) ^ 13 * H ^ 9) by ring] at h
  have hRltN : Rr < (N : ℝ) := lt_of_lt_of_le hRltExp hthr2
  -- Cleared form: `k^2 * 2^k * exp E < N * α * (α^2/2)^(k*k)`.
  have hBC : ((2 : ℝ) / α ^ 2) ^ (k * k) * ((α ^ 2 / 2) ^ (k * k)) = 1 := by
    rw [← mul_pow]
    have hbase : (2 : ℝ) / α ^ 2 * (α ^ 2 / 2) = 1 := by
      field_simp [hαpos.ne', pow_ne_zero 2 hαpos.ne']
    rw [hbase, one_pow]
  have hkey : (k : ℝ) ^ 2 * (2 : ℝ) ^ k * Real.exp E <
      (N : ℝ) * α * ((α ^ 2 / 2) ^ (k * k)) := by
    have hCpos : (0 : ℝ) < α * ((α ^ 2 / 2) ^ (k * k)) :=
      mul_pos hαpos (pow_pos (by positivity) _)
    have hmul := mul_lt_mul_of_pos_right hRltN hCpos
    have heqL : Rr * (α * ((α ^ 2 / 2) ^ (k * k))) =
        (k : ℝ) ^ 2 * (2 : ℝ) ^ k * Real.exp E := by
      rw [hRdef]
      calc (k : ℝ) ^ 2 * (2 : ℝ) ^ k * ((2 : ℝ) / α ^ 2) ^ (k * k) * α⁻¹ *
            Real.exp E * (α * ((α ^ 2 / 2) ^ (k * k)))
          = ((k : ℝ) ^ 2 * (2 : ℝ) ^ k) *
              (((2 : ℝ) / α ^ 2) ^ (k * k) * ((α ^ 2 / 2) ^ (k * k))) *
              (α⁻¹ * α) * Real.exp E := by ring
        _ = (k : ℝ) ^ 2 * (2 : ℝ) ^ k * Real.exp E := by
            rw [hBC, inv_mul_cancel₀ hαpos.ne']
            ring
    have heqR : (N : ℝ) * (α * ((α ^ 2 / 2) ^ (k * k))) =
        (N : ℝ) * α * ((α ^ 2 / 2) ^ (k * k)) := by ring
    rwa [heqL, heqR] at hmul
  -- Gamma product lower bound at exponent `k*k`.
  have hbase0 : (0 : ℝ) ≤ α ^ 2 / 2 := by positivity
  have hbase1 : α ^ 2 / 2 ≤ 1 := by
    have hα2le : α ^ 2 ≤ 1 := pow_le_one₀ hαpos.le hα1
    linarith
  have hγge : (α ^ 2 / 2) ^ (k * k) ≤ gammaProd438 γ :=
    le_trans (pow_le_pow_of_le_one hbase0 hbase1 card_collisionPair_le)
      (gammaProd_ge_pow438 hαpos.le hγlow)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hVolPos : (0 : ℝ) < (N : ℝ) * α * Real.exp (-E) :=
    mul_pos (mul_pos hNposR hαpos) (Real.exp_pos _)
  have hpairR : (Fintype.card (CollisionPair k) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := card_collisionPair_le (k := k)
    have hcast : (Fintype.card (CollisionPair k) : ℝ) ≤
        ((k * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    rwa [pow_two]
  unfold Dom438
  calc (Fintype.card (CollisionPair k) : ℝ) / (m : ℝ)
      ≤ (k : ℝ) ^ 2 / (m : ℝ) :=
        (div_le_div_iff₀ hmR hmR).mpr
          (mul_le_mul_of_nonneg_right hpairR hmR.le)
    _ ≤ (k : ℝ) ^ 2 / ((N : ℝ) * α * Real.exp (-E)) :=
        div_le_div_of_nonneg_left (by positivity) hVolPos hVol
    _ < (1 / (2 : ℝ) ^ k) * ((α ^ 2 / 2) ^ (k * k)) := by
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hdiv := (lt_div_iff₀ (Real.exp_pos E)).mpr hkey
        have heq : ((N : ℝ) * α * ((α ^ 2 / 2) ^ (k * k))) / Real.exp E =
            ((α ^ 2 / 2) ^ (k * k)) *
              ((N : ℝ) * α * Real.exp (-E)) := by
          rw [Real.exp_neg, div_eq_mul_inv]
          ring
        rw [heq] at hdiv
        rw [show (1 / (2 : ℝ) ^ k) * ((α ^ 2 / 2) ^ (k * k)) =
            ((α ^ 2 / 2) ^ (k * k)) / (2 : ℝ) ^ k by ring,
          div_lt_div_iff₀ hVolPos h2k]
        exact hdiv
    _ ≤ (1 / (2 : ℝ) ^ k) * gammaProd438 γ :=
        mul_le_mul_of_nonneg_left hγge (by positivity)

/-- Dom438 arithmetic, `∃ C438` form (deliverable form). -/
theorem dom438_arith_exists (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ C438 : ℝ, 0 < C438 ∧ ∀ {k N : ℕ} [NeZero N]
      {X' : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
      2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
      Vol438 C1 α k N m →
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
      (∀ j, α ^ 2 / 2 ≤ γ j) →
      oneThirteenthThreshold C438 k ≤ (N : ℝ) →
      Dom438 X' γ m :=
  ⟨C438Of C1, by unfold C438Of; linarith, dom438_arith C1 hC1⟩

/-! ## (3b) Ledger: abstract iteration termination -/

theorem prod_gain_single438 {k : ℕ} {γ γ' : Fin k → ℝ} {δ : ℝ}
    (hpos : ∀ j, 0 < γ j) (hmono : ∀ j, γ j ≤ γ' j)
    (hj : ∃ j, γ j * (1 + δ) ≤ γ' j) :
    (∏ j, γ j) * (1 + δ) ≤ ∏ j, γ' j := by
  obtain ⟨j0, hj0⟩ := hj
  have herase : (∏ i ∈ Finset.univ.erase j0, γ i) ≤
      ∏ i ∈ Finset.univ.erase j0, γ' i :=
    Finset.prod_le_prod₀ (fun i _ => (hpos i).le) (fun i _ => hmono i)
  calc (∏ j, γ j) * (1 + δ)
      = (γ j0 * (1 + δ)) * (∏ i ∈ Finset.univ.erase j0, γ i) := by
        rw [← Finset.mul_prod_erase Finset.univ γ (Finset.mem_univ j0)]
        ring
    _ ≤ γ' j0 * (∏ i ∈ Finset.univ.erase j0, γ' i) :=
        mul_le_mul hj0 herase
          (Finset.prod_nonneg fun i _ => (hpos i).le)
          (le_trans (hpos j0).le (hmono j0))
    _ = ∏ j, γ' j :=
        Finset.mul_prod_erase Finset.univ γ' (Finset.mem_univ j0)

/-- Scalar product gain from `Gain438`: on any failure mode, with
    `δ = c / (9216 k^2)` (the G2k factor `1 + c/k` is larger), the product
    density gains `(1 + δ)`, provided other coordinates do not decrease. -/
theorem gain438_prod_gain438 {k : ℕ} {c : ℝ}
    {RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop}
    (hc : 0 < c) (hk : 1 ≤ k)
    (hGain : Gain438 k c RowFail C2Fail G2kFail)
    {γ γ' : Fin k → ℝ}
    (hpos : ∀ j, 0 < γ j) (hle1 : ∀ j, γ' j ≤ 1)
    (hmono : ∀ j, γ j ≤ γ' j)
    (hfail : RowFail γ ∨ C2Fail γ ∨ G2kFail γ) :
    (∏ j, γ j) * (1 + c / (9216 * (k : ℝ) ^ 2)) ≤ ∏ j, γ' j := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδle : c / (9216 * (k : ℝ) ^ 2) ≤ c / (k : ℝ) := by
    apply div_le_div_of_nonneg_left hc.le hkposR
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h := pow_le_pow_right₀ hk1R (show 1 ≤ 2 by norm_num)
      simpa using h
    nlinarith
  obtain ⟨hrow, hc2, hg2k⟩ := hGain γ γ' hpos hle1 hmono
  have hj : ∃ j, γ j * (1 + c / (9216 * (k : ℝ) ^ 2)) ≤ γ' j := by
    rcases hfail with h | h | h
    · exact hrow h
    · exact hc2 h
    · obtain ⟨j, hj⟩ := hg2k h
      refine ⟨j, le_trans ?_ hj⟩
      exact mul_le_mul_of_nonneg_left
        (by linarith : (1 : ℝ) + c / (9216 * (k : ℝ) ^ 2) ≤ 1 + c / (k : ℝ))
        (hpos j).le
  exact prod_gain_single438 hpos hmono hj

theorem log_one_add_ge_half438 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ Real.log (1 + δ) := by
  have h := Real.log_le_sub_one_of_pos (x := (1 + δ)⁻¹)
    (inv_pos.mpr (by linarith))
  rw [Real.log_inv] at h
  have hne : ((1 : ℝ) + δ) ≠ 0 := by linarith
  have heq : (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) := by
    field_simp
    ring
  rw [heq] at h
  have hge : δ / 2 ≤ δ / (1 + δ) :=
    div_le_div_of_nonneg_left hδ.le (by linarith) (by linarith)
  linarith

/-- Ledger438 (termination modulo per-step gains): if the product density
    `∏_j γ_j^{(n)}` gains a factor `(1+δ)` at every step, stays `≤ 1`, and
    starts at `≥ αmin > 0`, then after `n` failing steps
    `n·log(1+δ) ≤ log(1/αmin)`, hence (for `δ ≤ 1`)
    `n ≤ (2/δ)·log(1/αmin)`; with `δ = c/(9216 k^2)` this is
    `n ≤ (18432 k^2/c)·log(1/αmin)`. The total auxiliary rank is
    `≤ n · R438` if each step has rank `≤ R438`. -/
theorem ledger438 {k : ℕ} {γseq : ℕ → Fin k → ℝ} {rankseq : ℕ → ℕ}
    {δ αmin : ℝ} {R438 : ℕ}
    (hδpos : 0 < δ) (hδle : δ ≤ 1) (hαpos : 0 < αmin)
    (hα0 : αmin ≤ ∏ j, γseq 0 j)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hstep : ∀ n, (∏ j, γseq n j) * (1 + δ) ≤ ∏ j, γseq (n + 1) j)
    (hrank : ∀ n, rankseq n ≤ R438) :
    ∀ n : ℕ, (n : ℝ) * Real.log (1 + δ) ≤ Real.log αmin⁻¹ ∧
      (n : ℝ) ≤ (2 / δ) * Real.log αmin⁻¹ ∧
      (∑ i ∈ Finset.range n, rankseq i) ≤ n * R438 := by
  have hgrow : ∀ n, (1 + δ) ^ n * (∏ j, γseq 0 j) ≤ ∏ j, γseq n j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (1 + δ) ^ (n + 1) * (∏ j, γseq 0 j) =
          ((1 + δ) ^ n * (∏ j, γseq 0 j)) * (1 + δ) := by
        rw [pow_succ]
        ring
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_right ih (by linarith)) (hstep n)
  have hprodle1 : ∀ n, ∏ j, γseq n j ≤ 1 :=
    fun n => Finset.prod_le_one₀ (fun j _ => (hpos n j).le) (fun j _ => hle1 n j)
  have hlogδ : δ / 2 ≤ Real.log (1 + δ) :=
    log_one_add_ge_half438 hδpos hδle
  intro n
  have hpowle : (1 + δ) ^ n ≤ αmin⁻¹ := by
    have hαmul : (1 + δ) ^ n * αmin ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hα0 (pow_nonneg (by linarith) n))
        (le_trans (hgrow n) (hprodle1 n))
    have h := (le_div_iff₀ hαpos).mpr hαmul
    calc (1 + δ) ^ n ≤ 1 / αmin := h
      _ = αmin⁻¹ := one_div αmin
  have hlogle : (n : ℝ) * Real.log (1 + δ) ≤ Real.log αmin⁻¹ := by
    have h := Real.log_le_log (pow_pos (by linarith : (0 : ℝ) < 1 + δ) n) hpowle
    rwa [Real.log_pow] at h
  refine ⟨hlogle, ?_, ?_⟩
  · have hn2 : (n : ℝ) * (δ / 2) ≤ Real.log αmin⁻¹ :=
      le_trans (mul_le_mul_of_nonneg_left hlogδ (Nat.cast_nonneg n)) hlogle
    calc (n : ℝ) = ((n : ℝ) * (δ / 2)) * (2 / δ) := by field_simp
      _ ≤ Real.log αmin⁻¹ * (2 / δ) :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = (2 / δ) * Real.log αmin⁻¹ := by ring
  · calc (∑ i ∈ Finset.range n, rankseq i)
        ≤ ∑ _i ∈ Finset.range n, R438 :=
          Finset.sum_le_sum fun i _ => hrank i
      _ = n * R438 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]

/-! ## (3c) Config assembly modulo terminal-step data -/

/-- Config438 assembly (skeleton): modulo a terminal-step oracle supplying,
    at threshold `C438Of C1`, data `(X', W, γ, α, m)` from one translate with
    `X' i ⊆ S`, `W j ⊆ 2S`, `Z_[k] ≥ 2^{-k}`, volume `Vol438 C1`, density
    floor `α ≥ 1/(17 Dd^4)`, `α ≤ 1` and `γ_j ≥ α^2/2`, the threshold
    `Config (C438Of C1) k` holds for `k ≥ 2`. Here `Dom438` is supplied by
    `dom438_arith_exists` (with `C438 = C1 + 20000`); the existence of the
    terminal step is the content of the ledger (`ledger438` +
    `gain438_prod_gain438`) applied to the per-step gain hypothesis
    `Gain438`, which is not unfolded here. -/
theorem config438_of_gains {k : ℕ} {C1 : ℝ} (hk2 : 2 ≤ k) (hC1 : 0 ≤ C1)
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
    Sub437Scaled435.Config (C438Of C1) k := by
  intro N instN _hodd S hdensity hthr
  obtain ⟨X', W, γ, α, m, hmpos, hm, hγ, hXS, hWS, hZ, hVol, hαlow, hα1,
    hγlow⟩ := hStep N S hdensity hthr
  have hDom : Dom438 X' γ m :=
    dom438_arith C1 hC1 hk2 hmpos hm hVol hαlow hα1 hγlow hthr
  obtain ⟨a, haS, hinj, hpair⟩ :=
    config438_of_count hmpos hm hγ hXS hWS hZ hDom
  exact ⟨a, haS, hinj, hpair⟩

#print axioms collision438
#print axioms config438_of_count
#print axioms dom438_arith_exists
#print axioms ledger438
#print axioms config438_of_gains

end
end Erdos787Analytic.Sub440Config
