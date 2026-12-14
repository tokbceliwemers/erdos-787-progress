import Erdos787Analytic.Sub185AvgPerIndex

namespace Erdos787Analytic
namespace Sub198BonferroniSigma

open Finset
open Erdos787Analytic.Sub91SamplerGlue
open Erdos787Analytic.Sub99SamplerProduct
open Erdos787Analytic.Sub163GramCentred
open Erdos787Analytic.Sub163GramDichotomy
open Erdos787Analytic.Sub180KHyp
open Erdos787Analytic.Sub176Bonferroni
open Erdos787Analytic.Sub185AvgPerIndex

/-! ## §198.1. Indicators, centred monomials over the full product space -/

/-- Indicator of the edge event `x_{p.i} + x_{p.j} ∈ 2Ã_{p.j}` on tuples. -/
noncomputable def ind198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (p : CollisionPair K) (t : Fin K → ZMod N) : ℝ :=
  if t p.i + t p.j ∈ twoMulFinset (Ã p.j) then 1 else 0

/-- Centred monomial over the full product space `∏ Xᵢ`:
`mono198 X Ã S = E_t[∏_{p∈S} J_p(t_{p.i}, t_{p.j})]` (counting form).
For `S = ∅` this is `1`. -/
noncomputable def mono198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (S : Finset (CollisionPair K)) : ℝ :=
  (∑ t ∈ Fintype.piFinset X, ∏ p ∈ S, J163 X Ã p (t p.i) (t p.j)) /
    (∏ i, ((X i).card : ℝ))

/-- **The remaining monomial hypothesis (verbatim).**  The sum of absolute
values of all nonempty centred monomials over the full product space is
`≤ 1/2`.  §198.4 bounds the `|S| ≤ 2` and (one-sided) `|S| = 3` star terms at
the last vertex and shows `|S| ≥ 4` star terms are not controlled by pairwise
data alone; `MonoBudget198` is therefore *not* discharged from `σ ≤ v163`
in this file. -/
def MonoBudget198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N)) : Prop :=
  ∑ S ∈ Finset.univ.powerset.filter (fun S => S ≠ ∅), |mono198 X Ã S| ≤ 1 / 2

/-- Internal edges: pairs of `CollisionPair (k+1)` not landing on `last k`,
as a finset (image of `CollisionPair k` under `castSucc` on both indices). -/
def internalEdges198 (k : ℕ) : Finset (CollisionPair (k + 1)) :=
  Finset.univ.image (fun q : CollisionPair k =>
    ⟨Fin.castSucc q.i, Fin.castSucc q.j, Fin.castSucc_lt_castSucc_iff.mpr q.hij⟩)

theorem castSuccPair198_injective (k : ℕ) :
    Function.Injective (fun q : CollisionPair k =>
      (⟨Fin.castSucc q.i, Fin.castSucc q.j,
        Fin.castSucc_lt_castSucc_iff.mpr q.hij⟩ : CollisionPair (k + 1))) := by
  intro a b hab
  obtain ⟨ai, aj, haij⟩ := a
  obtain ⟨bi, bj, hbij⟩ := b
  simp only [CollisionPair.mk.injEq] at hab
  obtain ⟨hi, hj⟩ := hab
  have hi' : ai = bi := Fin.castSucc_injective k hi
  have hj' : aj = bj := Fin.castSucc_injective k hj
  subst hi'
  subst hj'
  rfl

theorem prod_internalEdges198 {k : ℕ} (f : CollisionPair (k + 1) → ℝ) :
    (∏ p ∈ internalEdges198 k, f p) =
      ∏ q : CollisionPair k, f ⟨Fin.castSucc q.i, Fin.castSucc q.j,
        Fin.castSucc_lt_castSucc_iff.mpr q.hij⟩ := by
  unfold internalEdges198
  rw [Finset.prod_image]
  · intro a _ b _ hab
    exact castSuccPair198_injective k hab

/-- `J163 ≥ -1` (as `f ≥ 0` and `J = (f-β)/β`; if `β = 0` then `J = 0`). -/
theorem J163_ge_neg_one198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (p : CollisionPair K) (x y : ZMod N) : -1 ≤ J163 X Ã p x y := by
  by_cases hβ : pairDensity X Ã p.i p.j = 0
  · have hJ : J163 X Ã p x y = 0 := by unfold J163; rw [ite_eq_left hβ]
    rw [hJ]; norm_num
  · have hβnn : 0 ≤ pairDensity X Ã p.i p.j := pairDensity_nonneg X Ã _ _
    have hβpos : 0 < pairDensity X Ã p.i p.j :=
      lt_of_le_of_ne hβnn (Ne.symm hβ)
    have hJ : J163 X Ã p x y =
        ((if x + y ∈ twoMulFinset (Ã p.j) then (1 : ℝ) else 0) -
          pairDensity X Ã p.i p.j) / pairDensity X Ã p.i p.j := by
      unfold J163
      rw [ite_eq_right hβ]
    rw [hJ]
    have hind : (0 : ℝ) ≤ (if x + y ∈ twoMulFinset (Ã p.j) then (1 : ℝ) else 0) := by
      split <;> norm_num
    rw [le_div_iff₀ hβpos]
    simp only [neg_mul, one_mul]
    linarith

/-- Uncentring: `ind = β·(1 + J)` when `β ≠ 0`. -/
theorem ind198_eq198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (p : CollisionPair K) (t : Fin K → ZMod N)
    (hβ : pairDensity X Ã p.i p.j ≠ 0) :
    ind198 X Ã p t =
      pairDensity X Ã p.i p.j * (1 + J163 X Ã p (t p.i) (t p.j)) := by
  have hJ : J163 X Ã p (t p.i) (t p.j) =
      ((if t p.i + t p.j ∈ twoMulFinset (Ã p.j) then (1 : ℝ) else 0) -
        pairDensity X Ã p.i p.j) / pairDensity X Ã p.i p.j := by
    unfold J163
    rw [ite_eq_right hβ]
  rw [hJ]
  unfold ind198
  field_simp
  ring

theorem card_prod_ne198 {N K : ℕ} {X : Fin K → Finset (ZMod N)}
    (hXne : ∀ i, (X i).Nonempty) :
    (∏ i, ((X i).card : ℝ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hpos : 0 < (X i).card := Finset.card_pos.mpr (hXne i)
  positivity

theorem card_prod_pos198 {N K : ℕ} {X : Fin K → Finset (ZMod N)}
    (hXne : ∀ i, (X i).Nonempty) :
    0 < ∏ i, ((X i).card : ℝ) :=
  Finset.prod_pos fun i _ => by
    exact_mod_cast Finset.card_pos.mpr (hXne i)

theorem mono198_empty198 {N K : ℕ} {X Ã : Fin K → Finset (ZMod N)}
    (hXne : ∀ i, (X i).Nonempty) : mono198 X Ã ∅ = 1 := by
  unfold mono198
  simp only [Finset.prod_empty]
  rw [Finset.sum_const, Fintype.card_piFinset]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_prod]
  have hne := card_prod_ne198 hXne
  field_simp

/-- **Full inclusion–exclusion expansion over an edge finset `E`:**
`∑_t ∏_{p∈E} ind_p(t) = (∏_{p∈E} β_p)(∏ᵢ|Xᵢ|) · ∑_{S⊆E} mono198(S)`. -/
theorem sum_pi_prod_ind_expand198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (E : Finset (CollisionPair K)) (hXne : ∀ i, (X i).Nonempty)
    (hβ : ∀ p : CollisionPair K, pairDensity X Ã p.i p.j ≠ 0) :
    (∑ t ∈ Fintype.piFinset X, ∏ p ∈ E, ind198 X Ã p t) =
      (∏ p ∈ E, pairDensity X Ã p.i p.j) * (∏ i, ((X i).card : ℝ)) *
        ∑ S ∈ E.powerset, mono198 X Ã S := by
  have hcardne := card_prod_ne198 hXne
  have hterm : ∀ t : Fin K → ZMod N, (∏ p ∈ E, ind198 X Ã p t) =
      (∏ p ∈ E, pairDensity X Ã p.i p.j) *
        ∑ S ∈ E.powerset, ∏ p ∈ S, J163 X Ã p (t p.i) (t p.j) := by
    intro t
    rw [Finset.prod_congr rfl (fun p _ => ind198_eq198 X Ã p t (hβ p)),
      Finset.prod_mul_distrib, Finset.prod_one_add]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  have hmono : (∑ t ∈ Fintype.piFinset X, ∏ p ∈ S, J163 X Ã p (t p.i) (t p.j)) =
      (∏ i, ((X i).card : ℝ)) * mono198 X Ã S := by
    unfold mono198
    field_simp
  rw [hmono]
  ring

/-! ## §198.2. The `t = 1` Bonferroni main term already fails at `k = 4`

For the independent model (`f_j` independent, mean `β = 1/2`), the `t = 1`
truncated Bonferroni sum `∑_{s≤3} (-1)^s C(k,s)(1-β)^s` is `0` at `k = 4`,
below the target `(1/4)β^k = 1/64`.  Centred monomials tending to `0` (the
`σ`-small regime) therefore cannot rescue `BonferroniAvg185 X Ã 1` in general;
the full inclusion–exclusion expansion (§198.3) is necessary. -/

theorem bonferroni_t1_main_term198 :
    (∑ s ∈ Finset.range (2 * 1 + 2), (-1 : ℝ) ^ s *
      ((Nat.choose 4 s : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s) <
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 4 := by
  norm_num [Finset.sum_range_succ, show Nat.choose 4 0 = 1 from rfl,
    show Nat.choose 4 1 = 4 from rfl, show Nat.choose 4 2 = 6 from rfl,
    show Nat.choose 4 3 = 4 from rfl]

/-! ## §198.3. Identifications and the conditional theorem from `MonoBudget198` -/

theorem sum_piFinset_snoc198 {N k : ℕ} (X : Fin (k + 1) → Finset (ZMod N))
    (F : (Fin (k + 1) → ZMod N) → ℝ) :
    (∑ t ∈ Fintype.piFinset X, F t) =
      ∑ past ∈ Fintype.piFinset (fun i => X (Fin.castSucc i)),
        ∑ x ∈ X (Fin.last k), F (Fin.snoc past x) := by
  have hmap : Fintype.piFinset X =
      ((X (Fin.last k)) ×ˢ (Fintype.piFinset (fun i => X (Fin.castSucc i)))).map
        (Fin.snocEquiv (fun _ => ZMod N)).toEmbedding := by
    ext t
    simp only [Fintype.mem_piFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_product, Fin.snocEquiv_apply]
    constructor
    · intro ht
      refine ⟨(t (Fin.last k), Fin.init t), ⟨ht _, fun i => ht _⟩, ?_⟩
      simp [Fin.snoc_init_self]
    · rintro ⟨⟨x, past⟩, ⟨hx, hpast⟩, rfl⟩
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact hpast j
      · simp only [Fin.snoc_last]
        exact hx
  rw [hmap, Finset.sum_map, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro past _
  apply Finset.sum_congr rfl
  intro x _
  simp [Fin.snocEquiv_apply]

/-- Product of edge indicators is the indicator of the all-pairs condition. -/
theorem prod_ind_eq_if198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (t : Fin K → ZMod N) :
    (∏ p : CollisionPair K, ind198 X Ã p t) =
      if (∀ i j : Fin K, i < j → t i + t j ∈ twoMulFinset (Ã j)) then 1 else 0 := by
  by_cases h : ∀ i j : Fin K, i < j → t i + t j ∈ twoMulFinset (Ã j)
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro p _
    unfold ind198
    rw [if_pos (h p.i p.j p.hij)]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, j, hij, hnot⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨i, j, hij⟩ : CollisionPair K))
    unfold ind198
    rw [if_neg hnot]

/-- `|prodGoodTuples|` as a sum of monomial indicators. -/
theorem card_prodGoodTuples_eq_sum198 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N)) :
    ((prodGoodTuples X Ã).card : ℝ) =
      ∑ t ∈ Fintype.piFinset X, ∏ p : CollisionPair K, ind198 X Ã p t := by
  have hnat : (prodGoodTuples X Ã).card =
      ∑ t ∈ Fintype.piFinset X,
        (if (∀ i j : Fin K, i < j → t i + t j ∈ twoMulFinset (Ã j)) then 1 else 0 : ℕ) := by
    unfold prodGoodTuples
    rw [Finset.card_filter]
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
  push_cast at hcast
  rw [hcast]
  apply Finset.sum_congr rfl
  intro t _
  rw [prod_ind_eq_if198 X Ã t]

/-- The indicator of the last-step fibre condition is a product. -/
theorem prod_last_ind_eq_if198 {N k : ℕ} (Ã : Fin (k + 1) → Finset (ZMod N))
    (past : Fin k → ZMod N) (x : ZMod N) :
    (∏ j : Fin k, if past j + x ∈ twoMulFinset (Ã (Fin.last k)) then (1 : ℝ) else 0) =
      if (∀ j : Fin k, past j + x ∈ twoMulFinset (Ã (Fin.last k))) then 1 else 0 := by
  by_cases h : ∀ j : Fin k, past j + x ∈ twoMulFinset (Ã (Fin.last k))
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j _
    rw [if_pos (h j)]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hnot⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hnot)

/-- Pointwise splitting of the full indicator at a `snoc` tuple into
internal (past) times last-step factors. -/
theorem prod_ind_snoc198 {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N))
    (past : Fin k → ZMod N) (x : ZMod N) :
    (∏ p : CollisionPair (k + 1), ind198 X Ã p (Fin.snoc past x)) =
      (∏ q : CollisionPair k, ind198 (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) q past) *
        ∏ j : Fin k, if past j + x ∈ twoMulFinset (Ã (Fin.last k)) then (1 : ℝ) else 0 := by
  have h := prod_collisionPair_succ163 (m := k)
    (f := fun a b => if (Fin.snoc past x : Fin (k + 1) → ZMod N) a +
      (Fin.snoc past x : Fin (k + 1) → ZMod N) b ∈
      twoMulFinset (Ã b) then (1 : ℝ) else 0)
  calc (∏ p : CollisionPair (k + 1), ind198 X Ã p (Fin.snoc past x)) =
        ∏ p : CollisionPair (k + 1),
          (fun a b => if (Fin.snoc past x : Fin (k + 1) → ZMod N) a +
            (Fin.snoc past x : Fin (k + 1) → ZMod N) b ∈
            twoMulFinset (Ã b) then (1 : ℝ) else 0) p.i p.j := rfl
    _ = (∏ q : CollisionPair k,
          (fun a b => if (Fin.snoc past x : Fin (k + 1) → ZMod N) a +
            (Fin.snoc past x : Fin (k + 1) → ZMod N) b ∈
            twoMulFinset (Ã b) then (1 : ℝ) else 0)
            (Fin.castSucc q.i) (Fin.castSucc q.j)) *
        ∏ j : Fin k,
          (fun a b => if (Fin.snoc past x : Fin (k + 1) → ZMod N) a +
            (Fin.snoc past x : Fin (k + 1) → ZMod N) b ∈
            twoMulFinset (Ã b) then (1 : ℝ) else 0)
            (Fin.castSucc j) (Fin.last k) := h
    _ = (∏ q : CollisionPair k, ind198 (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) q past) *
        ∏ j : Fin k, if past j + x ∈ twoMulFinset (Ã (Fin.last k)) then (1 : ℝ) else 0 := by
        congr 1
        · apply Finset.prod_congr rfl
          intro q _
          unfold ind198
          simp [Fin.snoc_castSucc]
        · apply Finset.prod_congr rfl
          intro j _
          simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The `AvgLastStep185` fibre sum is the full product-space indicator sum. -/
theorem fiberSum_eq_sum_pi_prod198 {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N)) :
    (∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
      (((X (Fin.last k)).filter
        (fun x => ∀ j : Fin k, past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ)) =
      ∑ t ∈ Fintype.piFinset X, ∏ p : CollisionPair (k + 1), ind198 X Ã p t := by
  rw [sum_piFinset_snoc198 X (fun t => ∏ p : CollisionPair (k + 1), ind198 X Ã p t)]
  have hpt : ∀ past ∈ Fintype.piFinset (fun i => X (Fin.castSucc i)),
      (∑ x ∈ X (Fin.last k),
        ∏ p : CollisionPair (k + 1), ind198 X Ã p (Fin.snoc past x)) =
        (∏ q : CollisionPair k,
          ind198 (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) q past) *
          (((X (Fin.last k)).filter
            (fun x => ∀ j : Fin k, past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := by
    intro past _
    have hcard : (((X (Fin.last k)).filter
          (fun x => ∀ j : Fin k, past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) =
        ∑ x ∈ X (Fin.last k),
          ∏ j : Fin k, if past j + x ∈ twoMulFinset (Ã (Fin.last k)) then (1 : ℝ) else 0 := by
      have hnat := Finset.card_filter
        (fun x => ∀ j : Fin k, past j + x ∈ twoMulFinset (Ã (Fin.last k)))
        (X (Fin.last k))
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast at hcast
      rw [hcast]
      apply Finset.sum_congr rfl
      intro x _
      rw [prod_last_ind_eq_if198]
    rw [hcard, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact prod_ind_snoc198 X Ã past x
  rw [Finset.sum_congr rfl hpt]
  unfold prodGoodTuples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro past _
  rw [prod_ind_eq_if198 (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) past]
  by_cases hp : ∀ i j : Fin k, i < j →
      past i + past j ∈ twoMulFinset ((Ã ∘ Fin.castSucc) j) <;> simp [hp]

/-- `|past-good| · |X_last|` as a full product-space internal indicator sum. -/
theorem cardPast_mul_cardLast_eq_sum_pi_internal198 {N k : ℕ}
    (X Ã : Fin (k + 1) → Finset (ZMod N)) :
    ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) *
        ((X (Fin.last k)).card : ℝ) =
      ∑ t ∈ Fintype.piFinset X, ∏ p ∈ internalEdges198 k, ind198 X Ã p t := by
  rw [sum_piFinset_snoc198 X
    (fun t => ∏ p ∈ internalEdges198 k, ind198 X Ã p t)]
  have hpt : ∀ past ∈ Fintype.piFinset (fun i => X (Fin.castSucc i)),
      ∀ x ∈ X (Fin.last k),
        (∏ p ∈ internalEdges198 k, ind198 X Ã p (Fin.snoc past x)) =
          ∏ q : CollisionPair k,
            ind198 (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) q past := by
    intro past _ x _
    rw [prod_internalEdges198]
    apply Finset.prod_congr rfl
    intro q _
    unfold ind198
    simp [Fin.snoc_castSucc]
  rw [Finset.sum_congr rfl (fun past hpast =>
    Finset.sum_congr rfl (hpt past hpast))]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm (((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ))
    (((X (Fin.last k)).card : ℝ)), card_prodGoodTuples_eq_sum198]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro past _
  rfl

/-- Bracket bound: if `MonoBudget198` holds, then for every edge finset `E`
the bracket `∑_{S⊆E} mono198(S)` is within `1/2` of `1` (for `E = univ`
this is the full bracket; for `E = internalEdges198 k` the past bracket). -/
theorem bracket_abs_le198 {N K : ℕ} {X Ã : Fin K → Finset (ZMod N)}
    (hXne : ∀ i, (X i).Nonempty) (E : Finset (CollisionPair K))
    (hMono : MonoBudget198 X Ã) :
    |(∑ S ∈ E.powerset, mono198 X Ã S) - 1| ≤ 1 / 2 := by
  have hsplit : (∑ S ∈ E.powerset, mono198 X Ã S) =
      1 + ∑ S ∈ E.powerset.filter (fun S => S ≠ ∅), mono198 X Ã S := by
    have hmem : (∅ : Finset (CollisionPair K)) ∈ E.powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset E)
    have h1 := (Finset.add_sum_erase E.powerset (mono198 X Ã) hmem).symm
    rw [mono198_empty198 hXne] at h1
    have hfilt : E.powerset.filter (fun S => S ≠ ∅) = E.powerset.erase ∅ := by
      ext S
      simp [Finset.mem_erase, and_comm]
    rw [hfilt]
    exact h1
  have hle1 : |∑ S ∈ E.powerset.filter (fun S => S ≠ ∅), mono198 X Ã S| ≤
      ∑ S ∈ E.powerset.filter (fun S => S ≠ ∅), |mono198 X Ã S| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsub : E.powerset.filter (fun S => S ≠ ∅) ⊆
      Finset.univ.powerset.filter (fun S => S ≠ ∅) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.subset_univ S, hS.2⟩
  have hle2 : (∑ S ∈ E.powerset.filter (fun S => S ≠ ∅), |mono198 X Ã S|) ≤
      ∑ S ∈ Finset.univ.powerset.filter (fun S => S ≠ ∅), |mono198 X Ã S| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => abs_nonneg _)
  unfold MonoBudget198 at hMono
  have hdiff : (∑ S ∈ E.powerset, mono198 X Ã S) - 1 =
      ∑ S ∈ E.powerset.filter (fun S => S ≠ ∅), mono198 X Ã S := by
    rw [hsplit]; ring
  rw [hdiff]
  linarith

/-- **Conditional last step:** nonempty blocks, all edge densities positive,
and `MonoBudget198` imply `AvgLastStep185`.  The hypotheses
`¬CarrierInc163` and `σ ≤ v163` are *not* used here; `MonoBudget198` is the
load-bearing remaining input (see the wrapper below). -/
theorem avgLastStep198_of_monoBudget {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N))
    (hXne : ∀ i, (X i).Nonempty)
    (hβ : ∀ p : CollisionPair (k + 1), 0 < pairDensity X Ã p.i p.j)
    (hMono : MonoBudget198 X Ã) : AvgLastStep185 X Ã := by
  have hβne : ∀ p : CollisionPair (k + 1), pairDensity X Ã p.i p.j ≠ 0 :=
    fun p => (hβ p).ne'
  have hβsplit : (∏ p : CollisionPair (k + 1), pairDensity X Ã p.i p.j) =
      (∏ p ∈ internalEdges198 k, pairDensity X Ã p.i p.j) *
        ∏ j : Fin k, pairDensity X Ã (Fin.castSucc j) (Fin.last k) := by
    rw [prod_internalEdges198 (fun p => pairDensity X Ã p.i p.j)]
    exact prod_collisionPair_succ163 (fun a b => pairDensity X Ã a b)
  set A : ℝ := (∏ p ∈ internalEdges198 k, pairDensity X Ã p.i p.j) *
    (∏ i, ((X i).card : ℝ)) *
    ∏ j : Fin k, pairDensity X Ã (Fin.castSucc j) (Fin.last k) with hAdef
  have hA : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun p _ => (hβ p).le)
        (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _))
      (Finset.prod_nonneg fun j _ =>
        (hβ ⟨Fin.castSucc j, Fin.last k, Fin.castSucc_lt_last j⟩).le)
  have hRHS : (∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
        (((X (Fin.last k)).filter
          (fun x => ∀ j : Fin k,
            past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ)) =
      A * ∑ S ∈ Finset.univ.powerset, mono198 X Ã S := by
    rw [fiberSum_eq_sum_pi_prod198]
    have h := sum_pi_prod_ind_expand198 X Ã Finset.univ hXne hβne
    rw [h, hβsplit, hAdef]
    ring
  have hPast : ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) *
        ((X (Fin.last k)).card : ℝ) =
      (∏ p ∈ internalEdges198 k, pairDensity X Ã p.i p.j) *
        (∏ i, ((X i).card : ℝ)) *
        ∑ S ∈ (internalEdges198 k).powerset, mono198 X Ã S := by
    rw [cardPast_mul_cardLast_eq_sum_pi_internal198]
    exact sum_pi_prod_ind_expand198 X Ã (internalEdges198 k) hXne hβne
  have hBracketAll := bracket_abs_le198 hXne Finset.univ hMono
  have hBracketInt := bracket_abs_le198 hXne (internalEdges198 k) hMono
  have hAllge : (1 / 2 : ℝ) ≤ ∑ S ∈ Finset.univ.powerset, mono198 X Ã S := by
    have h := (abs_le.mp hBracketAll).1
    linarith
  have hIntle : (∑ S ∈ (internalEdges198 k).powerset, mono198 X Ã S) ≤ 3 / 2 := by
    have h := (abs_le.mp hBracketInt).2
    linarith
  have hLHS : (1 / 4 : ℝ) * (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
        ((X (Fin.last k)).card : ℝ) *
        ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) =
      (1 / 4 : ℝ) * A *
        ∑ S ∈ (internalEdges198 k).powerset, mono198 X Ã S := by
    rw [hAdef]
    calc (1 / 4 : ℝ) * (∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            ((X (Fin.last k)).card : ℝ) *
            ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ)
        = (1 / 4 : ℝ) * (∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            (((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) *
              ((X (Fin.last k)).card : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * A *
            ∑ S ∈ (internalEdges198 k).powerset, mono198 X Ã S := by
          rw [hPast, hAdef]
          ring
  unfold AvgLastStep185
  rw [hRHS, hLHS]
  calc (1 / 4 : ℝ) * A *
        (∑ S ∈ (internalEdges198 k).powerset, mono198 X Ã S)
      ≤ (1 / 4 : ℝ) * A * (3 / 2) :=
        mul_le_mul_of_nonneg_left hIntle (mul_nonneg (by norm_num) hA)
    _ ≤ A * (1 / 2) := by linarith
    _ ≤ A * (∑ S ∈ Finset.univ.powerset, mono198 X Ã S) :=
        mul_le_mul_of_nonneg_left hAllge hA

/-- Wrapper in the exact shape of `SmallSigmaLastStep185`, with the load-bearing
hypotheses made explicit: `hmax` (`¬CarrierInc163`) and `hσ`
(`sigmaAudit163 ≤ v163 (k+1)`, i.e. `σ ≤ 1/(4(k+1))`) are *not* used in the
proof; the implication is discharged by `MonoBudget198` (+ nonemptiness and
`β > 0`).  This isolates precisely what a proof of
`SmallSigmaLastStep185` from `σ` still has to supply. -/
theorem avgLastStep198_of_smallSigma_and_monoBudget {N k : ℕ}
    (X Ã : Fin (k + 1) → Finset (ZMod N))
    (hmax : ¬ CarrierInc163 X Ã) (hσ : sigmaAudit163 X Ã ≤ v163 (k + 1))
    (hXne : ∀ i, (X i).Nonempty)
    (hβ : ∀ p : CollisionPair (k + 1), 0 < pairDensity X Ã p.i p.j)
    (hMono : MonoBudget198 X Ã) : AvgLastStep185 X Ã :=
  avgLastStep198_of_monoBudget X Ã hXne hβ hMono

/-- `MonoBudget198` is automatic for `K = 1` (there are no collision pairs). -/
theorem monoBudget198_one {N : ℕ} (X Ã : Fin 1 → Finset (ZMod N)) :
    MonoBudget198 X Ã := by
  have hempty : IsEmpty (CollisionPair 1) := ⟨fun p => by
    have h1 := p.i.isLt
    have h2 := p.j.isLt
    have h3 : p.i.val < p.j.val := p.hij
    omega⟩
  haveI := hempty
  unfold MonoBudget198
  have hf : Finset.univ.powerset.filter (fun S : Finset (CollisionPair 1) => S ≠ ∅) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun S _hS => by
      by_contra hne
      push_neg at hne
      obtain ⟨p, _hp⟩ := hne
      exact IsEmpty.false p)
  rw [hf]
  simp

/-- The `k = 0` last step, unconditionally on nonempty blocks (no pair
conditions; `MonoBudget198` is vacuous and every `β`-positivity hypothesis is
vacuous over `CollisionPair 1`). -/
theorem avgLastStep198_k0 {N : ℕ} (X Ã : Fin 1 → Finset (ZMod N))
    (hXne : ∀ i, (X i).Nonempty) : AvgLastStep185 X Ã := by
  apply avgLastStep198_of_monoBudget X Ã hXne _ (monoBudget198_one X Ã)
  intro p
  exfalso
  have h1 := p.i.isLt
  have h2 := p.j.isLt
  have h3 : p.i.val < p.j.val := p.hij
  omega

/-- If the last block is empty, the last step is trivial (`0 ≤ sum`). -/
theorem avgLastStep198_of_last_empty {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N))
    (hL : X (Fin.last k) = ∅) : AvgLastStep185 X Ã := by
  unfold AvgLastStep185
  rw [hL]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
  exact Finset.sum_nonneg fun past _ => Nat.cast_nonneg _

/-! ## §198.4. Star monomials at the last vertex: what pairwise `σ` controls

For the last-step edges `p_j = (j, last)`, write
`b_j(x) = E_{u∈X_j} J_{p_j}(u,x)` (the column deviation, `x ∈ X_last`).
Sub185 gives `E_x b_j² ≤ σ` (`colDevSq_le185`) and
`|E_x b_p b_q| ≤ σ` (`covColDev185`).  Below: `|b_j| ≤ β_j⁻¹` and `b_j ≥ -1`;
the general star bound `|E_x∏_{j∈S} b_j| ≤ σ∏_{j∈S∖{p,q}} β_j⁻¹`; and the
sharp one-sided triple bound `E_x[b_pb_qb_r] ≥ -4σ` (using only
`b_j ≥ -1`, `E b_j² ≤ σ`). -/

/-- The last-step edge `(j, last k)` in `Fin (k+1)`. -/
def lastEdge198 {k : ℕ} (j : Fin k) : CollisionPair (k + 1) :=
  ⟨Fin.castSucc j, Fin.last k, Fin.castSucc_lt_last j⟩

/-- Column deviation `b_j(x) = E_{u∈X_j} J_{p_j}(u,x)` for the last-step edge. -/
noncomputable def bDev198 {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N))
    (j : Fin k) (x : ZMod N) : ℝ :=
  (∑ u ∈ X (Fin.castSucc j), J163 X Ã (lastEdge198 j) u x) /
    ((X (Fin.castSucc j)).card : ℝ)

theorem bDev198_abs_le198 {N k : ℕ} {X Ã : Fin (k + 1) → Finset (ZMod N)}
    (hXne : ∀ i, (X i).Nonempty) (j : Fin k) (x : ZMod N) :
    |bDev198 X Ã j x| ≤
      (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ := by
  have hcardpos : (0 : ℝ) < ((X (Fin.castSucc j)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (hXne _)
  have hterm : ∀ u ∈ X (Fin.castSucc j),
      |J163 X Ã (lastEdge198 j) u x| ≤
        (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ :=
    fun u _ => J163_abs_le163 X Ã hXne (lastEdge198 j) u x
  have hsum : |∑ u ∈ X (Fin.castSucc j), J163 X Ã (lastEdge198 j) u x| ≤
      ((X (Fin.castSucc j)).card : ℝ) *
        (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ := by
    calc |∑ u ∈ X (Fin.castSucc j), J163 X Ã (lastEdge198 j) u x|
        ≤ ∑ u ∈ X (Fin.castSucc j), |J163 X Ã (lastEdge198 j) u x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ X (Fin.castSucc j),
            (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ((X (Fin.castSucc j)).card : ℝ) *
            (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ := by
          simp
  unfold bDev198
  have hcardabs : |((X (Fin.castSucc j)).card : ℝ)| =
      ((X (Fin.castSucc j)).card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, hcardabs]
  calc |∑ u ∈ X (Fin.castSucc j), J163 X Ã (lastEdge198 j) u x| /
        ((X (Fin.castSucc j)).card : ℝ)
      ≤ (((X (Fin.castSucc j)).card : ℝ) *
          (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹) /
          ((X (Fin.castSucc j)).card : ℝ) :=
        (div_le_div_iff_of_pos_right hcardpos).mpr hsum
    _ = (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ :=
        mul_div_cancel_left₀ _ (ne_of_gt hcardpos)

theorem bDev198_ge_neg_one198 {N k : ℕ} {X Ã : Fin (k + 1) → Finset (ZMod N)}
    (hXne : ∀ i, (X i).Nonempty) (j : Fin k) (x : ZMod N) :
    -1 ≤ bDev198 X Ã j x := by
  have hcardpos : (0 : ℝ) < ((X (Fin.castSucc j)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (hXne _)
  have hsum : -((X (Fin.castSucc j)).card : ℝ) ≤
      ∑ u ∈ X (Fin.castSucc j), J163 X Ã (lastEdge198 j) u x := by
    have h : (∑ _u ∈ X (Fin.castSucc j), (-1 : ℝ)) ≤
        ∑ u ∈ X (Fin.castSucc j), J163 X Ã (lastEdge198 j) u x :=
      Finset.sum_le_sum fun u _ => J163_ge_neg_one198 X Ã (lastEdge198 j) u x
    simpa using h
  unfold bDev198
  rw [le_div_iff₀ hcardpos]
  linarith

theorem sum_bDev198_sq_le198 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} (hXne : ∀ i, (X i).Nonempty)
    (j : Fin k) :
    (∑ x ∈ X (Fin.last k), (bDev198 X Ã j x) ^ 2) /
        ((X (Fin.last k)).card : ℝ) ≤ sigmaAudit163 X Ã := by
  unfold bDev198
  exact colDevSq_le185 X Ã (lastEdge198 j) (hXne _) (hXne _)

/-- Cauchy–Schwarz in the form used repeatedly below. -/
theorem sum_mul_abs_le_of_sq198 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∑ x ∈ s, (f x) ^ 2 ≤ C) (hg : ∑ x ∈ s, (g x) ^ 2 ≤ C) :
    |∑ x ∈ s, f x * g x| ≤ C := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hprod : (∑ x ∈ s, (f x) ^ 2) * (∑ x ∈ s, (g x) ^ 2) ≤ C * C :=
    mul_le_mul hf hg (Finset.sum_nonneg fun x _ => sq_nonneg _) hC
  have hsq : (∑ x ∈ s, f x * g x) ^ 2 ≤ C ^ 2 := by
    rw [pow_two C]
    exact le_trans hcs hprod
  exact abs_le_of_sq_le_sq hsq hC

theorem sum_bDev198_sq_le_card198 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} (hXne : ∀ i, (X i).Nonempty)
    (j : Fin k) :
    (∑ x ∈ X (Fin.last k), (bDev198 X Ã j x) ^ 2) ≤
      sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ) := by
  have hcardpos : (0 : ℝ) < ((X (Fin.last k)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (hXne _)
  exact (div_le_iff₀ hcardpos).mp (sum_bDev198_sq_le198 hXne j)

/-- Pair absolute bound: `∑_x |b_p b_q| ≤ σ·|X_last|` (stronger form of the
signed `covColDev185`, by Cauchy–Schwarz on `|b|`). -/
theorem sum_bDev198_abs_mul_le198 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} (hXne : ∀ i, (X i).Nonempty)
    (p q : Fin k) :
    (∑ x ∈ X (Fin.last k), |bDev198 X Ã p x * bDev198 X Ã q x|) ≤
      sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ) := by
  have hCp : (∑ x ∈ X (Fin.last k), (bDev198 X Ã p x) ^ 2) ≤
      sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ) :=
    sum_bDev198_sq_le_card198 hXne p
  have hCq : (∑ x ∈ X (Fin.last k), (bDev198 X Ã q x) ^ 2) ≤
      sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ) :=
    sum_bDev198_sq_le_card198 hXne q
  have hCnn : (0 : ℝ) ≤ sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ) :=
    mul_nonneg (sigmaAudit163_nonneg X Ã) (Nat.cast_nonneg _)
  have h := sum_mul_abs_le_of_sq198 (X (Fin.last k))
    (fun x => |bDev198 X Ã p x|) (fun x => |bDev198 X Ã q x|)
    (sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ)) hCnn
    (by simpa [sq_abs] using hCp) (by simpa [sq_abs] using hCq)
  rw [abs_of_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h
  have heq : (∑ x ∈ X (Fin.last k), |bDev198 X Ã p x * bDev198 X Ã q x|) =
      ∑ x ∈ X (Fin.last k), |bDev198 X Ã p x| * |bDev198 X Ã q x| :=
    Finset.sum_congr rfl fun x _ => abs_mul _ _
  rw [heq]
  exact h

/-- **General star bound:** for `p ≠ q` in `S`,
`|E_x∏_{j∈S} b_j| ≤ σ · ∏_{j∈S∖{p,q}} β_j⁻¹`.
The `β_j⁻¹` factors (from `|b_j| ≤ β_j⁻¹`) are exactly what pairwise `σ`
cannot remove for `|S| ≥ 4` — see §198.5. -/
theorem star_abs_le198 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} (hXne : ∀ i, (X i).Nonempty)
    (S : Finset (Fin k)) (p q : Fin k) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    |(∑ x ∈ X (Fin.last k), ∏ j ∈ S, bDev198 X Ã j x) /
        ((X (Fin.last k)).card : ℝ)| ≤
      sigmaAudit163 X Ã *
        ∏ j ∈ (S.erase p).erase q,
          (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ := by
  set T : Finset (Fin k) := (S.erase p).erase q with hTdef
  set C : ℝ := ∏ j ∈ T, (pairDensity X Ã (Fin.castSucc j) (Fin.last k))⁻¹ with hCdef
  have hCnn : 0 ≤ C := by
    rw [hCdef]
    exact Finset.prod_nonneg fun j _ =>
      inv_nonneg.mpr (pairDensity_nonneg X Ã _ _)
  have hcardpos : (0 : ℝ) < ((X (Fin.last k)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (hXne _)
  have hq' : q ∈ S.erase p := Finset.mem_erase.mpr ⟨fun h => hpq h.symm, hq⟩
  have hsplit : ∀ x : ZMod N, (∏ j ∈ S, bDev198 X Ã j x) =
      (∏ j ∈ T, bDev198 X Ã j x) * (bDev198 X Ã p x * bDev198 X Ã q x) := by
    intro x
    have h1 : (∏ j ∈ S, bDev198 X Ã j x) =
        bDev198 X Ã p x * ∏ j ∈ S.erase p, bDev198 X Ã j x :=
      (Finset.mul_prod_erase S (fun j => bDev198 X Ã j x) hp).symm
    have h2 : (∏ j ∈ S.erase p, bDev198 X Ã j x) =
        bDev198 X Ã q x * ∏ j ∈ T, bDev198 X Ã j x :=
      (Finset.mul_prod_erase (S.erase p) (fun j => bDev198 X Ã j x) hq').symm
    rw [h1, h2]
    ring
  have hpoint : ∀ x : ZMod N, |∏ j ∈ T, bDev198 X Ã j x| ≤ C := by
    intro x
    rw [hCdef, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
      (fun j _ => bDev198_abs_le198 hXne j x)
  have hsumabs : |∑ x ∈ X (Fin.last k), ∏ j ∈ S, bDev198 X Ã j x| ≤
      C * (sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ)) := by
    calc |∑ x ∈ X (Fin.last k), ∏ j ∈ S, bDev198 X Ã j x|
        ≤ ∑ x ∈ X (Fin.last k), |∏ j ∈ S, bDev198 X Ã j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ X (Fin.last k),
            C * |bDev198 X Ã p x * bDev198 X Ã q x| := by
          apply Finset.sum_le_sum
          intro x _
          rw [hsplit x, abs_mul]
          exact mul_le_mul_of_nonneg_right (hpoint x) (abs_nonneg _)
      _ = C * ∑ x ∈ X (Fin.last k), |bDev198 X Ã p x * bDev198 X Ã q x| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * (sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_bDev198_abs_mul_le198 hXne p q) hCnn
  have hcardabs : |((X (Fin.last k)).card : ℝ)| =
      ((X (Fin.last k)).card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, hcardabs]
  calc |∑ x ∈ X (Fin.last k), ∏ j ∈ S, bDev198 X Ã j x| /
        ((X (Fin.last k)).card : ℝ)
      ≤ (C * (sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ))) /
          ((X (Fin.last k)).card : ℝ) :=
        (div_le_div_iff_of_pos_right hcardpos).mpr hsumabs
    _ = sigmaAudit163 X Ã * C := by
        field_simp

theorem sq_max_le198 (a : ℝ) : (max a 0) ^ 2 ≤ a ^ 2 := by
  by_cases h : 0 ≤ a
  · rw [max_eq_left h]
  · rw [max_eq_right (not_le.mp h).le]
    simp [sq_nonneg a]

theorem sq_max_neg_le198 (a : ℝ) : (max (-a) 0) ^ 2 ≤ a ^ 2 := by
  by_cases h : 0 ≤ a
  · rw [max_eq_right (by linarith)]
    simp [sq_nonneg a]
  · rw [max_eq_left (by linarith [not_le.mp h])]
    simp [neg_sq]

/-- **Abstract one-sided triple bound:** if `E f², E g², E h² ≤ C` (sums) and
`f, g, h ≥ -1`, then `∑ f·g·h ≥ -4C`.  Proof: expand `f = f⁺ - f⁻` etc.;
the four negative terms are each `≤ C` (drop a factor `≤ 1`, then
Cauchy–Schwarz), and the positive terms are dropped. -/
theorem triple_ge_of_sq198 {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∑ x ∈ s, (f x) ^ 2 ≤ C) (hg : ∑ x ∈ s, (g x) ^ 2 ≤ C)
    (hh : ∑ x ∈ s, (h x) ^ 2 ≤ C)
    (hf1 : ∀ x, -1 ≤ f x) (hg1 : ∀ x, -1 ≤ g x) (hh1 : ∀ x, -1 ≤ h x) :
    -4 * C ≤ ∑ x ∈ s, f x * g x * h x := by
  have hPnn : ∀ (u : ι → ℝ) x, 0 ≤ max (u x) 0 := fun u x => le_max_right _ _
  have hNnn : ∀ (u : ι → ℝ) x, 0 ≤ max (-u x) 0 := fun u x => le_max_right _ _
  have hdecomp : ∀ (u : ι → ℝ) x, u x = max (u x) 0 - max (-u x) 0 := by
    intro u x
    by_cases hx : 0 ≤ u x
    · rw [max_eq_left hx, max_eq_right (by linarith)]
      simp
    · rw [max_eq_right (not_le.mp hx).le, max_eq_left (by linarith [not_le.mp hx])]
      ring
  have hNle1 : ∀ x, max (-f x) 0 ≤ 1 ∧ max (-g x) 0 ≤ 1 ∧ max (-h x) 0 ≤ 1 := by
    intro x
    exact ⟨max_le (by linarith [hf1 x]) (by norm_num),
      max_le (by linarith [hg1 x]) (by norm_num),
      max_le (by linarith [hh1 x]) (by norm_num)⟩
  have hpoint : ∀ x, -(max (-f x) 0 * max (g x) 0 * max (h x) 0 +
        max (f x) 0 * max (-g x) 0 * max (h x) 0 +
        max (f x) 0 * max (g x) 0 * max (-h x) 0 +
        max (-f x) 0 * max (-g x) 0 * max (-h x) 0) ≤ f x * g x * h x := by
    intro x
    set a : ℝ := max (f x) 0 with ha
    set b : ℝ := max (-f x) 0 with hb
    set c : ℝ := max (g x) 0 with hc
    set d : ℝ := max (-g x) 0 with hd
    set e : ℝ := max (h x) 0 with he
    set w : ℝ := max (-h x) 0 with hw
    have ha0 : 0 ≤ a := le_max_right _ _
    have hb0 : 0 ≤ b := le_max_right _ _
    have hc0 : 0 ≤ c := le_max_right _ _
    have hd0 : 0 ≤ d := le_max_right _ _
    have he0 : 0 ≤ e := le_max_right _ _
    have hw0 : 0 ≤ w := le_max_right _ _
    have hnn1 : (0 : ℝ) ≤ a * c * e :=
      mul_nonneg (mul_nonneg ha0 hc0) he0
    have hnn2 : (0 : ℝ) ≤ a * d * w :=
      mul_nonneg (mul_nonneg ha0 hd0) hw0
    have hnn3 : (0 : ℝ) ≤ b * c * w :=
      mul_nonneg (mul_nonneg hb0 hc0) hw0
    have hnn4 : (0 : ℝ) ≤ b * d * e :=
      mul_nonneg (mul_nonneg hb0 hd0) he0
    have e1 : f x = a - b := hdecomp f x
    have e2 : g x = c - d := hdecomp g x
    have e3 : h x = e - w := hdecomp h x
    have hexp : (a - b) * (c - d) * (e - w) =
        (a * c * e + a * d * w + b * c * w + b * d * e) -
        (b * c * e + a * d * e + a * c * w + b * d * w) := by ring
    rw [e1, e2, e3, hexp]
    linarith
  -- each negative term sum ≤ C
  have hsqP : ∀ (u : ι → ℝ), (∑ x ∈ s, (max (u x) 0) ^ 2) ≤ C →
      ∀ (v : ι → ℝ), (∑ x ∈ s, (max (v x) 0) ^ 2) ≤ C →
      (∑ x ∈ s, max (u x) 0 * max (v x) 0) ≤ C := by
    intro u hu v hv
    have habs := sum_mul_abs_le_of_sq198 s (fun x => max (u x) 0)
      (fun x => max (v x) 0) C hC hu hv
    exact le_trans (le_abs_self _) habs
  have hsqN : ∀ (u : ι → ℝ), (∑ x ∈ s, (u x) ^ 2) ≤ C →
      ∀ (v : ι → ℝ), (∑ x ∈ s, (v x) ^ 2) ≤ C →
      (∑ x ∈ s, max (-u x) 0 * max (-v x) 0) ≤ C := by
    intro u hu v hv
    have hu' : (∑ x ∈ s, (max (-u x) 0) ^ 2) ≤ C :=
      le_trans (Finset.sum_le_sum fun x _ => sq_max_neg_le198 (u x)) hu
    have hv' : (∑ x ∈ s, (max (-v x) 0) ^ 2) ≤ C :=
      le_trans (Finset.sum_le_sum fun x _ => sq_max_neg_le198 (v x)) hv
    have habs := sum_mul_abs_le_of_sq198 s (fun x => max (-u x) 0)
      (fun x => max (-v x) 0) C hC hu' hv'
    exact le_trans (le_abs_self _) habs
  have hfP : (∑ x ∈ s, (max (f x) 0) ^ 2) ≤ C :=
    le_trans (Finset.sum_le_sum fun x _ => sq_max_le198 (f x)) hf
  have hgP : (∑ x ∈ s, (max (g x) 0) ^ 2) ≤ C :=
    le_trans (Finset.sum_le_sum fun x _ => sq_max_le198 (g x)) hg
  have hhP : (∑ x ∈ s, (max (h x) 0) ^ 2) ≤ C :=
    le_trans (Finset.sum_le_sum fun x _ => sq_max_le198 (h x)) hh
  have ht1 : (∑ x ∈ s, max (-f x) 0 * max (g x) 0 * max (h x) 0) ≤ C := by
    refine le_trans ?_ (hsqP g hgP h hhP)
    apply Finset.sum_le_sum
    intro x _
    calc max (-f x) 0 * max (g x) 0 * max (h x) 0
        = max (-f x) 0 * (max (g x) 0 * max (h x) 0) := by ring
      _ ≤ 1 * (max (g x) 0 * max (h x) 0) :=
          mul_le_mul_of_nonneg_right (hNle1 x).1
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = max (g x) 0 * max (h x) 0 := one_mul _
  have ht2 : (∑ x ∈ s, max (f x) 0 * max (-g x) 0 * max (h x) 0) ≤ C := by
    refine le_trans ?_ (hsqP f hfP h hhP)
    apply Finset.sum_le_sum
    intro x _
    calc max (f x) 0 * max (-g x) 0 * max (h x) 0
        = max (-g x) 0 * (max (f x) 0 * max (h x) 0) := by ring
      _ ≤ 1 * (max (f x) 0 * max (h x) 0) :=
          mul_le_mul_of_nonneg_right (hNle1 x).2.1
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = max (f x) 0 * max (h x) 0 := one_mul _
  have ht3 : (∑ x ∈ s, max (f x) 0 * max (g x) 0 * max (-h x) 0) ≤ C := by
    refine le_trans ?_ (hsqP f hfP g hgP)
    apply Finset.sum_le_sum
    intro x _
    calc max (f x) 0 * max (g x) 0 * max (-h x) 0
        = max (-h x) 0 * (max (f x) 0 * max (g x) 0) := by ring
      _ ≤ 1 * (max (f x) 0 * max (g x) 0) :=
          mul_le_mul_of_nonneg_right (hNle1 x).2.2
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = max (f x) 0 * max (g x) 0 := one_mul _
  have ht4 : (∑ x ∈ s, max (-f x) 0 * max (-g x) 0 * max (-h x) 0) ≤ C := by
    refine le_trans ?_ (hsqN f hf g hg)
    apply Finset.sum_le_sum
    intro x _
    calc max (-f x) 0 * max (-g x) 0 * max (-h x) 0
        = max (-h x) 0 * (max (-f x) 0 * max (-g x) 0) := by ring
      _ ≤ 1 * (max (-f x) 0 * max (-g x) 0) :=
          mul_le_mul_of_nonneg_right (hNle1 x).2.2
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = max (-f x) 0 * max (-g x) 0 := one_mul _
  have hsumpt : (∑ x ∈ s, -(max (-f x) 0 * max (g x) 0 * max (h x) 0 +
        max (f x) 0 * max (-g x) 0 * max (h x) 0 +
        max (f x) 0 * max (g x) 0 * max (-h x) 0 +
        max (-f x) 0 * max (-g x) 0 * max (-h x) 0)) ≤
      ∑ x ∈ s, f x * g x * h x :=
    Finset.sum_le_sum fun x _ => hpoint x
  have hsplit : (∑ x ∈ s, -(max (-f x) 0 * max (g x) 0 * max (h x) 0 +
        max (f x) 0 * max (-g x) 0 * max (h x) 0 +
        max (f x) 0 * max (g x) 0 * max (-h x) 0 +
        max (-f x) 0 * max (-g x) 0 * max (-h x) 0)) =
      -((∑ x ∈ s, max (-f x) 0 * max (g x) 0 * max (h x) 0) +
        (∑ x ∈ s, max (f x) 0 * max (-g x) 0 * max (h x) 0) +
        (∑ x ∈ s, max (f x) 0 * max (g x) 0 * max (-h x) 0) +
        (∑ x ∈ s, max (-f x) 0 * max (-g x) 0 * max (-h x) 0)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

/-- **Triple star bound at the last vertex:** `E_x[b_pb_qb_r] ≥ -4σ`. -/
theorem star_triple_ge198 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} (hXne : ∀ i, (X i).Nonempty)
    (p q r : Fin k) :
    -4 * sigmaAudit163 X Ã ≤
      (∑ x ∈ X (Fin.last k), bDev198 X Ã p x * bDev198 X Ã q x * bDev198 X Ã r x) /
        ((X (Fin.last k)).card : ℝ) := by
  have hcardpos : (0 : ℝ) < ((X (Fin.last k)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (hXne _)
  rw [le_div_iff₀ hcardpos]
  have hCnn : (0 : ℝ) ≤ sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ) :=
    mul_nonneg (sigmaAudit163_nonneg X Ã) (Nat.cast_nonneg _)
  have h := triple_ge_of_sq198 (X (Fin.last k))
    (fun x => bDev198 X Ã p x) (fun x => bDev198 X Ã q x) (fun x => bDev198 X Ã r x)
    (sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ)) hCnn
    (sum_bDev198_sq_le_card198 hXne p)
    (sum_bDev198_sq_le_card198 hXne q)
    (sum_bDev198_sq_le_card198 hXne r)
    (fun x => bDev198_ge_neg_one198 hXne p x)
    (fun x => bDev198_ge_neg_one198 hXne q x)
    (fun x => bDev198_ge_neg_one198 hXne r x)
  have heq : (-4 : ℝ) * sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ) =
      -4 * (sigmaAudit163 X Ã * ((X (Fin.last k)).card : ℝ)) := by ring
  linarith

/-! ## §198.5. The four-fold star monomial is not controlled by pairwise data

The functions below on `Fin 513` (uniform) satisfy `bᵢ ≥ -1`, mean `0`,
`E bᵢ² ≤ 1/8` and pairwise `|E bᵢbⱼ| ≤ 1/8`, but
`E[b₀b₁b₂b₃] ≤ -3/4 < -4·(1/8)`.  Hence no bound of the shape
`E∏_{j∈S} b_j ≥ -C·σ` for `|S| = 4` follows from the pairwise/L²/one-sided
hypotheses alone; the additive/`K163`-operator structure (or `MonoBudget198`)
must be used.  This is an obstruction to the pairwise method, **not** a
counterexample to `SmallSigmaLastStep185` (these `bᵢ` are not asserted to
arise as column deviations of a family with `sigmaAudit163 ≤ 1/8`). -/

theorem sum_fin513_ite198 (a c : ℝ) :
    (∑ x : Fin 513, if x = 0 then a else c) = a + 512 * c := by
  calc (∑ x : Fin 513, if x = 0 then a else c)
      = (if (0 : Fin 513) = 0 then a else c) +
          ∑ x ∈ Finset.univ.erase (0 : Fin 513), (if x = 0 then a else c) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
    _ = a + ∑ _x ∈ Finset.univ.erase (0 : Fin 513), c := by
        rw [if_pos rfl]
        have hsum : (∑ x ∈ Finset.univ.erase (0 : Fin 513),
              if x = 0 then a else c) =
            ∑ _x ∈ Finset.univ.erase (0 : Fin 513), c :=
          Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
        rw [hsum]
    _ = a + 512 * c := by
        simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 513))]

/-- The obstruction functions: `b₀` is `-1` at `0` and `1/512` elsewhere;
`b₁,b₂,b₃` are `8` at `0` and `-1/64` elsewhere. -/
noncomputable def bStar4_198 (i : Fin 4) (x : Fin 513) : ℝ :=
  if i = 0 then (if x = 0 then -1 else 1 / 512)
  else (if x = 0 then 8 else -1 / 64)

theorem bStar4_zero198 (x : Fin 513) :
    bStar4_198 0 x = if x = 0 then (-1 : ℝ) else 1 / 512 := by
  unfold bStar4_198
  simp

theorem bStar4_ne198 {i : Fin 4} (hi : i ≠ 0) (x : Fin 513) :
    bStar4_198 i x = if x = 0 then (8 : ℝ) else -1 / 64 := by
  unfold bStar4_198
  simp [hi]

theorem star4_obstruction198 :
    ∃ b : Fin 4 → Fin 513 → ℝ,
      (∀ i x, -1 ≤ b i x) ∧
      (∀ i, (∑ x, b i x) / 513 = 0) ∧
      (∀ i, (∑ x, (b i x) ^ 2) / 513 ≤ 1 / 8) ∧
      (∀ i j, |(∑ x, b i x * b j x) / 513| ≤ 1 / 8) ∧
      ((∑ x, ∏ i, b i x) / 513 ≤ -3 / 4) := by
  have hsum_ite : ∀ (A C : ℝ) (f : Fin 513 → ℝ),
      (∀ x, f x = if x = 0 then A else C) →
      (∑ x, f x) = A + 512 * C := by
    intro A C f hf
    rw [Finset.sum_congr rfl (fun x _ => hf x)]
    exact sum_fin513_ite198 A C
  refine ⟨bStar4_198, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    by_cases hi : i = 0
    · subst hi
      rw [bStar4_zero198]
      split_ifs <;> norm_num
    · rw [bStar4_ne198 hi]
      split_ifs <;> norm_num
  · intro i
    by_cases hi : i = 0
    · subst hi
      rw [hsum_ite (-1) (1 / 512) _ (fun x => bStar4_zero198 x)]
      norm_num
    · rw [hsum_ite 8 (-1 / 64) _ (fun x => bStar4_ne198 hi x)]
      norm_num
  · intro i
    by_cases hi : i = 0
    · subst hi
      have hpt : ∀ x : Fin 513, (bStar4_198 0 x) ^ 2 =
          if x = 0 then (1 : ℝ) else (1 / 512) ^ 2 := by
        intro x
        rw [bStar4_zero198]
        split_ifs <;> norm_num
      rw [hsum_ite 1 ((1 / 512) ^ 2) _ hpt]
      norm_num
    · have hpt : ∀ x : Fin 513, (bStar4_198 i x) ^ 2 =
          if x = 0 then (64 : ℝ) else (-1 / 64) ^ 2 := by
        intro x
        rw [bStar4_ne198 hi]
        split_ifs <;> norm_num
      rw [hsum_ite 64 ((-1 / 64) ^ 2) _ hpt]
      norm_num
  · intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi
      subst hj
      have hpt : ∀ x : Fin 513, bStar4_198 0 x * bStar4_198 0 x =
          if x = 0 then (1 : ℝ) else (1 / 512) ^ 2 := by
        intro x
        rw [bStar4_zero198]
        split_ifs <;> norm_num
      rw [hsum_ite 1 ((1 / 512) ^ 2) _ hpt]
      norm_num
    · subst hi
      have hpt : ∀ x : Fin 513, bStar4_198 0 x * bStar4_198 j x =
          if x = 0 then (-8 : ℝ) else -1 / 32768 := by
        intro x
        rw [bStar4_zero198, bStar4_ne198 hj]
        split_ifs <;> norm_num
      rw [hsum_ite (-8) (-1 / 32768) _ hpt]
      norm_num
    · subst hj
      have hpt : ∀ x : Fin 513, bStar4_198 i x * bStar4_198 0 x =
          if x = 0 then (-8 : ℝ) else -1 / 32768 := by
        intro x
        rw [bStar4_ne198 hi, bStar4_zero198]
        split_ifs <;> norm_num
      rw [hsum_ite (-8) (-1 / 32768) _ hpt]
      norm_num
    · have hpt : ∀ x : Fin 513, bStar4_198 i x * bStar4_198 j x =
          if x = 0 then (64 : ℝ) else (-1 / 64) ^ 2 := by
        intro x
        rw [bStar4_ne198 hi, bStar4_ne198 hj]
        split_ifs <;> norm_num
      rw [hsum_ite 64 ((-1 / 64) ^ 2) _ hpt]
      norm_num
  · have hpt : ∀ x : Fin 513, (∏ i, bStar4_198 i x) =
        if x = 0 then (-512 : ℝ) else (1 / 512) * (-1 / 64) ^ 3 := by
      intro x
      rw [Fin.prod_univ_four, bStar4_zero198,
        bStar4_ne198 (show (1 : Fin 4) ≠ 0 by decide),
        bStar4_ne198 (show (2 : Fin 4) ≠ 0 by decide),
        bStar4_ne198 (show (3 : Fin 4) ≠ 0 by decide)]
      split_ifs <;> norm_num
    rw [hsum_ite (-512) ((1 / 512) * (-1 / 64) ^ 3) _ hpt]
    norm_num

end Sub198BonferroniSigma

end Erdos787Analytic

