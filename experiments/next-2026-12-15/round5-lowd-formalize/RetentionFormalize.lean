import Erdos787Analytic.Sub572W2W3
import Erdos787Analytic.Sub570ChangGeneral
import Erdos787Analytic.RelativeMeasure

/-!
# Low-D retention (Round 5 R5-E): abstract implication, domination, Chang interface

Paper source: `track4-lowD-close/LOWD-CLOSE.md` Theorem R ( §5 ), built on
`phase4-fourier/FOURIER.md` §§1--5.  Canonical inputs used as stated:

* `Erdos787Analytic.W2W3Formalize` (Sub572): `capacityW`, `psiAt`,
  `tripleFinset`, `sum_psiAt_tripleFinset_eq_capacityW`, `psiAt_nonneg`,
  `psiAt_eq_zero_of_not_mem`, `w3_certificate`.
* `Erdos787Analytic` (Sub570): general-measure Chang
  `card_mul_sq_le_two_mul_log_measure_general`.
* `Erdos787Analytic` (RelativeMeasure):
  `exists_maximal_isDissociatedModulo`, `exists_rep_modulo_of_maximal`,
  `IsDissociatedModulo`;  `DissociatedSet` from `ChangDissociated`.

Stage 1 (`capacityW_ge_of_recurrence_osc` and corollaries) is the abstract
retention implication: the per-box recurrence, the box-cover property and
the oscillation hypothesis `(OSC)` are explicit named hypotheses (interface),
while `ψ` and `W(F_t)` are the actual Sub572 objects.  Stage 2 proves the
abstract domination/branch counting lemma and a concrete `ZMod` midpoint
fragment; the `η`-branch construction itself is isolated in the hypotheses
of `one_step_recurrence_of_branch_data` (see `FORMALIZE-RETENTION.md`).
Stage 3 proves the `{-1,0,1}`-spanning maximal dissociated set and its
Chang dimension bound (`exists_dissociated_span_and_chang_bound`,
`card_le_128_mul_of_chang`); no hypothesis is hidden there.
No `sorry`/`admit` anywhere.
-/

namespace Erdos787Analytic.RetentionFormalize

open Finset
open Erdos787Analytic.W2W3Formalize

/-! ## Stage 1: boxes, counts, recurrence unrolling -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : Type*}

/-- Points of layer `i` lying in box `q`.  Boxes are given by Boolean
indicators `Q q x` (the finite-model form of `x ∈ Q`); this avoids any
decidability friction for `Set`-valued boxes in `ℤ`. -/
def boxFinset (F : ℕ → Finset G) (Q : ι → G → Bool) (i : ℕ) (q : ι) : Finset G :=
  (F i).filter (fun x => Q q x)

omit [AddCommGroup G] [DecidableEq G] in
theorem mem_boxFinset {F : ℕ → Finset G} {Q : ι → G → Bool} {i : ℕ} {q : ι} {x : G} :
    x ∈ boxFinset F Q i q ↔ x ∈ F i ∧ Q q x = true := by
  simp [boxFinset]

/-- `n_i(Q) = |F_i ∩ Q|`. -/
def boxCard (F : ℕ → Finset G) (Q : ι → G → Bool) (i : ℕ) (q : ι) : ℕ :=
  (boxFinset F Q i q).card

omit [AddCommGroup G] [DecidableEq G] in
theorem boxCard_eq_zero_of_bad {F : ℕ → Finset G} {Q : ι → G → Bool} {t : ℕ} {q : ι}
    (hbad : ¬ ∃ y ∈ F t, Q q y = true) : boxCard F Q t q = 0 := by
  unfold boxCard boxFinset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hxQ
  exact hbad ⟨x, hx, hxQ⟩

/-- Exact backward loss `S_t = Σ_{k=1}^t B^k`, defined recursively by
`S_0 = 0`, `S_{m+1} = B + B·S_m` (the recursion used by unrolling). -/
def lossSum (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => B + B * lossSum B m

theorem lossSum_zero (B : ℕ) : lossSum B 0 = 0 := rfl

theorem lossSum_succ (B m : ℕ) : lossSum B (m + 1) = B + B * lossSum B m := rfl

theorem lossSum_eq_sum_range (B m : ℕ) :
    lossSum B m = ∑ k ∈ Finset.range m, B ^ (k + 1) := by
  induction m with
  | zero => simp [lossSum_zero]
  | succ m ih =>
      rw [lossSum_succ, ih, Finset.sum_range_succ', Finset.mul_sum]
      have hterm : (∑ k ∈ Finset.range m, B * B ^ (k + 1)) =
          ∑ k ∈ Finset.range m, B ^ (k + 1 + 1) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ' B (k + 1)]
      rw [hterm]
      simp [add_comm]

theorem lossSum_le_mul_pow {B m : ℕ} (hB : 1 ≤ B) : lossSum B m ≤ m * B ^ m := by
  rw [lossSum_eq_sum_range]
  calc (∑ k ∈ Finset.range m, B ^ (k + 1)) ≤ ∑ _k ∈ Finset.range m, B ^ m := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        exact Nat.pow_le_pow_right hB (by omega)
    _ = m * B ^ m := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

omit [AddCommGroup G] [DecidableEq G] in
/-- Unrolling the one-step recurrence `n_i ≤ B(1 + n_{i+1})` for `m` steps:
`n_i ≤ B^m · n_{i+m} + S_m`.  Pure induction, proved here. -/
theorem boxCard_unroll {B : ℕ} {F : ℕ → Finset G} {Q : ι → G → Bool} {q : ι} :
    ∀ (m i : ℕ),
      (∀ k, k < m → boxCard F Q (i + k) q ≤ B * (1 + boxCard F Q (i + k + 1) q)) →
      boxCard F Q i q ≤ B ^ m * boxCard F Q (i + m) q + lossSum B m := by
  intro m
  induction m with
  | zero =>
      intro i _
      simp [lossSum_zero]
  | succ m ih =>
      intro i hrec
      have h0 : boxCard F Q i q ≤ B * (1 + boxCard F Q (i + 1) q) := by
        have h := hrec 0 (by omega)
        simpa using h
      have ih' : boxCard F Q (i + 1) q ≤
          B ^ m * boxCard F Q (i + 1 + m) q + lossSum B m := by
        apply ih
        intro k hk
        have h := hrec (k + 1) (by omega)
        have e1 : i + (k + 1) = i + 1 + k := by ring
        rw [e1] at h
        exact h
      have e3 : i + 1 + m = i + (m + 1) := by ring
      calc boxCard F Q i q ≤ B * (1 + boxCard F Q (i + 1) q) := h0
        _ ≤ B * (1 + (B ^ m * boxCard F Q (i + 1 + m) q + lossSum B m)) :=
            Nat.mul_le_mul_left B (Nat.add_le_add_left ih' 1)
        _ = B ^ (m + 1) * boxCard F Q (i + (m + 1)) q + lossSum B (m + 1) := by
            rw [e3, lossSum_succ, pow_succ]
            ring

omit [AddCommGroup G] [DecidableEq G] in
/-- A bad (terminally empty) box loses at most `S_t` points of `F_0`. -/
theorem boxCard_zero_le_lossSum_of_bad {B : ℕ} {F : ℕ → Finset G} {Q : ι → G → Bool}
    {q : ι} {t : ℕ}
    (hrec : ∀ i, i < t → boxCard F Q i q ≤ B * (1 + boxCard F Q (i + 1) q))
    (hbad : boxCard F Q t q = 0) :
    boxCard F Q 0 q ≤ lossSum B t := by
  have h := boxCard_unroll (B := B) (F := F) (Q := Q) (q := q) t 0 (by
    intro k hk
    simpa using hrec k hk)
  simpa [hbad] using h

/-! ## Stage 1: the abstract retention implication -/

omit [AddCommGroup G] in
/-- Generic sum bound used for `ψ`: if `ψ ≥ 0` and `ψ` vanishes off `T`,
then any finset sum of `ψ` is at most the `T`-sum. -/
theorem sum_le_sum_of_nonneg_vanish_outside {ψ : G → ℝ} {T : Finset G}
    (hψnn : ∀ x, 0 ≤ ψ x) (hψ0 : ∀ x, x ∉ T → ψ x = 0) (S : Finset G) :
    (∑ x ∈ S, ψ x) ≤ ∑ x ∈ T, ψ x := by
  calc (∑ x ∈ S, ψ x) = ∑ x ∈ S ∩ T, ψ x := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro x hxS hxI
        apply hψ0
        intro hxT
        exact hxI (Finset.mem_inter.mpr ⟨hxS, hxT⟩)
    _ ≤ ∑ x ∈ T, ψ x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun x _ _ => hψnn x)

/-- **Stage 1 main theorem (abstract retention, LOWD-CLOSE Theorem R core).**
Given layers `F_0,…,F_t`, a box system `𝒬` covering `F_0`, the per-box
recurrence with `B₀ = 2^d·A` (hypothesis `hrec`), a minimizer `p` of the
energy on `F_t` (so `ψ = psiAt p` and `W = capacityW (F t)` are the Sub572
objects), and the oscillation hypothesis `hosc` (on good boxes, `ψ ≥ c₀`
on `F_0`-points; the paper produces `c₀ = 5/8`), then

`c₀ · (N − |𝒬_bad|·S_t)_+ ≤ W(F_t)`,  `S_t = lossSum (2^d·A) t`.

The `(·)_+` is `max · 0`.  Hypotheses `hcover`, `hrec`, `hosc` are the
exact interface left by the paper proof (see `FORMALIZE-RETENTION.md`). -/
theorem capacityW_ge_of_recurrence_osc {F : ℕ → Finset G} {Q : ι → G → Bool}
    {𝒬 : Finset ι} {t d A : ℕ} {c0 : ℝ} {p : ↥(F t) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥(F t) → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy (F t) p ≤ energy (F t) q)
    (hc0 : 0 ≤ c0)
    (hcover : ∀ x ∈ F 0, ∃ q ∈ 𝒬, Q q x = true)
    (hrec : ∀ i, i < t → ∀ q ∈ 𝒬,
      boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q))
    (hosc : ∀ q ∈ 𝒬, (∃ y ∈ F t, Q q y = true) → ∀ x ∈ F 0, Q q x = true →
      c0 ≤ psiAt p x) :
    c0 * max (((F 0).card : ℝ)
        - ((𝒬.filter (fun q => ¬ ∃ y ∈ F t, Q q y = true)).card : ℝ)
          * (lossSum (2 ^ d * A) t : ℝ)) 0
      ≤ capacityW (F t) := by
  classical
  set BadQ : Finset ι := 𝒬.filter (fun q => ¬ ∃ y ∈ F t, Q q y = true) with hBadQ
  set GoodPts : Finset G := (F 0).filter (fun x => ∃ q ∈ 𝒬,
    (∃ y ∈ F t, Q q y = true) ∧ Q q x = true) with hGoodPts
  set BadPts : Finset G := (F 0).filter (fun x => ∃ q ∈ BadQ, Q q x = true) with hBadPts
  -- covering split of `F 0`
  have hcoverPts : ∀ x ∈ F 0, x ∈ GoodPts ∨ x ∈ BadPts := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := hcover x hx
    rw [hGoodPts, hBadPts]
    by_cases hg : ∃ y ∈ F t, Q q y = true
    · left
      rw [Finset.mem_filter]
      exact ⟨hx, q, hq, hg, hxq⟩
    · right
      rw [Finset.mem_filter]
      refine ⟨hx, q, ?_, hxq⟩
      rw [hBadQ, Finset.mem_filter]
      exact ⟨hq, hg⟩
  have hcard_le : (F 0).card ≤ GoodPts.card + BadPts.card := by
    have hsub : F 0 ⊆ GoodPts ∪ BadPts := by
      intro x hx
      rw [Finset.mem_union]
      exact hcoverPts x hx
    calc (F 0).card ≤ (GoodPts ∪ BadPts).card := Finset.card_le_card hsub
      _ ≤ GoodPts.card + BadPts.card := Finset.card_union_le _ _
  -- bad points are counted by the sum over bad boxes
  have hBadEq : BadPts = BadQ.biUnion (fun q => boxFinset F Q 0 q) := by
    ext x
    constructor
    · intro hx
      rw [hBadPts, Finset.mem_filter] at hx
      obtain ⟨hxF, q, hq, hxq⟩ := hx
      rw [Finset.mem_biUnion]
      exact ⟨q, hq, mem_boxFinset.mpr ⟨hxF, hxq⟩⟩
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      rw [mem_boxFinset] at hxq
      rw [hBadPts, Finset.mem_filter]
      exact ⟨hxq.1, q, hq, hxq.2⟩
  have hBadCard : BadPts.card ≤ BadQ.card * lossSum (2 ^ d * A) t := by
    calc BadPts.card = (BadQ.biUnion (fun q => boxFinset F Q 0 q)).card := by
          rw [hBadEq]
      _ ≤ ∑ q ∈ BadQ, boxCard F Q 0 q := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ BadQ, lossSum (2 ^ d * A) t := by
          apply Finset.sum_le_sum
          intro q hq
          rw [hBadQ, Finset.mem_filter] at hq
          apply boxCard_zero_le_lossSum_of_bad (t := t)
          · intro i hi
            exact hrec i hi q hq.1
          · exact boxCard_eq_zero_of_bad hq.2
      _ = BadQ.card * lossSum (2 ^ d * A) t := by
          rw [Finset.sum_const, smul_eq_mul]
  -- `ψ` mass on good points: below by `hosc`, above by the ambient `W`
  have hW : (∑ x ∈ tripleFinset (F t), psiAt p x) = capacityW (F t) :=
    sum_psiAt_tripleFinset_eq_capacityW hp0 hp1 hmin
  have hsum_le_W : (∑ x ∈ GoodPts, psiAt p x) ≤ capacityW (F t) := by
    rw [← hW]
    exact sum_le_sum_of_nonneg_vanish_outside (fun x => psiAt_nonneg hp0 x)
      (fun x hx => psiAt_eq_zero_of_not_mem hx) GoodPts
  have hsum_ge : c0 * (GoodPts.card : ℝ) ≤ ∑ x ∈ GoodPts, psiAt p x := by
    have hterm : ∀ x ∈ GoodPts, c0 ≤ psiAt p x := by
      intro x hx
      rw [hGoodPts, Finset.mem_filter] at hx
      obtain ⟨hxF, q, hq, hg, hxq⟩ := hx
      exact hosc q hq hg x hxF hxq
    calc c0 * (GoodPts.card : ℝ) = ∑ _x ∈ GoodPts, c0 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ GoodPts, psiAt p x := Finset.sum_le_sum hterm
  have hWnn : (0 : ℝ) ≤ capacityW (F t) := by
    rw [← hW]
    exact Finset.sum_nonneg fun x _ => psiAt_nonneg hp0 x
  have hGoodReal : ((F 0).card : ℝ)
        - (BadQ.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ) ≤ (GoodPts.card : ℝ) := by
    have h1 : ((F 0).card : ℝ) ≤ (GoodPts.card : ℝ) + (BadPts.card : ℝ) := by
      exact_mod_cast hcard_le
    have h2 : (BadPts.card : ℝ) ≤ (BadQ.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ) := by
      exact_mod_cast hBadCard
    linarith
  by_cases hnn : (0 : ℝ) ≤ ((F 0).card : ℝ)
        - (BadQ.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ)
  · rw [max_eq_left hnn]
    calc c0 * (((F 0).card : ℝ)
          - (BadQ.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ))
        ≤ c0 * (GoodPts.card : ℝ) :=
          mul_le_mul_of_nonneg_left hGoodReal hc0
      _ ≤ ∑ x ∈ GoodPts, psiAt p x := hsum_ge
      _ ≤ capacityW (F t) := hsum_le_W
  · rw [max_eq_right (le_of_not_ge hnn), mul_zero]
    exact hWnn

/-- Total-box form: `|𝒬_bad| ≤ |𝒬|` replaces the bad-box count. -/
theorem capacityW_ge_of_recurrence_osc_total {F : ℕ → Finset G} {Q : ι → G → Bool}
    {𝒬 : Finset ι} {t d A : ℕ} {c0 : ℝ} {p : ↥(F t) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥(F t) → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy (F t) p ≤ energy (F t) q)
    (hc0 : 0 ≤ c0)
    (hcover : ∀ x ∈ F 0, ∃ q ∈ 𝒬, Q q x = true)
    (hrec : ∀ i, i < t → ∀ q ∈ 𝒬,
      boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q))
    (hosc : ∀ q ∈ 𝒬, (∃ y ∈ F t, Q q y = true) → ∀ x ∈ F 0, Q q x = true →
      c0 ≤ psiAt p x) :
    c0 * max (((F 0).card : ℝ)
        - (𝒬.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ)) 0
      ≤ capacityW (F t) := by
  have hmain := capacityW_ge_of_recurrence_osc hp0 hp1 hmin hc0 hcover hrec hosc
  have hcardle : ((𝒬.filter (fun q => ¬ ∃ y ∈ F t, Q q y = true)).card : ℝ)
      ≤ (𝒬.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le 𝒬 _
  have hlossnn : (0 : ℝ) ≤ (lossSum (2 ^ d * A) t : ℝ) := by positivity
  have hmono : ((F 0).card : ℝ)
        - (𝒬.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ)
      ≤ ((F 0).card : ℝ)
        - ((𝒬.filter (fun q => ¬ ∃ y ∈ F t, Q q y = true)).card : ℝ)
          * (lossSum (2 ^ d * A) t : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hcardle hlossnn
    linarith
  calc c0 * max (((F 0).card : ℝ) - (𝒬.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ)) 0
      ≤ c0 * max (((F 0).card : ℝ)
          - ((𝒬.filter (fun q => ¬ ∃ y ∈ F t, Q q y = true)).card : ℝ)
            * (lossSum (2 ^ d * A) t : ℝ)) 0 :=
        mul_le_mul_of_nonneg_left (max_le_max hmono le_rfl) hc0
    _ ≤ capacityW (F t) := hmain

/-- **Retention `5N/16` form (Theorem R under `(★)`).**  With `c₀ = 5/8`
and the explicit loss condition `Λ = |𝒬|·S_t ≤ N/2` (the numeric form of
LOWD-CLOSE `(★)`), `W(F_t) ≥ 5N/16`. -/
theorem five_mul_card_div_sixteen_le_capacityW_of_osc {F : ℕ → Finset G} {Q : ι → G → Bool}
    {𝒬 : Finset ι} {t d A : ℕ} {p : ↥(F t) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥(F t) → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy (F t) p ≤ energy (F t) q)
    (hcover : ∀ x ∈ F 0, ∃ q ∈ 𝒬, Q q x = true)
    (hrec : ∀ i, i < t → ∀ q ∈ 𝒬,
      boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q))
    (hosc : ∀ q ∈ 𝒬, (∃ y ∈ F t, Q q y = true) → ∀ x ∈ F 0, Q q x = true →
      (5 : ℝ) / 8 ≤ psiAt p x)
    (hloss : (𝒬.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ) ≤ ((F 0).card : ℝ) / 2) :
    5 * ((F 0).card : ℝ) / 16 ≤ capacityW (F t) := by
  have hmain := capacityW_ge_of_recurrence_osc_total hp0 hp1 hmin
    (by norm_num) hcover hrec hosc
  have hnn : (0 : ℝ) ≤ ((F 0).card : ℝ)
      - (𝒬.card : ℝ) * (lossSum (2 ^ d * A) t : ℝ) := by
    have hcardnn : (0 : ℝ) ≤ ((F 0).card : ℝ) := by positivity
    linarith
  rw [max_eq_left hnn] at hmain
  linarith

/-- Oscillation-error form of Stage 1: if within each good box every
`F_0`-point has `ψ` at least `ψ(y) - err` for every `F_t`-point `y` of the
box, then `ψ ≥ 1 - err` there, using `1 ≤ ψ` on `F_t`
(`one_le_psiAt_of_minimizer`, Sub572 W3).  The paper's Fourier estimate
supplies `err = 3/8`, i.e. `c₀ = 5/8`. -/
theorem capacityW_ge_of_oscillation_err {F : ℕ → Finset G} {Q : ι → G → Bool}
    {𝒬 : Finset ι} {t d A : ℕ} {err : ℝ} {p : ↥(F t) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥(F t) → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy (F t) p ≤ energy (F t) q)
    (herr : err ≤ 1)
    (hcover : ∀ x ∈ F 0, ∃ q ∈ 𝒬, Q q x = true)
    (hrec : ∀ i, i < t → ∀ q ∈ 𝒬,
      boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q))
    (hoscerr : ∀ q ∈ 𝒬, (∃ y ∈ F t, Q q y = true) → ∀ x ∈ F 0, Q q x = true →
      ∀ y ∈ F t, Q q y = true → psiAt p y - err ≤ psiAt p x) :
    (1 - err) * max (((F 0).card : ℝ)
        - ((𝒬.filter (fun q => ¬ ∃ y ∈ F t, Q q y = true)).card : ℝ)
          * (lossSum (2 ^ d * A) t : ℝ)) 0
      ≤ capacityW (F t) := by
  apply capacityW_ge_of_recurrence_osc hp0 hp1 hmin (by linarith) hcover hrec
  intro q hqQ hg x hxF hxQ
  obtain ⟨y, hyF, hyQ⟩ := hg
  have h1 : (1 : ℝ) ≤ psiAt p y := one_le_psiAt_of_minimizer hp0 hp1 hmin ⟨y, hyF⟩
  have h2 := hoscerr q hqQ ⟨y, hyF, hyQ⟩ x hxF hxQ y hyF hyQ
  linarith

/-- **Logarithmic `(★)` form of retention `5N/16`** (LOWD-CLOSE.md §5.4).
If `|𝒬| = L^d`, `A, L, t ≥ 1`, and
`d·log L + log t + t·(d·log 2 + log A) ≤ log(N/2)`
(the displayed `(★)`), then the numeric loss `Λ = L^d·S_t ≤ N/2` and
`W(F_t) ≥ 5N/16`, assuming the Stage-1 interface hypotheses with
`c₀ = 5/8`.  The estimate `S_t ≤ t·(2^d A)^t` is `lossSum_le_mul_pow`. -/
theorem five_mul_card_div_sixteen_le_capacityW_of_log_star {F : ℕ → Finset G}
    {Q : ι → G → Bool} {𝒬 : Finset ι} {t d A L : ℕ} {p : ↥(F t) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥(F t) → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy (F t) p ≤ energy (F t) q)
    (hcover : ∀ x ∈ F 0, ∃ q ∈ 𝒬, Q q x = true)
    (hrec : ∀ i, i < t → ∀ q ∈ 𝒬,
      boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q))
    (hosc : ∀ q ∈ 𝒬, (∃ y ∈ F t, Q q y = true) → ∀ x ∈ F 0, Q q x = true →
      (5 : ℝ) / 8 ≤ psiAt p x)
    (hcardQ : 𝒬.card = L ^ d) (hA : 1 ≤ A) (hL : 1 ≤ L) (ht : 1 ≤ t)
    (hNpos : (0 : ℝ) < ((F 0).card : ℝ))
    (hstar : (d : ℝ) * Real.log (L : ℝ) + Real.log (t : ℝ)
        + (t : ℝ) * ((d : ℝ) * Real.log 2 + Real.log (A : ℝ))
      ≤ Real.log (((F 0).card : ℝ) / 2)) :
    5 * ((F 0).card : ℝ) / 16 ≤ capacityW (F t) := by
  set B : ℕ := 2 ^ d * A with hBdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    calc (1 : ℕ) = 1 * 1 := by simp
      _ ≤ 2 ^ d * A := Nat.mul_le_mul (Nat.one_le_pow d 2 (by norm_num)) hA
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hlosspos : 0 < lossSum B t := by
    rw [hs, lossSum_succ]
    omega
  have hΛpos : (0 : ℝ) < (𝒬.card : ℝ) * (lossSum B t : ℝ) := by
    apply mul_pos
    · rw [hcardQ]
      exact_mod_cast pow_pos (by omega : 0 < L) d
    · exact_mod_cast hlosspos
  have hΛleE : (𝒬.card : ℝ) * (lossSum B t : ℝ)
      ≤ (L : ℝ) ^ d * ((t : ℝ) * (((2 : ℝ) ^ d * (A : ℝ)) ^ t)) := by
    have hnat : 𝒬.card * lossSum B t ≤ L ^ d * (t * B ^ t) := by
      rw [hcardQ]
      exact Nat.mul_le_mul_left _ (lossSum_le_mul_pow hB1)
    have hcast : ((𝒬.card * lossSum B t : ℕ) : ℝ)
        ≤ ((L ^ d * (t * B ^ t) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [hBdef] at hcast
    push_cast at hcast
    convert hcast using 2
  have hlogE : Real.log ((L : ℝ) ^ d * ((t : ℝ) * (((2 : ℝ) ^ d * (A : ℝ)) ^ t)))
      = (d : ℝ) * Real.log (L : ℝ) + Real.log (t : ℝ)
        + (t : ℝ) * ((d : ℝ) * Real.log 2 + Real.log (A : ℝ)) := by
    have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have htne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have hAne : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
    rw [Real.log_mul (pow_ne_zero d hLne)
      (mul_ne_zero htne (pow_ne_zero t (mul_ne_zero (pow_ne_zero d (by norm_num)) hAne))),
      Real.log_pow, Real.log_mul htne
        (pow_ne_zero t (mul_ne_zero (pow_ne_zero d (by norm_num)) hAne)),
      Real.log_pow,
      Real.log_mul (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)) hAne, Real.log_pow]
    ring
  have hlogΛle : Real.log ((𝒬.card : ℝ) * (lossSum B t : ℝ))
      ≤ Real.log (((F 0).card : ℝ) / 2) := by
    calc Real.log ((𝒬.card : ℝ) * (lossSum B t : ℝ))
        ≤ Real.log ((L : ℝ) ^ d * ((t : ℝ) * (((2 : ℝ) ^ d * (A : ℝ)) ^ t))) :=
          Real.log_le_log hΛpos hΛleE
      _ = (d : ℝ) * Real.log (L : ℝ) + Real.log (t : ℝ)
          + (t : ℝ) * ((d : ℝ) * Real.log 2 + Real.log (A : ℝ)) := hlogE
      _ ≤ Real.log (((F 0).card : ℝ) / 2) := hstar
  have hΛle : (𝒬.card : ℝ) * (lossSum B t : ℝ) ≤ ((F 0).card : ℝ) / 2 :=
    (Real.log_le_log_iff hΛpos (by linarith)).mp hlogΛle
  exact five_mul_card_div_sixteen_le_capacityW_of_osc hp0 hp1 hmin hcover hrec hosc hΛle

/-! ## Stage 2: abstract domination and branch counting -/

/-- **Abstract domination lemma** (FOURIER.md §1(ii), counting core).
Let `m u x` be an abstract midpoint map, `x ↦ m u x` injective on `C` for
each `u ∈ U`, and every `x ∈ C` either in the maximal independent set `U`
(`|U| ≤ A`) or dominated by some `u ∈ U` with `m u x ∈ D` (the next layer
in the same box).  Then `|C| ≤ A·(1 + |D|)`.
No choice function is needed: the fibres `{x ∈ C | m u x ∈ D}` are counted
directly.  Proved here. -/
theorem card_le_of_domination {α : Type*} [DecidableEq α]
    {C D U : Finset α} {A : ℕ} {m : α → α → α}
    (hUsub : U ⊆ C) (hUcard : U.card ≤ A)
    (hinj : ∀ u ∈ U, ∀ x1 ∈ C, ∀ x2 ∈ C, m u x1 = m u x2 → x1 = x2)
    (hdom : ∀ x ∈ C, x ∈ U ∨ ∃ u ∈ U, m u x ∈ D) :
    C.card ≤ A * (1 + D.card) := by
  classical
  have hfiber : ∀ u ∈ U, (C.filter (fun x => m u x ∈ D)).card ≤ D.card := by
    intro u hu
    apply Finset.card_le_card_of_injOn (m u)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact Finset.mem_coe.mpr hx.2
    · intro x1 hx1 x2 hx2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
      exact hinj u hu x1 hx1.1 x2 hx2.1 heq
  have hsubUnion : C \ U ⊆ U.biUnion (fun u => C.filter (fun x => m u x ∈ D)) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases hdom x hx.1 with hxU | ⟨u, hu, hmu⟩
    · exact absurd hxU hx.2
    · rw [Finset.mem_biUnion]
      exact ⟨u, hu, Finset.mem_filter.mpr ⟨hx.1, hmu⟩⟩
  have hsdiff : (C \ U).card ≤ U.card * D.card := by
    calc (C \ U).card ≤ (U.biUnion (fun u => C.filter (fun x => m u x ∈ D))).card :=
          Finset.card_le_card hsubUnion
      _ ≤ ∑ u ∈ U, (C.filter (fun x => m u x ∈ D)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U, D.card := Finset.sum_le_sum hfiber
      _ = U.card * D.card := by rw [Finset.sum_const, smul_eq_mul]
  have hCeq : C.card = U.card + (C \ U).card := by
    rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hUsub).symm
  calc C.card = U.card + (C \ U).card := hCeq
    _ ≤ U.card + U.card * D.card := Nat.add_le_add_left hsdiff _
    _ = U.card * (1 + D.card) := by ring
    _ ≤ A * (1 + D.card) := Nat.mul_le_mul_right _ hUcard

/-- **Abstract branch-summed one-step recurrence** (FOURIER.md §1(iii)).
Given `2^d` branches covering `F_i ∩ Q`, each branch satisfying the
domination hypotheses of `card_le_of_domination` with the next-layer box
`F_{i+1} ∩ Q`, conclude `n_i(Q) ≤ 2^d·A·(1 + n_{i+1}(Q))`.
The branch hypotheses are exactly what the `η`-branch construction must
supply (see `FORMALIZE-RETENTION.md` §3 for the remaining goals). -/
theorem one_step_recurrence_of_branch_data {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C Dnext : Finset α} {E : Finset β} {branch : β → Finset α}
    {A d : ℕ} {m : α → α → α}
    (hEcard : E.card = 2 ^ d)
    (hcover : C ⊆ E.biUnion branch)
    (hbranch : ∀ ε ∈ E, ∃ U : Finset α, U ⊆ branch ε ∧ U.card ≤ A ∧
      (∀ u ∈ U, ∀ x1 ∈ branch ε, ∀ x2 ∈ branch ε, m u x1 = m u x2 → x1 = x2) ∧
      (∀ x ∈ branch ε, x ∈ U ∨ ∃ u ∈ U, m u x ∈ Dnext)) :
    C.card ≤ 2 ^ d * A * (1 + Dnext.card) := by
  classical
  have hper : ∀ ε ∈ E, (branch ε).card ≤ A * (1 + Dnext.card) := by
    intro ε hε
    obtain ⟨U, hUsub, hUcard, hinj, hdom⟩ := hbranch ε hε
    exact card_le_of_domination hUsub hUcard hinj hdom
  calc C.card ≤ (E.biUnion branch).card := Finset.card_le_card hcover
    _ ≤ ∑ ε ∈ E, (branch ε).card := Finset.card_biUnion_le
    _ ≤ ∑ _ε ∈ E, A * (1 + Dnext.card) := Finset.sum_le_sum hper
    _ = E.card * (A * (1 + Dnext.card)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ d * A * (1 + Dnext.card) := by rw [hEcard]; ring

omit [AddCommGroup G] in
/-- One-step recurrence for a single box/layer pair, obtained from
`one_step_recurrence_of_branch_data` with `C = F_i ∩ Q`, `Dnext = F_{i+1} ∩ Q`.
This is the exact shape of hypothesis `hrec` in Stage 1. -/
theorem one_step_boxCard_recurrence_of_branch_data {β : Type*} [DecidableEq β]
    {F : ℕ → Finset G} {Q : ι → G → Bool} {i : ℕ} {q : ι}
    {E : Finset β} {branch : β → Finset G} {A d : ℕ} {m : G → G → G}
    (hEcard : E.card = 2 ^ d)
    (hcover : boxFinset F Q i q ⊆ E.biUnion branch)
    (hbranch : ∀ ε ∈ E, ∃ U : Finset G, U ⊆ branch ε ∧ U.card ≤ A ∧
      (∀ u ∈ U, ∀ x1 ∈ branch ε, ∀ x2 ∈ branch ε, m u x1 = m u x2 → x1 = x2) ∧
      (∀ x ∈ branch ε, x ∈ U ∨ ∃ u ∈ U, m u x ∈ boxFinset F Q (i + 1) q)) :
    boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q) := by
  have h := one_step_recurrence_of_branch_data (C := boxFinset F Q i q)
    (Dnext := boxFinset F Q (i + 1) q) (E := E) (branch := branch)
    (A := A) (d := d) (m := m) hEcard hcover hbranch
  unfold boxCard
  calc (boxFinset F Q i q).card ≤ 2 ^ d * A * (1 + (boxFinset F Q (i + 1) q).card) := h
    _ = (2 ^ d * A) * (1 + (boxFinset F Q (i + 1) q).card) := by ring

/-! ### Concrete midpoint fragment in `ZMod M` (Stage 2, finite model)

Let `c : ZMod M` with `2·c = 1` (such a `c` exists iff `2` is a unit, iff
`M` is odd up to the unit criterion below).  Then `x ↦ c·(x+y)` is a total
midpoint map on `ZMod M`, it doubles back to `x + y`, and it is injective
in each argument.  This is the midpoint map `m` fed into the abstract
domination lemma in the odd-modulus finite model. -/

/-- Half-sum in `ZMod M` with a chosen inverse-of-two coefficient. -/
def zmodMid {M : ℕ} (c x y : ZMod M) : ZMod M := c * (x + y)

theorem two_mul_zmodMid {M : ℕ} {c : ZMod M} (hc : (2 : ZMod M) * c = 1)
    (x y : ZMod M) : 2 * zmodMid c x y = x + y := by
  unfold zmodMid
  calc (2 : ZMod M) * (c * (x + y)) = ((2 : ZMod M) * c) * (x + y) := by ring
    _ = x + y := by rw [hc, one_mul]

theorem zmodMid_inj_left {M : ℕ} {c : ZMod M} (hc : (2 : ZMod M) * c = 1)
    (u x1 x2 : ZMod M) (h : zmodMid c u x1 = zmodMid c u x2) : x1 = x2 := by
  have h2x : (2 : ZMod M) * zmodMid c u x1 = (2 : ZMod M) * zmodMid c u x2 := by rw [h]
  rw [two_mul_zmodMid hc, two_mul_zmodMid hc] at h2x
  exact add_left_cancel h2x

/-- For odd `M`, an inverse of `2` exists in `ZMod M` (coprimality). -/
theorem exists_two_mul_eq_one_zmod_of_odd {M : ℕ} (hM : Odd M) :
    ∃ c : ZMod M, (2 : ZMod M) * c = 1 := by
  have hcop : Nat.Coprime 2 M := Nat.coprime_two_left.mpr hM
  have hunit : IsUnit ((2 : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  refine ⟨(u⁻¹ : (ZMod M)ˣ), ?_⟩
  have h2cast : (2 : ZMod M) = ((2 : ℕ) : ZMod M) := by simp
  rw [h2cast, ← hu]
  exact Units.mul_inv u

/-! ## Stage 3: maximal dissociated spanning and the Chang bound -/

section ChangInterface

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
/-- `IsDissociatedModulo {0}` implies `DissociatedSet`: a collision of two
subset sums gives a `{-1,0,1}`-signed sum equal to `0`, which
dissociated-modulo-`{0}` forces to be trivial.  Proved here (the glue lemma
flagged in LOWD-CLOSE.md §7, row 3). -/
theorem dissociatedSet_of_isDissociatedModulo_zero {Δ : Finset (AddChar H ℂ)}
    (hΔ : IsDissociatedModulo {0} Δ) : DissociatedSet Δ := by
  classical
  intro S hS T hT hsum
  have hSsub : S ⊆ Δ := Finset.mem_powerset.mp hS
  have hTsub : T ⊆ Δ := Finset.mem_powerset.mp hT
  set ε : AddChar H ℂ → ℤ :=
    fun γ => (if γ ∈ S then (1 : ℤ) else 0) - (if γ ∈ T then (1 : ℤ) else 0) with hε
  have hsupp : ∀ γ ∉ Δ, ε γ = 0 := by
    intro γ hγ
    simp only [hε]
    rw [ite_eq_right (fun h => hγ (hSsub h)), ite_eq_right (fun h => hγ (hTsub h))]
    simp
  have hvals : ∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1 := by
    intro γ
    simp only [hε]
    by_cases h1 : γ ∈ S <;> by_cases h2 : γ ∈ T <;> simp [h1, h2]
  have hterm : ∀ γ ∈ Δ, ε γ • γ =
      (if γ ∈ S then γ else 0) - (if γ ∈ T then γ else 0) := by
    intro γ _
    simp only [hε]
    by_cases h1 : γ ∈ S <;> by_cases h2 : γ ∈ T <;> simp [h1, h2]
  have hsumε : (∑ γ ∈ Δ, ε γ • γ) = 0 := by
    calc (∑ γ ∈ Δ, ε γ • γ)
        = (∑ γ ∈ Δ, (if γ ∈ S then γ else 0)) - (∑ γ ∈ Δ, (if γ ∈ T then γ else 0)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl hterm
      _ = (∑ γ ∈ S, γ) - (∑ γ ∈ T, γ) := by
          have eS : (∑ γ ∈ Δ, (if γ ∈ S then γ else 0)) = ∑ γ ∈ S, γ := by
            calc (∑ γ ∈ Δ, (if γ ∈ S then γ else 0))
                = ∑ γ ∈ S, (if γ ∈ S then γ else 0) :=
                  (Finset.sum_subset hSsub (f := fun γ => if γ ∈ S then γ else 0)
                    (fun γ _ hγS => ite_eq_right hγS)).symm
              _ = ∑ γ ∈ S, γ :=
                  Finset.sum_congr rfl (fun γ hγ => ite_eq_left hγ)
          have eT : (∑ γ ∈ Δ, (if γ ∈ T then γ else 0)) = ∑ γ ∈ T, γ := by
            calc (∑ γ ∈ Δ, (if γ ∈ T then γ else 0))
                = ∑ γ ∈ T, (if γ ∈ T then γ else 0) :=
                  (Finset.sum_subset hTsub (f := fun γ => if γ ∈ T then γ else 0)
                    (fun γ _ hγT => ite_eq_right hγT)).symm
              _ = ∑ γ ∈ T, γ :=
                  Finset.sum_congr rfl (fun γ hγ => ite_eq_left hγ)
          rw [eS, eT]
      _ = 0 := by rw [hsum, sub_self]
  have hall : ∀ γ, ε γ = 0 := hΔ ε hsupp hvals (by rw [hsumε]; exact Finset.mem_singleton_self 0)
  ext γ
  constructor
  · intro hγS
    by_contra hγT
    have h1 : ε γ = 1 := by simp [hε, hγS, hγT]
    rw [hall γ] at h1
    exact one_ne_zero h1.symm
  · intro hγT
    by_contra hγS
    have h1 : ε γ = -1 := by simp [hε, hγS, hγT]
    rw [hall γ] at h1
    norm_num at h1

/-- **Stage 3 main interface.**  For a probability `p` on a finite abelian
group `H` and threshold `τ ≥ 0`, there is a maximal dissociated-modulo-`{0}`
set `Λ₀` inside the `τ`-large spectrum of `p` such that: `Λ₀` is
dissociated in the `DissociatedSet` sense; every character of the spectrum
is a `{-1,0,1}`-combination of `Λ₀` (no error term); and `Λ₀` satisfies
both Chang bounds of Sub570 (the `log (MP2)` form and the weakened
`log (2 + MP2)` form).  Proved here from `RelativeMeasure` + Sub570. -/
theorem exists_dissociated_span_and_chang_bound {p : H → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ Λ0 : Finset (AddChar H ℂ),
      Λ0 ⊆ Finset.univ.filter
          (fun γ : AddChar H ℂ => τ ≤ ‖fourierCoeff
            (fun x => (Fintype.card H : ℂ) * (p x : ℂ)) γ‖) ∧
      DissociatedSet Λ0 ∧
      (∀ Δ' : Finset (AddChar H ℂ),
        Δ' ⊆ Finset.univ.filter
            (fun γ : AddChar H ℂ => τ ≤ ‖fourierCoeff
              (fun x => (Fintype.card H : ℂ) * (p x : ℂ)) γ‖) →
        IsDissociatedModulo {0} Δ' → Λ0 ⊆ Δ' → Δ' = Λ0) ∧
      (∀ χ ∈ Finset.univ.filter
          (fun γ : AddChar H ℂ => τ ≤ ‖fourierCoeff
            (fun x => (Fintype.card H : ℂ) * (p x : ℂ)) γ‖),
        ∃ ε : AddChar H ℂ → ℤ, (∀ γ ∉ Λ0, ε γ = 0) ∧
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
          χ = ∑ γ ∈ Λ0, ε γ • γ) ∧
      (Λ0.card : ℝ) * τ ^ 2 ≤
        2 * Real.log ((Fintype.card H : ℝ) * ∑ x, p x ^ 2) ∧
      (Λ0.card : ℝ) * τ ^ 2 ≤
        2 * Real.log (2 + (Fintype.card H : ℝ) * ∑ x, p x ^ 2) := by
  classical
  obtain ⟨Λ0, hsub, hdisMod, hmax⟩ :=
    exists_maximal_isDissociatedModulo {0}
      (Finset.univ.filter (fun γ : AddChar H ℂ => τ ≤ ‖fourierCoeff
        (fun x => (Fintype.card H : ℂ) * (p x : ℂ)) γ‖))
  have hdis : DissociatedSet Λ0 := dissociatedSet_of_isDissociatedModulo_zero hdisMod
  refine ⟨Λ0, hsub, hdis, hmax, ?_, ?_, ?_⟩
  · intro χ hχ
    obtain ⟨ε, hsupp, hvals, φ, hφ, hχeq⟩ :=
      exists_rep_modulo_of_maximal hdisMod hmax hsub
        (by simp) (by intro ψ hψ; rw [Finset.mem_singleton] at hψ ⊢; rw [hψ]; simp) hχ
    rw [Finset.mem_singleton] at hφ
    refine ⟨ε, hsupp, hvals, ?_⟩
    rw [hφ, add_zero] at hχeq
    exact hχeq
  · exact card_mul_sq_le_two_mul_log_measure_general hp0 hp1 hdis hτ (fun γ hγ =>
      (Finset.mem_filter.mp (hsub hγ)).2)
  · have hMP2nn : (0 : ℝ) ≤ (Fintype.card H : ℝ) * ∑ x, p x ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have hcard := card_mul_sq_le_two_mul_log_measure_general hp0 hp1 hdis hτ (fun γ hγ =>
      (Finset.mem_filter.mp (hsub hγ)).2)
    refine le_trans hcard ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact Real.log_le_log (card_mul_sum_sq_pos_general hp1) (by linarith)

/-- Dimension bound at the Phase-4 threshold `τ = 1/(8D*)`, in the
LOWD-CLOSE `(★)` form `d ≤ 128·D₀²·log(2 + MP2)` (Track-1 Theorem A form,
`C_Ch = 2`).  Pure algebra from the Sub570 cardinality bound. -/
theorem card_le_128_mul_of_chang {p : H → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {Λ0 : Finset (AddChar H ℂ)} (hdis : DissociatedSet Λ0)
    {Dstar D0 : ℝ} (hDpos : 0 < Dstar) (hDle : Dstar ≤ D0)
    (hspec : ∀ γ ∈ Λ0, (1 : ℝ) / (8 * Dstar) ≤ ‖fourierCoeff
      (fun x => (Fintype.card H : ℂ) * (p x : ℂ)) γ‖) :
    (Λ0.card : ℝ) ≤
      128 * D0 ^ 2 * Real.log (2 + (Fintype.card H : ℝ) * ∑ x, p x ^ 2) := by
  classical
  have hcard := card_mul_sq_le_two_mul_log_measure_general hp0 hp1 hdis
    (show (0 : ℝ) ≤ 1 / (8 * Dstar) by positivity) hspec
  have hMP2nn : (0 : ℝ) ≤ (Fintype.card H : ℝ) * ∑ x, p x ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hweak : (Λ0.card : ℝ) * (1 / (8 * Dstar)) ^ 2 ≤
      2 * Real.log (2 + (Fintype.card H : ℝ) * ∑ x, p x ^ 2) := by
    refine le_trans hcard ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact Real.log_le_log (card_mul_sum_sq_pos_general hp1) (by linarith)
  set L : ℝ := Real.log (2 + (Fintype.card H : ℝ) * ∑ x, p x ^ 2) with hL
  have hLnn : 0 ≤ L := by
    rw [hL]
    apply Real.log_nonneg
    linarith
  have hDne : Dstar ≠ 0 := ne_of_gt hDpos
  have hmul := mul_le_mul_of_nonneg_right hweak
    (show (0 : ℝ) ≤ 64 * Dstar ^ 2 by positivity)
  have hsimp : (Λ0.card : ℝ) * (1 / (8 * Dstar)) ^ 2 * (64 * Dstar ^ 2)
      = (Λ0.card : ℝ) := by
    field_simp
    ring
  rw [hsimp] at hmul
  have hpowle : Dstar ^ 2 ≤ D0 ^ 2 := pow_le_pow_left₀ hDpos.le hDle 2
  calc (Λ0.card : ℝ) ≤ (2 * L) * (64 * Dstar ^ 2) := hmul
    _ = Dstar ^ 2 * (128 * L) := by ring
    _ ≤ D0 ^ 2 * (128 * L) :=
        mul_le_mul_of_nonneg_right hpowle (mul_nonneg (by norm_num) hLnn)
    _ = 128 * D0 ^ 2 * L := by ring

end ChangInterface

end Erdos787Analytic.RetentionFormalize

-- Axiom probes (expected: only propext, Classical.choice, Quot.sound).
#print axioms Erdos787Analytic.RetentionFormalize.capacityW_ge_of_recurrence_osc
#print axioms Erdos787Analytic.RetentionFormalize.capacityW_ge_of_recurrence_osc_total
#print axioms Erdos787Analytic.RetentionFormalize.five_mul_card_div_sixteen_le_capacityW_of_osc
#print axioms Erdos787Analytic.RetentionFormalize.boxCard_unroll
#print axioms Erdos787Analytic.RetentionFormalize.one_step_recurrence_of_branch_data
#print axioms Erdos787Analytic.RetentionFormalize.card_le_of_domination
#print axioms Erdos787Analytic.RetentionFormalize.dissociatedSet_of_isDissociatedModulo_zero
#print axioms Erdos787Analytic.RetentionFormalize.exists_dissociated_span_and_chang_bound
#print axioms Erdos787Analytic.RetentionFormalize.card_le_128_mul_of_chang
#print axioms Erdos787Analytic.RetentionFormalize.capacityW_ge_of_oscillation_err
#print axioms Erdos787Analytic.RetentionFormalize.five_mul_card_div_sixteen_le_capacityW_of_log_star

