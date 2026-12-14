import Erdos787Analytic.Sub278Km45

/-!
# Sub261: KM Lemma 4.7 (sifting general convolutions, §4.2) and Lemma 4.9

Scratch only: `C:\Temp\opencode\sub261_km47.lean` (+ report
`C:\Temp\opencode\sub261_km47.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub261_km47.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §4.2 "Sifting for general
convolutions" (verbatim statements in the report). This file formalizes,
over a general finite abelian group, with `k = m+1` shift coordinates
(Sub266 convention):

* **KM Lemma 4.7 (counting form)** `lemma47_counting_gen261` (general
  `k = m+1`) and its paper-shaped `k ≥ 2` form `lemma47_counting261`:
  for nonempty `A B` and `f ≥ 0` there is one tuple `s` whose sifted
  sets `A'(s) = siftSetGen258 A s`, `B'(s) = siftSetGen258 B s`
  simultaneously satisfy the weight bound with
  `R_{A,B}^-(x) = #{(a,b) ∈ A×B : a-b = x}` (`rMinusAB261`) and both
  size bounds `≥ ¼·(Σ_x R_{A,B}^-(x)^k)/|B|^k`, resp. `/|A|^k`.
  Proof (paper): the cross weighted identity
  `sum_sift_weighted_AB261` (`Σ_s Φ_f(s) = Σ_x R_{A,B}^-(x)^k f(x)`,
  `Φ_f(s) = Σ_{a∈A'(s),b∈B'(s)} f(a-b)`), the `f ≡ 1` case
  `sum_card_mul_siftAB261` (`Σ_s |A'(s)||B'(s)| = Σ_x R_{A,B}^-(x)^k`),
  the bad-shift estimate over `S = {s : |A'(s)| ≥ M_A, |B'(s)| ≥ M_B}`
  using `Σ_s |A'(s)| = |A|^k`, `Σ_s |B'(s)| = |B|^k`
  (Sub266 `sum_card_siftSetGen258`), and Proposition 4.8(iv)
  (Sub270 `weighted_pigeonhole_subset259`) at `τ = 1/2`.

* **KM Lemma 4.9 (density form, §4.2)** `lemma49_density_gen261` /
  `lemma49_density261`: with the paper cross-correlation
  `A⋆B = crossCorrR259 (densR259 A) (densR259 B)` (`crossStar261`,
  the density of `b-a`, proportional to `R_{B,A}^-(x)`),
  `⟨A'⋆B', f⟩ ≤ 2·⟨(A⋆B)^{∧k}, f⟩` and
  `|A'|/|G| ≥ ¼·δ_A^k·‖A⋆B‖_k^k ≥ ¼·δ_A^k`,
  `|B'|/|G| ≥ ¼·δ_B^k·‖A⋆B‖_k^k ≥ ¼·δ_B^k`.
  Obtained from Lemma 4.7 applied to `x ↦ f(-x)` plus the
  `x ↦ -x` reindexing `sum_rMinusAB_weighted_neg261`
  (`‖A⋆B‖_k^k ≥ 1` is `one_le_knormPow_crossStar261`, via Sub278's
  `knorm259_mono260` at `1 ≤ k` and `𝔼(A⋆B) = 1`).

Corollary 4.13 is **not** in §4.2 and does **not** follow from
Lemma 4.7: it is the last item of §4.3 ("Local variants"), deduced in
the paper from the local sifting Lemma 4.11 (different sifted sets
`B ∩ ⋂(A-s_j)`, `C ∩ ⋂(s_j-A)`, weighted norm `‖·‖_{k,B*C}` of
Def. 4.12), so it is not a ≤100-line consequence of Lemma 4.7 alone;
see the report (§4.3 remaining items, roadmap to Lemma 6.6 via
Lemma 8.4). Theorem 4.10 (§4.2, via Sanders invariance) is likewise
remaining.

Nothing here proves or discharges `KMInput230` (Sub230).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub241KMFormal
open Erdos787Analytic.Sub266KmSpectral
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub278Km45

namespace Erdos787Analytic.Sub280Km47

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Cross difference counts `R_{A,B}^-` -/

/-- **Cross difference count** `R_{A,B}^-(x) = #{(a,b) ∈ A×B : a-b = x}`
(KM §2/§4.2). At `B = A` this is Sub241's `rMinus241`. -/
def rMinusAB261 (A B : Finset G) (x : G) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.1 - p.2 = x)).card

/-- Swap symmetry: `R_{A,B}^-(-x) = R_{B,A}^-(x)` (swap the pair). -/
theorem rMinusAB261_neg261 (A B : Finset G) (x : G) :
    rMinusAB261 A B (-x) = rMinusAB261 B A x := by
  classical
  unfold rMinusAB261
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hmem := Finset.mem_product.mp hp'.1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, ?_⟩
    have hne : p.2 - p.1 = -(p.1 - p.2) := by abel
    rw [hne, hp'.2, neg_neg]
  · intro p _ q _ hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    exact Prod.ext h2 h1
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hmem := Finset.mem_product.mp hq'.1
    refine ⟨(q.2, q.1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, ?_⟩
      have hne : q.2 - q.1 = -(q.1 - q.2) := by abel
      rw [hne, hq'.2]
    · simp

/-! ## §1. Per-coordinate and tuple cross counts -/

/-- **Per-coordinate cross count**: for fixed `a b`,
`#{t : a-t ∈ A ∧ b-t ∈ B} = R_{A,B}^-(a-b)` (bijection
`t ↦ (a-t, b-t)`; cross form of Sub241 `count_sift241`). -/
theorem count_siftAB261 (A B : Finset G) (a b : G) :
    (∑ t : G, (if a - t ∈ A ∧ b - t ∈ B then (1 : ℕ) else 0))
      = rMinusAB261 A B (a-b) := by
  classical
  rw [← Finset.card_filter]
  show (Finset.univ.filter (fun t => a - t ∈ A ∧ b - t ∈ B)).card
    = rMinusAB261 A B (a-b)
  unfold rMinusAB261
  apply Finset.card_bij (fun t _ => (a - t, b - t))
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨ht'.1, ht'.2⟩, ?_⟩
    have : (a - t) - (b - t) = a - b := by abel
    exact this
  · intro t _ u _ htu
    have h1 := congrArg Prod.fst htu
    simp only at h1
    have h := congrArg (fun y => a - y) h1
    simpa using h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp'.1
    have hdiff : p.1 - p.2 = a - b := hp'.2
    refine ⟨a - p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · simpa using hp1
    · have heq : b - (a - p.1) = p.2 := by
        have h : p.2 = p.1 - (a - b) := by rw [← hdiff]; abel
        rw [h]; abel
      rw [heq]; exact hp2
    · have e1 : a - (a - p.1) = p.1 := by abel
      have e2 : b - (a - p.1) = p.2 := by
        have h : p.2 = p.1 - (a - b) := by rw [← hdiff]; abel
        rw [h]; abel
      exact Prod.ext e1 e2

/-- **Tuple cross count, general `k = m+1`**: for fixed `a b`,
`#{s : a,b sifted} = R_{A,B}^-(a-b)^m`. Proof: the indicator
factorizes over coordinates (Sub266 `ite_and_forall_eq_prod258`,
`sum_prod_pi258`); each coordinate count is `count_siftAB261`. -/
theorem count_siftGenAB261 (A B : Finset G) (m : ℕ) (a b : G) :
    (∑ s : Fin m → G, (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ B)
        then (1 : ℕ) else 0))
      = (rMinusAB261 A B (a - b)) ^ m := by
  classical
  calc (∑ s : Fin m → G, (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ B)
          then (1 : ℕ) else 0))
      = ∑ s : Fin m → G, ∏ j,
          (if a - s j ∈ A ∧ b - s j ∈ B then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun s _ =>
          ite_and_forall_eq_prod258 (fun j => a - s j ∈ A)
            (fun j => b - s j ∈ B)
    _ = ∏ j : Fin m, ∑ t : G,
          (if a - t ∈ A ∧ b - t ∈ B then (1 : ℕ) else 0) :=
        sum_prod_pi258 (fun _j t => if a - t ∈ A ∧ b - t ∈ B then (1 : ℕ) else 0)
    _ = ∏ _j : Fin m, rMinusAB261 A B (a - b) :=
        Finset.prod_congr rfl fun j _ => count_siftAB261 A B a b
    _ = (rMinusAB261 A B (a - b)) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## §2. Cross weighted sifting identity (`Φ_f` sums) -/

/-- **KM sifting identity, cross form, general `k = m+1`**
(proof of Lemma 4.7, first display):
`Σ_s Σ_{a∈A'(s)} Σ_{b∈B'(s)} f(a-b) = Σ_x R_{A,B}^-(x)^{m+1} f(x)`,
where `A'(s) = siftSetGen258 A s`, `B'(s) = siftSetGen258 B s` are
sifted by the *same* tuple `s`. Proof: expand, swap sums, inner
`s`-count is `count_siftGenAB261`, then group pairs by `x = a-b`
(cross form of Sub266 `sum_sift_weighted_gen258`). -/
theorem sum_sift_weighted_AB261 (A B : Finset G) (m : ℕ) (f : G → ℝ) :
    (∑ s : Fin m → G, ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (a - b))
      = ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f x := by
  classical
  have hsqf : ∀ s : Fin m → G,
      (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (a - b))
        = ∑ a ∈ A, ∑ b ∈ B,
            (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ B) then f (a - b) else 0) := by
    intro s
    simp only [siftSetGen258, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : ∀ j, a - s j ∈ A
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : ∀ j, b - s j ∈ B <;> simp [ha, hb]
    · simp [ha]
  calc (∑ s : Fin m → G, ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (a - b))
      = ∑ a ∈ A, ∑ b ∈ B, ((rMinusAB261 A B (a - b) : ℝ)) ^ m * f (a - b) := by
        rw [Finset.sum_congr rfl (fun s _ => hsqf s), Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hterm : ∀ s : Fin m → G,
            (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ B) then f (a - b) else (0 : ℝ))
              = (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ B) then (1 : ℝ) else 0)
                * f (a - b) := by
          intro s
          by_cases hs : (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ B) <;> simp [hs]
        rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.sum_mul]
        have hc := count_siftGenAB261 A B m a b
        have hcR : ((∑ s : Fin m → G,
              (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ B) then (1 : ℕ) else 0) : ℕ) : ℝ)
            = ((rMinusAB261 A B (a - b) : ℝ)) ^ m := by
          exact_mod_cast hc
        rw [Nat.cast_sum] at hcR
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcR
        rw [hcR]
    _ = ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f x := by
        rw [← Finset.sum_product']
        calc (∑ p ∈ A ×ˢ B, ((rMinusAB261 A B (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2))
            = ∑ x : G, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = x),
                ((rMinusAB261 A B (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2) :=
              (Finset.sum_fiberwise_of_maps_to
                (g := fun p : G × G => p.1 - p.2)
                (s := A ×ˢ B) (t := Finset.univ)
                (fun p _ => Finset.mem_univ _)
                (fun p => ((rMinusAB261 A B (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2))).symm
          _ = ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hconst : ∀ p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = x),
                  ((rMinusAB261 A B (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2)
                    = ((rMinusAB261 A B x : ℝ)) ^ m * f x := by
                intro p hp
                rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              have hfib : ((A ×ˢ B).filter (fun p => p.1 - p.2 = x)).card
                  = rMinusAB261 A B x := rfl
              rw [hfib, pow_succ']
              ring

/-- **Cross `Φ_1` identity** (`f ≡ 1` case):
`Σ_s |A'(s)|·|B'(s)| = Σ_x R_{A,B}^-(x)^{m+1}`. -/
theorem sum_card_mul_siftAB261 (A B : Finset G) (m : ℕ) :
    (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ)
        * ((siftSetGen258 B s).card : ℝ))
      = ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) := by
  classical
  have h := sum_sift_weighted_AB261 A B m (fun _ => (1 : ℝ))
  have hterm : ∀ s : Fin m → G,
      (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, (1 : ℝ))
        = ((siftSetGen258 A s).card : ℝ) * ((siftSetGen258 B s).card : ℝ) := by
    intro s
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun s _ => hterm s)] at h
  simpa using h

/-- The total cross sifting energy `Σ_x R_{A,B}^-(x)^{m+1}` is
positive for nonempty `A B`: the `s = 0` term already contributes
`|A|·|B| > 0` (via `sum_card_mul_siftAB261`). -/
theorem sum_pow_rMinusAB_pos261 (A B : Finset G) (hA : A.Nonempty)
    (hB : B.Nonempty) (m : ℕ) :
    0 < ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) := by
  classical
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  rw [← sum_card_mul_siftAB261 A B m]
  have hsingle := Finset.single_le_sum
    (f := fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ)
      * ((siftSetGen258 B s).card : ℝ))
    (fun s _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.mem_univ (0 : Fin m → G))
  rw [siftSetGen_zero258 A, siftSetGen_zero258 B] at hsingle
  have h0pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
    mul_pos hAcardpos hBcardpos
  exact lt_of_lt_of_le h0pos hsingle

/-! ## §3. KM Lemma 4.7 (counting form) -/

/-- **KM Lemma 4.7 (counting sifting for general convolutions) at
general `k = m+1`**. For nonempty `A B ⊆ G`, any `m : ℕ` (paper:
`k = m+1 ≥ 2`, i.e. `m ≥ 1`) and any `f : G → ℝ` with `f ≥ 0`, there
is a tuple `s : Fin m → G` whose sifted sets
`A'(s) = A ∩ ⋂_j (A+s_j)`, `B'(s) = B ∩ ⋂_j (B+s_j)`
(same `s` for both) satisfy both

* weight: `(Σ_{a∈A'(s)} Σ_{b∈B'(s)} f(a-b)) / (|A'(s)|·|B'(s)|)
    ≤ 2·(Σ_x R_{A,B}^-(x)^{m+1} f(x)) / (Σ_x R_{A,B}^-(x)^{m+1})`
  (paper: `1/(|A'||B'|) Σ_{a,b} f(a-b) ≤ …`), and
* sizes: `|A'(s)| ≥ ¼·(Σ_x R_{A,B}^-(x)^{m+1})/|B|^{m+1}` and
  `|B'(s)| ≥ ¼·(Σ_x R_{A,B}^-(x)^{m+1})/|A|^{m+1}`.

Proof (KM §4.2): with
`S = Σ_x R_{A,B}^-(x)^{m+1} = Σ_s |A'(s)||B'(s)|` (`sum_card_mul_siftAB261`),
`M_A = S/(4|B|^{m+1})`, `M_B = S/(4|A|^{m+1})` and
`I = {s : |A'(s)| ≥ M_A ∧ |B'(s)| ≥ M_B}`, the complement estimate
`Σ_{s∉I} |A'(s)||B'(s)| ≤ M_A Σ_s |B'(s)| + M_B Σ_s |A'(s)|
 = M_A|B|^{m+1} + M_B|A|^{m+1} = S/2`
(using `Σ_s |A'(s)| = |A|^{m+1}`, `Σ_s |B'(s)| = |B|^{m+1}`,
Sub266) gives `Σ_{s∈I} Φ_1(s) ≥ ½ Σ_s Φ_1(s)`; Proposition 4.8(iv)
(Sub270 `weighted_pigeonhole_subset259`) at `τ = 1/2` with
`g = Φ_f`, `h = Φ_1` then gives `s ∈ I` with
`Φ_f(s) ≤ 2η·Φ_1(s)`, `η = (Σ_s Φ_f)/(Σ_s Φ_1)`, and the weighted
identity `sum_sift_weighted_AB261` converts `η`. -/
theorem lemma47_counting_gen261 (A B : Finset G) (hA : A.Nonempty)
    (hB : B.Nonempty) (m : ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Fin m → G,
      siftSetGen258 A s ⊆ A ∧ siftSetGen258 B s ⊆ B
      ∧ (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (a - b))
          / (((siftSetGen258 A s).card : ℝ) * ((siftSetGen258 B s).card : ℝ))
        ≤ 2 * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f x)
          / (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1))
      ∧ (1 / 4 : ℝ) * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1))
          / ((B.card : ℝ) ^ (m + 1))
        ≤ ((siftSetGen258 A s).card : ℝ)
      ∧ (1 / 4 : ℝ) * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1))
          / ((A.card : ℝ) ^ (m + 1))
        ≤ ((siftSetGen258 B s).card : ℝ) := by
  classical
  set S : ℝ := ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) with hSdef
  set Wtot : ℝ := ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f x with hWdef
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hSpos : 0 < S := sum_pow_rMinusAB_pos261 A B hA hB m
  set MA : ℝ := (1 / 4 : ℝ) * S / ((B.card : ℝ) ^ (m + 1)) with hMAdef
  set MB : ℝ := (1 / 4 : ℝ) * S / ((A.card : ℝ) ^ (m + 1)) with hMBdef
  have hMApos : 0 < MA := by
    rw [hMAdef]
    exact div_pos (mul_pos (by norm_num) hSpos) (pow_pos hBcardpos _)
  have hMBpos : 0 < MB := by
    rw [hMBdef]
    exact div_pos (mul_pos (by norm_num) hSpos) (pow_pos hAcardpos _)
  have hsumPhi1 : (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ)
        * ((siftSetGen258 B s).card : ℝ)) = S :=
    sum_card_mul_siftAB261 A B m
  have hsumPhif : (∑ s : Fin m → G,
        ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (a - b)) = Wtot :=
    sum_sift_weighted_AB261 A B m f
  have hsumAcardR : (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ))
      = (A.card : ℝ) ^ (m + 1) := by
    exact_mod_cast sum_card_siftSetGen258 A m
  have hsumBcardR : (∑ s : Fin m → G, ((siftSetGen258 B s).card : ℝ))
      = (B.card : ℝ) ^ (m + 1) := by
    exact_mod_cast sum_card_siftSetGen258 B m
  set I261 : Finset (Fin m → G) := Finset.univ.filter
    (fun s : Fin m → G => MA ≤ ((siftSetGen258 A s).card : ℝ)
      ∧ MB ≤ ((siftSetGen258 B s).card : ℝ)) with hIdef
  set bad261 : Finset (Fin m → G) := Finset.univ.filter
    (fun s : Fin m → G => ¬ (MA ≤ ((siftSetGen258 A s).card : ℝ)
      ∧ MB ≤ ((siftSetGen258 B s).card : ℝ))) with hbaddef
  -- Bad-shift estimate (paper proof of Lemma 4.7).
  have hbad_le : (∑ s ∈ bad261, ((siftSetGen258 A s).card : ℝ)
        * ((siftSetGen258 B s).card : ℝ)) ≤ S / 2 := by
    have hpoint : ∀ s ∈ bad261,
        ((siftSetGen258 A s).card : ℝ) * ((siftSetGen258 B s).card : ℝ)
          ≤ MA * ((siftSetGen258 B s).card : ℝ)
            + MB * ((siftSetGen258 A s).card : ℝ) := by
      intro s hs
      have hsnot : ¬ (MA ≤ ((siftSetGen258 A s).card : ℝ)
          ∧ MB ≤ ((siftSetGen258 B s).card : ℝ)) := by
        have h := hs
        rw [hbaddef] at h
        exact (Finset.mem_filter.mp h).2
      have hAnn : (0 : ℝ) ≤ ((siftSetGen258 A s).card : ℝ) := Nat.cast_nonneg _
      have hBnn : (0 : ℝ) ≤ ((siftSetGen258 B s).card : ℝ) := Nat.cast_nonneg _
      by_cases hAge : MA ≤ ((siftSetGen258 A s).card : ℝ)
      · have hBlt : ((siftSetGen258 B s).card : ℝ) < MB := by
          by_contra hc
          exact hsnot ⟨hAge, le_of_not_gt hc⟩
        calc ((siftSetGen258 A s).card : ℝ) * ((siftSetGen258 B s).card : ℝ)
            = ((siftSetGen258 B s).card : ℝ) * ((siftSetGen258 A s).card : ℝ) := by
              ring
          _ ≤ MB * ((siftSetGen258 A s).card : ℝ) :=
              mul_le_mul_of_nonneg_right hBlt.le hAnn
          _ ≤ MA * ((siftSetGen258 B s).card : ℝ)
              + MB * ((siftSetGen258 A s).card : ℝ) :=
              le_add_of_nonneg_left (mul_nonneg hMApos.le hBnn)
      · have hAlt : ((siftSetGen258 A s).card : ℝ) < MA := lt_of_not_ge hAge
        calc ((siftSetGen258 A s).card : ℝ) * ((siftSetGen258 B s).card : ℝ)
            ≤ MA * ((siftSetGen258 B s).card : ℝ) :=
              mul_le_mul_of_nonneg_right hAlt.le hBnn
          _ ≤ MA * ((siftSetGen258 B s).card : ℝ)
              + MB * ((siftSetGen258 A s).card : ℝ) :=
              le_add_of_nonneg_right (mul_nonneg hMBpos.le hAnn)
    have hMAeq : MA * ((B.card : ℝ) ^ (m + 1)) = S / 4 := by
      rw [hMAdef]
      field_simp
    have hMBeq : MB * ((A.card : ℝ) ^ (m + 1)) = S / 4 := by
      rw [hMBdef]
      field_simp
    calc (∑ s ∈ bad261, ((siftSetGen258 A s).card : ℝ)
          * ((siftSetGen258 B s).card : ℝ))
        ≤ ∑ s ∈ bad261, (MA * ((siftSetGen258 B s).card : ℝ)
            + MB * ((siftSetGen258 A s).card : ℝ)) :=
          Finset.sum_le_sum hpoint
      _ ≤ ∑ s : Fin m → G, (MA * ((siftSetGen258 B s).card : ℝ)
            + MB * ((siftSetGen258 A s).card : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro s _ _
          exact add_nonneg (mul_nonneg hMApos.le (Nat.cast_nonneg _))
            (mul_nonneg hMBpos.le (Nat.cast_nonneg _))
      _ = MA * (((B.card : ℝ) ^ (m + 1)))
            + MB * (((A.card : ℝ) ^ (m + 1))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsumBcardR, hsumAcardR]
      _ = S / 2 := by rw [hMAeq, hMBeq]; ring
  have hlarge : (1 / 2 : ℝ) * (∑ s : Fin m → G,
        ((siftSetGen258 A s).card : ℝ) * ((siftSetGen258 B s).card : ℝ))
      ≤ ∑ s ∈ I261, ((siftSetGen258 A s).card : ℝ)
        * ((siftSetGen258 B s).card : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin m → G => MA ≤ ((siftSetGen258 A s).card : ℝ)
        ∧ MB ≤ ((siftSetGen258 B s).card : ℝ))
      (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ)
        * ((siftSetGen258 B s).card : ℝ))
    rw [hsumPhi1] at hsplit
    rw [hsumPhi1]
    linarith [hsplit, hbad_le]
  -- Proposition 4.8(iv) selection (Sub270).
  obtain ⟨s, hsI, _hhpos, hgle⟩ := weighted_pigeonhole_subset259
    (Finset.univ : Finset (Fin m → G)) I261
    (fun s : Fin m → G => ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (a - b))
    (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ)
      * ((siftSetGen258 B s).card : ℝ))
    (fun s _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hf (a - b))
    (fun s _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by rw [hsumPhi1]; exact hSpos)
    (Finset.subset_univ I261)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    hlarge
  rw [hsumPhif, hsumPhi1] at hgle
  have hsI' : MA ≤ ((siftSetGen258 A s).card : ℝ)
      ∧ MB ≤ ((siftSetGen258 B s).card : ℝ) := by
    have h := hsI
    rw [hIdef] at h
    exact (Finset.mem_filter.mp h).2
  obtain ⟨hMAle, hMBle⟩ := hsI'
  have hcardApos : (0 : ℝ) < ((siftSetGen258 A s).card : ℝ) :=
    lt_of_lt_of_le hMApos hMAle
  have hcardBpos : (0 : ℝ) < ((siftSetGen258 B s).card : ℝ) :=
    lt_of_lt_of_le hMBpos hMBle
  refine ⟨s, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, hMAle, hMBle⟩
  rw [div_le_iff₀ (mul_pos hcardApos hcardBpos)]
  have heq : (Wtot / S) / (1 / 2 : ℝ) = 2 * Wtot / S := by
    field_simp
  rw [heq] at hgle
  exact hgle

/-- **KM Lemma 4.7 (counting form), paper's `k ≥ 2` shape**:
for nonempty `A B ⊆ G`, `f ≥ 0` and `k ≥ 2`, there are subsets
`A' ⊆ A`, `B' ⊆ B` (paper: sifted by a common tuple, cf.
`lemma47_counting_gen261`) with
`1/(|A'||B'|) Σ_{a∈A'} Σ_{b∈B'} f(a-b)
 ≤ 2·(Σ_x R_{A,B}^-(x)^k f(x))/(Σ_x R_{A,B}^-(x)^k)`,
`|A'| ≥ ¼·(Σ_x R_{A,B}^-(x)^k)/|B|^k` and
`|B'| ≥ ¼·(Σ_x R_{A,B}^-(x)^k)/|A|^k`. -/
theorem lemma47_counting261 (A B : Finset G) (hA : A.Nonempty)
    (hB : B.Nonempty) (k : ℕ) (hk : 2 ≤ k) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B
      ∧ (∑ a ∈ A', ∑ b ∈ B', f (a - b))
          / (((A'.card : ℝ)) * ((B'.card : ℝ)))
        ≤ 2 * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ k * f x)
          / (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ k)
      ∧ (1 / 4 : ℝ) * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ k)
          / ((B.card : ℝ) ^ k)
        ≤ (A'.card : ℝ)
      ∧ (1 / 4 : ℝ) * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ k)
          / ((A.card : ℝ) ^ k)
        ≤ (B'.card : ℝ) := by
  classical
  obtain ⟨s, hsubA, hsubB, hw, hsizeA, hsizeB⟩ :=
    lemma47_counting_gen261 A B hA hB (k - 1) f hf
  have hk_eq : k - 1 + 1 = k := by omega
  refine ⟨siftSetGen258 A s, siftSetGen258 B s, hsubA, hsubB, ?_, ?_, ?_⟩
  · simpa [hk_eq] using hw
  · simpa [hk_eq] using hsizeA
  · simpa [hk_eq] using hsizeB

/-! ## §4. Cross-correlation density `A⋆B` and its norm translations -/

/-- **Paper cross-correlation of subset densities**
`(A⋆B)(x) = 𝔼_y A(-y) B(x-y)` (KM §3.2): the density of `b-a`
for `a ∼ A`, `b ∼ B`, proportional to `R_{B,A}^-(x)`. This is
Sub270's `crossCorrR259` at the two subset densities. -/
noncomputable def crossStar261 (A B : Finset G) : G → ℝ :=
  crossCorrR259 (densR259 A) (densR259 B)

/-- **Grouping cross pairs by difference**:
`Σ_x R_{A,B}^-(x) f(x) = Σ_{a∈A} Σ_{b∈B} f(a-b)` (cross form of
Sub270 `sum_rMinus_mul259`). -/
theorem sum_rMinusAB_mul261 (A B : Finset G) (f : G → ℝ) :
    (∑ x : G, (rMinusAB261 A B x : ℝ) * f x)
      = ∑ a ∈ A, ∑ b ∈ B, f (a - b) := by
  classical
  calc (∑ x : G, (rMinusAB261 A B x : ℝ) * f x)
      = ∑ x : G, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = x), f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hfib : ((A ×ˢ B).filter (fun p => p.1 - p.2 = x)).card
            = rMinusAB261 A B x := rfl
        rw [hfib]
    _ = ∑ x : G, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = x),
          f (p.1 - p.2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ A ×ˢ B, f (p.1 - p.2) :=
        Finset.sum_fiberwise_of_maps_to
          (g := fun p : G × G => p.1 - p.2) (s := A ×ˢ B) (t := Finset.univ)
          (fun p _ => Finset.mem_univ _) (fun p => f (p.1 - p.2))
    _ = ∑ a ∈ A, ∑ b ∈ B, f (a - b) :=
        Finset.sum_product' A B (fun a b => f (a - b))

/-- **Cross-correlation in counting terms**:
`(A⋆B)(x) = (|G|/(|A||B|))·R_{B,A}^-(x)` for nonempty `A B`.
Proof: expand the expectation; the `y`-count is
`count_siftAB261` at `(0, x)`, i.e. `R_{A,B}^-(-x) = R_{B,A}^-(x)`
by `rMinusAB261_neg261`. -/
theorem crossStar_eq261 {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (x : G) :
    crossStar261 A B x
      = ((Fintype.card G : ℝ) / ((A.card : ℝ) * (B.card : ℝ)))
        * (rMinusAB261 B A x : ℝ) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hBne := cardA_ne259 hB
  have hc := count_siftAB261 A B 0 x
  simp only [zero_sub] at hc
  rw [rMinusAB261_neg261] at hc
  have hcR : (∑ y : G, (if -y ∈ A ∧ x - y ∈ B then (1 : ℝ) else 0))
      = (rMinusAB261 B A x : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hc
    simpa using hcast
  have hterm : ∀ y : G, densR259 A (-y) * densR259 B (x - y)
      = (if -y ∈ A ∧ x - y ∈ B then (1 : ℝ) else 0)
        * (((Fintype.card G : ℝ) / (A.card : ℝ))
          * ((Fintype.card G : ℝ) / (B.card : ℝ))) := by
    intro y
    by_cases h1 : -y ∈ A <;> by_cases h2 : x - y ∈ B
    · have hy : -y ∈ A ∧ x - y ∈ B := ⟨h1, h2⟩
      rw [if_pos hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (-y ∈ A ∧ x - y ∈ B) := fun h => h2 h.2
      rw [if_neg hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (-y ∈ A ∧ x - y ∈ B) := fun h => h1 h.1
      rw [if_neg hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (-y ∈ A ∧ x - y ∈ B) := fun h => h1 h.1
      rw [if_neg hy]
      simp [densR259, h1, h2]
  unfold crossStar261 crossCorrR259 expectReal259
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.sum_mul, hcR]
  field_simp

theorem crossStar261_nonneg {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (x : G) :
    0 ≤ crossStar261 A B x := by
  rw [crossStar_eq261 hA hB x]
  positivity

/-- **Inner product with a cross-correlation density**:
`⟨A⋆B, f⟩ = (Σ_{a∈A} Σ_{b∈B} f(b-a))/(|A||B|)` — KM §3.2:
`A⋆B` is the density of `b-a`. -/
theorem innerExp_crossStar261 {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (f : G → ℝ) :
    innerExp259 (crossStar261 A B) f
      = (∑ a ∈ A, ∑ b ∈ B, f (b - a)) / (((A.card : ℝ) * (B.card : ℝ))) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hBne := cardA_ne259 hB
  have hterm : ∀ x : G, crossStar261 A B x * f x
      = (((Fintype.card G : ℝ) / ((A.card : ℝ) * (B.card : ℝ))))
        * ((rMinusAB261 B A x : ℝ) * f x) := by
    intro x
    rw [crossStar_eq261 hA hB x]
    ring
  have hswap : (∑ b ∈ B, ∑ a ∈ A, f (b - a))
      = ∑ a ∈ A, ∑ b ∈ B, f (b - a) := Finset.sum_comm
  unfold innerExp259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum,
    sum_rMinusAB_mul261 B A f, hswap]
  field_simp

/-- `A⋆B` is a density function: `𝔼_x (A⋆B)(x) = 1`. -/
theorem expect_crossStar261 {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    expectReal259 (crossStar261 A B) = 1 := by
  have h := innerExp_crossStar261 hA hB (fun _ => (1 : ℝ))
  have hAne := cardA_ne259 hA
  have hBne := cardA_ne259 hB
  unfold innerExp259 at h
  simp only [mul_one] at h
  have heq : expectReal259 (crossStar261 A B)
      = (∑ a ∈ A, ∑ b ∈ B, (1 : ℝ)) / (((A.card : ℝ) * (B.card : ℝ))) := h
  rw [heq]
  have hsum : (∑ a ∈ A, ∑ b ∈ B, (1 : ℝ))
      = ((A.card : ℝ) * (B.card : ℝ)) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  exact div_self (mul_ne_zero hAne hBne)

/-- `‖A⋆B‖_k^k` in counting terms at `k = m+1`:
`|G|^{k-1}·(Σ_x R_{B,A}^-(x)^k)/(|A|^k|B|^k)`
(cross form of Sub270 `knormPow_starDens259`). -/
theorem knormPow_crossStar261 {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (m : ℕ) :
    knormPow259 (crossStar261 A B) (m + 1)
      = (((Fintype.card G : ℝ) ^ m)
          * (∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1)))
        / ((((A.card : ℝ) * (B.card : ℝ))) ^ (m + 1)) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hBne := cardA_ne259 hB
  have hpowc : (((Fintype.card G : ℝ) / ((A.card : ℝ) * (B.card : ℝ)))) ^ (m + 1)
      = (Fintype.card G : ℝ) ^ (m + 1)
        / ((((A.card : ℝ) * (B.card : ℝ))) ^ (m + 1)) := by
    rw [div_pow]
  have hterm : ∀ x : G, |crossStar261 A B x| ^ (m + 1)
      = ((((Fintype.card G : ℝ) / ((A.card : ℝ) * (B.card : ℝ)))) ^ (m + 1))
        * (((rMinusAB261 B A x : ℝ)) ^ (m + 1)) := by
    intro x
    rw [abs_of_nonneg (crossStar261_nonneg hA hB x), crossStar_eq261 hA hB x, mul_pow]
  unfold knormPow259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, hpowc,
    pow_succ]
  have hne : ((((A.card : ℝ) * (B.card : ℝ))) ^ (m + 1)) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hAne hBne)
  field_simp

/-- **Translation identity for the `A'` size bound** (paper,
just after Lemma 4.7): `¼·δ_A^{m+1}‖A⋆B‖_{m+1}^{m+1}
 = (¼·(Σ_x R_{B,A}^-(x)^{m+1})/|B|^{m+1})/|G|`, `δ_A = |A|/|G|`. -/
theorem quarter_deltaA_knormPow261 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (m : ℕ) :
    (1 / 4 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        * knormPow259 (crossStar261 A B) (m + 1)
      = ((1 / 4 : ℝ) * (∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1))
          / ((B.card : ℝ) ^ (m + 1))) / (Fintype.card G : ℝ) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hBne := cardA_ne259 hB
  have hGpow : (Fintype.card G : ℝ) ^ (m + 1)
      = (Fintype.card G : ℝ) ^ m * (Fintype.card G : ℝ) := pow_succ _ _
  rw [knormPow_crossStar261 hA hB m, div_pow, hGpow, mul_pow]
  have h1 : ((A.card : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ hAne
  have h2 : ((B.card : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ hBne
  have h3 : (Fintype.card G : ℝ) ^ m ≠ 0 := pow_ne_zero _ hNne
  field_simp

/-- **Translation identity for the `B'` size bound**:
`¼·δ_B^{m+1}‖A⋆B‖_{m+1}^{m+1}
 = (¼·(Σ_x R_{B,A}^-(x)^{m+1})/|A|^{m+1})/|G|`. -/
theorem quarter_deltaB_knormPow261 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (m : ℕ) :
    (1 / 4 : ℝ) * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        * knormPow259 (crossStar261 A B) (m + 1)
      = ((1 / 4 : ℝ) * (∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1))
          / ((A.card : ℝ) ^ (m + 1))) / (Fintype.card G : ℝ) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hBne := cardA_ne259 hB
  have hGpow : (Fintype.card G : ℝ) ^ (m + 1)
      = (Fintype.card G : ℝ) ^ m * (Fintype.card G : ℝ) := pow_succ _ _
  rw [knormPow_crossStar261 hA hB m, div_pow, hGpow, mul_pow]
  have h1 : ((A.card : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ hAne
  have h2 : ((B.card : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ hBne
  have h3 : (Fintype.card G : ℝ) ^ m ≠ 0 := pow_ne_zero _ hNne
  field_simp

/-- **`‖A⋆B‖_k ≥ 1`** (so `‖A⋆B‖_k^k ≥ 1`): `k`-norm monotonicity
(Sub278 `knorm259_mono260`) from `1 ≤ m+1`, with
`‖A⋆B‖_1 = 𝔼(A⋆B) = 1`. Supplies the second size inequalities in
Lemma 4.9 (`¼δ^k‖A⋆B‖_k^k ≥ ¼δ^k`). -/
theorem one_le_knormPow_crossStar261 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (m : ℕ) :
    1 ≤ knormPow259 (crossStar261 A B) (m + 1) := by
  classical
  have hpow1 : knormPow259 (crossStar261 A B) 1 = 1 := by
    calc knormPow259 (crossStar261 A B) 1
        = expectReal259 (crossStar261 A B) := by
          unfold knormPow259 expectReal259
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          show |crossStar261 A B x| ^ 1 = crossStar261 A B x
          rw [pow_one, abs_of_nonneg (crossStar261_nonneg hA hB x)]
      _ = 1 := expect_crossStar261 hA hB
  have hnorm1 : knorm259 (crossStar261 A B) 1 = 1 := by
    unfold knorm259
    rw [hpow1]
    simp
  have hmono := knorm259_mono260 (crossStar261 A B)
    (show 0 < 1 by norm_num) (show 1 ≤ m + 1 by omega)
  rw [hnorm1] at hmono
  have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hmono (m + 1)
  rw [knorm259_pow _ _ (show m + 1 ≠ 0 by omega)] at hpow
  simpa using hpow

/-- **Wedge inner product in counting terms**:
`⟨(A⋆B)^{∧k}, f⟩ = (Σ_x R_{B,A}^-(x)^k f(x))/(Σ_x R_{B,A}^-(x)^k)`
at `k = m+1` (cross form of Sub270 `innerExp_wedgePow_starDens259`). -/
theorem innerExp_wedgePow_crossStar261 {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (m : ℕ) (f : G → ℝ) :
    innerExp259 (wedgePow259 (crossStar261 A B) (m + 1)) f
      = (∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1) * f x)
        / (∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1)) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hBne := cardA_ne259 hB
  have hSpos : 0 < ∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1) :=
    sum_pow_rMinusAB_pos261 B A hB hA m
  have hSne : (∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1)) ≠ 0 :=
    ne_of_gt hSpos
  have hknormpow : (knorm259 (crossStar261 A B) (m + 1)) ^ (m + 1)
      = knormPow259 (crossStar261 A B) (m + 1) :=
    knorm259_pow _ _ (by simp)
  have hpowc : (((Fintype.card G : ℝ) / ((A.card : ℝ) * (B.card : ℝ)))) ^ (m + 1)
      = (Fintype.card G : ℝ) ^ (m + 1)
        / ((((A.card : ℝ) * (B.card : ℝ))) ^ (m + 1)) := by
    rw [div_pow]
  have hwedge : ∀ x : G,
      wedgePow259 (crossStar261 A B) (m + 1) x
        = (Fintype.card G : ℝ)
          * (((rMinusAB261 B A x : ℝ)) ^ (m + 1))
          / (∑ y : G, ((rMinusAB261 B A y : ℝ)) ^ (m + 1)) := by
    intro x
    unfold wedgePow259
    rw [div_pow, hknormpow, knormPow_crossStar261 hA hB m,
      crossStar_eq261 hA hB x, mul_pow, hpowc, pow_succ]
    have hne : ((((A.card : ℝ) * (B.card : ℝ))) ^ (m + 1)) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero hAne hBne)
    have hNm : (Fintype.card G : ℝ) ^ m ≠ 0 := pow_ne_zero _ hNne
    field_simp
  have hterm : ∀ x : G,
      wedgePow259 (crossStar261 A B) (m + 1) x * f x
        = (((Fintype.card G : ℝ))
            / (∑ y : G, ((rMinusAB261 B A y : ℝ)) ^ (m + 1)))
          * (((rMinusAB261 B A x : ℝ)) ^ (m + 1) * f x) := by
    intro x
    rw [hwedge x]
    ring
  unfold innerExp259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
  field_simp

/-- **Reflection twist**: `Σ_x R_{A,B}^-(x)^k f(-x)
 = Σ_x R_{B,A}^-(x)^k f(x)` (reindex `x ↦ -x` +
`R_{B,A}^-(x) = R_{A,B}^-(-x)`). This is the sign conversion
between Lemma 4.7 (`f(a-b)`, `R_{A,B}^-`) and Lemma 4.9
(`⟨A'⋆B', f⟩` with `f(b-a)`, `R_{B,A}^-`). -/
theorem sum_rMinusAB_weighted_neg261 (A B : Finset G) (m : ℕ) (f : G → ℝ) :
    (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f (-x))
      = ∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1) * f x := by
  classical
  have hswap : ∀ x : G, rMinusAB261 B A x = rMinusAB261 A B (-x) :=
    fun x => (rMinusAB261_neg261 A B x).symm
  calc (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f (-x))
      = ∑ x : G, ((rMinusAB261 A B (-x) : ℝ)) ^ (m + 1) * f x := by
        have h := Equiv.sum_comp (Equiv.neg G)
          (fun x => ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f (-x))
        simpa using h.symm
    _ = ∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1) * f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hswap x]

/-- Reflection invariance of the total cross energy:
`Σ_x R_{A,B}^-(x)^{m+1} = Σ_x R_{B,A}^-(x)^{m+1}`. -/
theorem sum_rMinusAB_pow_eq261 (A B : Finset G) (m : ℕ) :
    (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1))
      = ∑ x : G, ((rMinusAB261 B A x : ℝ)) ^ (m + 1) := by
  have h := sum_rMinusAB_weighted_neg261 A B m (fun _ => (1 : ℝ))
  simpa using h

/-! ## §5. KM Lemma 4.9 (density form) -/

/-- **KM Lemma 4.9 (sifting general convolutions, density form) at
general `k = m+1`**: some tuple `s` gives sifted
`A'(s) ⊆ A`, `B'(s) ⊆ B` (same `s`) with
`⟨A'(s)⋆B'(s), f⟩ ≤ 2·⟨(A⋆B)^{∧(m+1)}, f⟩` and
`|A'(s)|/|G| ≥ ¼·δ_A^{m+1}·‖A⋆B‖_{m+1}^{m+1} ≥ ¼·δ_A^{m+1}`,
`|B'(s)|/|G| ≥ ¼·δ_B^{m+1}·‖A⋆B‖_{m+1}^{m+1} ≥ ¼·δ_B^{m+1}`,
`δ_A = |A|/|G|`, `δ_B = |B|/|G|` (norm powers are `knormPow259`).
Proof: Lemma 4.7 at `x ↦ f(-x)`, converted by
`innerExp_crossStar261`, `innerExp_wedgePow_crossStar261`,
`sum_rMinusAB_weighted_neg261`, `quarter_deltaA/B_knormPow261`,
`one_le_knormPow_crossStar261`. -/
theorem lemma49_density_gen261 (A B : Finset G) (hA : A.Nonempty)
    (hB : B.Nonempty) (m : ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Fin m → G,
      siftSetGen258 A s ⊆ A ∧ siftSetGen258 B s ⊆ B
      ∧ innerExp259 (crossStar261 (siftSetGen258 A s) (siftSetGen258 B s)) f
          ≤ 2 * innerExp259 (wedgePow259 (crossStar261 A B) (m + 1)) f
      ∧ (1 / 4 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
          * knormPow259 (crossStar261 A B) (m + 1)
        ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 4 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 4 : ℝ)
          * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
          * knormPow259 (crossStar261 A B) (m + 1)
        ≤ ((siftSetGen258 B s).card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 4 : ℝ)
          * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        ≤ ((siftSetGen258 B s).card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨s, hsubA, hsubB, hwcount, hsizeAcount, hsizeBcount⟩ :=
    lemma47_counting_gen261 A B hA hB m (fun x => f (-x)) (fun x => hf (-x))
  have hNpos := cardG_posR259 (G := G)
  have hSpos : 0 < ∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) :=
    sum_pow_rMinusAB_pos261 A B hA hB m
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) := cardA_posR259 hA
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) := cardA_posR259 hB
  -- The sifted sets are nonempty (their counting size bounds are positive).
  have hA' : (siftSetGen258 A s).Nonempty := by
    have hpos : (0 : ℝ) < (1 / 4 : ℝ)
        * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1))
        / ((B.card : ℝ) ^ (m + 1)) :=
      div_pos (mul_pos (by norm_num) hSpos) (pow_pos hBcardpos _)
    have hcpos : (0 : ℝ) < ((siftSetGen258 A s).card : ℝ) :=
      lt_of_lt_of_le hpos hsizeAcount
    exact Finset.card_pos.mp (by exact_mod_cast hcpos)
  have hB' : (siftSetGen258 B s).Nonempty := by
    have hpos : (0 : ℝ) < (1 / 4 : ℝ)
        * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1))
        / ((A.card : ℝ) ^ (m + 1)) :=
      div_pos (mul_pos (by norm_num) hSpos) (pow_pos hAcardpos _)
    have hcpos : (0 : ℝ) < ((siftSetGen258 B s).card : ℝ) :=
      lt_of_lt_of_le hpos hsizeBcount
    exact Finset.card_pos.mp (by exact_mod_cast hcpos)
  have htwistS := sum_rMinusAB_pow_eq261 A B m
  -- Size bounds in density form.
  have hsizeA_density : (1 / 4 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        * knormPow259 (crossStar261 A B) (m + 1)
      ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ) := by
    rw [quarter_deltaA_knormPow261 hA hB m, ← htwistS]
    exact (div_le_div_iff_of_pos_right hNpos).mpr hsizeAcount
  have hsizeB_density : (1 / 4 : ℝ)
        * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        * knormPow259 (crossStar261 A B) (m + 1)
      ≤ ((siftSetGen258 B s).card : ℝ) / (Fintype.card G : ℝ) := by
    rw [quarter_deltaB_knormPow261 hA hB m, ← htwistS]
    exact (div_le_div_iff_of_pos_right hNpos).mpr hsizeBcount
  have hKge := one_le_knormPow_crossStar261 hA hB m
  have hsizeA_plain : (1 / 4 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
      ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ) := by
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1)) := by positivity
    have hle : (1 / 4 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1)) * 1
        ≤ (1 / 4 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
          * knormPow259 (crossStar261 A B) (m + 1) :=
      mul_le_mul_of_nonneg_left hKge hnn
    exact le_trans (by simpa using hle) hsizeA_density
  have hsizeB_plain : (1 / 4 : ℝ)
        * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
      ≤ ((siftSetGen258 B s).card : ℝ) / (Fintype.card G : ℝ) := by
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ)
        * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1)) := by positivity
    have hle : (1 / 4 : ℝ)
          * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1)) * 1
        ≤ (1 / 4 : ℝ)
          * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
          * knormPow259 (crossStar261 A B) (m + 1) :=
      mul_le_mul_of_nonneg_left hKge hnn
    exact le_trans (by simpa using hle) hsizeB_density
  refine ⟨s, hsubA, hsubB, ?_, hsizeA_density, hsizeA_plain,
    hsizeB_density, hsizeB_plain⟩
  -- Weight bound: convert both inner products to counting form,
  -- using Lemma 4.7 at `x ↦ f(-x)`.
  have hnumEq : (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (b - a))
      = ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (-(a - b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [neg_sub]
  calc innerExp259 (crossStar261 (siftSetGen258 A s) (siftSetGen258 B s)) f
      = (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 B s, f (-(a - b)))
        / (((siftSetGen258 A s).card : ℝ) * ((siftSetGen258 B s).card : ℝ)) := by
        rw [innerExp_crossStar261 hA' hB' f, hnumEq]
    _ ≤ 2 * (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1) * f (-x))
        / (∑ x : G, ((rMinusAB261 A B x : ℝ)) ^ (m + 1)) :=
        hwcount
    _ = 2 * innerExp259 (wedgePow259 (crossStar261 A B) (m + 1)) f := by
        rw [sum_rMinusAB_weighted_neg261 A B m f, htwistS,
          innerExp_wedgePow_crossStar261 hA hB m f, mul_div_assoc]

/-- **KM Lemma 4.9 (density form), paper's `k ≥ 2` shape**: for
finite abelian `G`, `A B ⊆ G` nonempty with `|A| = δ_A|G|`,
`|B| = δ_B|G|`, `f ≥ 0` and `k ≥ 2`, there are `A' ⊆ A`, `B' ⊆ B`
with `⟨A'⋆B', f⟩ ≤ 2·⟨(A⋆B)^{∧k}, f⟩` and
`|A'|/|G| ≥ ¼·δ_A^k·‖A⋆B‖_k^k ≥ ¼·δ_A^k`,
`|B'|/|G| ≥ ¼·δ_B^k·‖A⋆B‖_k^k ≥ ¼·δ_B^k`. -/
theorem lemma49_density261 (A B : Finset G) (hA : A.Nonempty)
    (hB : B.Nonempty) (k : ℕ) (hk : 2 ≤ k) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ A' B' : Finset G, A' ⊆ A ∧ B' ⊆ B
      ∧ innerExp259 (crossStar261 A' B') f
          ≤ 2 * innerExp259 (wedgePow259 (crossStar261 A B) k) f
      ∧ (1 / 4 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ k)
          * knormPow259 (crossStar261 A B) k
        ≤ (A'.card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 4 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ k)
        ≤ (A'.card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 4 : ℝ)
          * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ k)
          * knormPow259 (crossStar261 A B) k
        ≤ (B'.card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 4 : ℝ)
          * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ k)
        ≤ (B'.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨s, hsubA, hsubB, hw, hsizeA, hsizeA2, hsizeB, hsizeB2⟩ :=
    lemma49_density_gen261 A B hA hB (k - 1) f hf
  have hk_eq : k - 1 + 1 = k := by omega
  refine ⟨siftSetGen258 A s, siftSetGen258 B s, hsubA, hsubB, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hk_eq] using hw
  · simpa [hk_eq] using hsizeA
  · simpa [hk_eq] using hsizeA2
  · simpa [hk_eq] using hsizeB
  · simpa [hk_eq] using hsizeB2

end Erdos787Analytic.Sub280Km47

#print axioms Erdos787Analytic.Sub280Km47.rMinusAB261_neg261
#print axioms Erdos787Analytic.Sub280Km47.count_siftAB261
#print axioms Erdos787Analytic.Sub280Km47.count_siftGenAB261
#print axioms Erdos787Analytic.Sub280Km47.sum_sift_weighted_AB261
#print axioms Erdos787Analytic.Sub280Km47.sum_card_mul_siftAB261
#print axioms Erdos787Analytic.Sub280Km47.sum_pow_rMinusAB_pos261
#print axioms Erdos787Analytic.Sub280Km47.lemma47_counting_gen261
#print axioms Erdos787Analytic.Sub280Km47.lemma47_counting261
#print axioms Erdos787Analytic.Sub280Km47.crossStar_eq261
#print axioms Erdos787Analytic.Sub280Km47.innerExp_crossStar261
#print axioms Erdos787Analytic.Sub280Km47.expect_crossStar261
#print axioms Erdos787Analytic.Sub280Km47.knormPow_crossStar261
#print axioms Erdos787Analytic.Sub280Km47.quarter_deltaA_knormPow261
#print axioms Erdos787Analytic.Sub280Km47.quarter_deltaB_knormPow261
#print axioms Erdos787Analytic.Sub280Km47.one_le_knormPow_crossStar261
#print axioms Erdos787Analytic.Sub280Km47.innerExp_wedgePow_crossStar261
#print axioms Erdos787Analytic.Sub280Km47.sum_rMinusAB_weighted_neg261
#print axioms Erdos787Analytic.Sub280Km47.lemma49_density_gen261
#print axioms Erdos787Analytic.Sub280Km47.lemma49_density261
