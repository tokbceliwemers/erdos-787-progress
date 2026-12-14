import Erdos787Analytic.Sub282Km58
import Erdos787Analytic.Sub270Km44

/-!
# Sub262: KM Lemma 4.11 (local sifting) and Corollary 4.13 (§4.3)

Scratch only: `C:\Temp\opencode\sub262_km411.lean` (+ report
`C:\Temp\opencode\sub262_km411.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub262_km411.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §4.3 "Local variants"
(verbatim statements in the report). This file formalizes, over a general
finite abelian group, with tuple length = exponent `m` (paper: `k ≥ 1`,
tuple `s ∈ G^k`, exponent `k`):

* **KM Lemma 4.11 (counting form, paper exact)** `lemma411_counting_gen262`
  at general `m`, and `lemma411_counting262` in the paper's `k ≥ 1` shape:
  for `f ≥ 0` there is a tuple `s` whose local sifted sets
  `B'(s) = B ∩ ⋂_j (A - s_j)`, `C'(s) = C ∩ ⋂_j (s_j - A)`
  (`siftB262`/`siftC262`) satisfy
  `1/(|B'||C'|) Σ_{b∈B',c∈C'} f(b+c)
   ≤ 2·(Σ_x R_{B,C}(x) R_A⁻(x)^k f(x))/(Σ_x R_{B,C}(x) R_A⁻(x)^k)`
  and `|B'||C'| ≥ ½·(Σ_x R_{B,C}(x) R_A⁻(x)^k)/|G|^k`,
  where `R_{B,C}(x) = #{b∈B,c∈C : b+c=x}` (`rSum262`) and
  `R_A⁻` is Sub241's `rMinus241`. Proof (paper): the local weighted
  sifting identity `sum_sift_weighted_loc262`
  (`Σ_s Φ_f(s) = Σ_x R_{B,C}(x) R_A⁻(x)^m f(x)`, via the per-coordinate
  count `count_siftLoc262`: `#{t : b+t, t-c ∈ A} = R_A⁻(b+c)`), then
  Proposition 4.1(ii) (`weighted_pigeonhole_half262`, derived from
  Sub270's Proposition 4.8(iv) `weighted_pigeonhole_subset259` at
  `τ = 1/2` applied to `{s : Φ_1(s) ≥ μ/2}`, `μ` the tuple-average of
  `Φ_1`). Degenerate case `Σ Φ_1 = 0` (possible for nonempty `A,B,C`,
  e.g. `A={0},B=C={1}` in `ℤ/5` at `m ≥ 1`): handled separately, both
  sides are `0` in Lean's division convention — the paper tacitly
  assumes the denominator is positive (its weighted pigeonhole (ii)
  needs `Σ h > 0`); flagged in the report.

* **KM Lemma 4.11 (density form)** `lemma411_density262`: under
  `0 < ‖A⋆A‖_{m,B*C}^m` (Sub282's `knormPowLoc261`, i.e. Def. 4.12's
  weighted norm power — reused, not duplicated), the same `s` gives
  `⟨B'(s)*C'(s), f⟩ ≤ 2·⟨B*C, (A⋆A)^m f⟩/‖A⋆A‖_{m,B*C}^m`
  (`innerExp259 (convDens262 B' C') f`, `convDens262` = paper `B*C`
  via Sub276's `convR260` at subset densities), via the conversions
  `sum_rSum_pow_mul_eq262` / `sum_rSum_pow_eq262`.

* **KM Definition 4.12** is Sub282's `locExpect261`/`knormLoc261`
  (`weightedNorm412262` restates the definition), reused verbatim.

* **KM Corollary 4.13** `cor413_local_witness262`: if
  `‖A⋆A‖_{k,B*C} ≥ 1+2ε` (`ε ∈ [0,1]`, `|A| = 2^{-d}|G|`) and `k' ≥ k`,
  the sublevel indicator `f = 𝟙(A⋆A ≤ 1+ε)` admits `B',C'` with
  `⟨B'*C', f⟩ ≤ 2·((1+ε)/(1+2ε))^{k'} ≤ 2·2^{-εk'/2}` and
  `|B'||C'|/(|B||C|) ≥ ½·2^{-2dk'}` (hence also each of
  `|B'|/|B|`, `|C'|/|C|` is `≥ ½·2^{-2dk'}`: the other ratio is `≤ 1`).
  Proof: Lemma 4.11 at `k'`, monotonicity of weighted norms
  (`k ≤ k'`, Sub282 `eps_pow_le_knormPowLoc261_of_le`), and
  `((1+ε)/(1+2ε)) ≤ 2^{-ε/2}` (`ratio_le_two_pow_neg262`, via
  `2^{ε/2} ≤ 1+ε/2` two-point convexity of `exp`).
  Paper slips corrected here (see report): the proof's last display
  writes `2^{-dk'}` where its own algebra (and the statement) give
  `2^{-2dk'}`; the proof mixes `k`/`k'` in the first display
  (Lemma 4.11 must be applied at `k'` throughout).

Nothing here proves or discharges `KMInput230` (Sub230).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub241KMFormal
open Erdos787Analytic.Sub266KmSpectral
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58

namespace Erdos787Analytic.Sub284Km411

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Definitions: `R_{B,C}`, local sifted sets -/

/-- **Sum representation count** `R_{B,C}(x) = #{(b,c) ∈ B × C : b + c = x}`
(KM §4.3, Lemma 4.11). -/
def rSum262 (B C : Finset G) (x : G) : ℕ :=
  ((B ×ˢ C).filter (fun p => p.1 + p.2 = x)).card

/-- **Local sifted set `B'(s) = B ∩ ⋂_j (A - s_j)`** (KM Lemma 4.11):
`b ∈ B'(s) ↔ b ∈ B ∧ ∀ j, b + s_j ∈ A` (since `b ∈ A - s_j ↔ b + s_j ∈ A`). -/
def siftB262 (A B : Finset G) {m : ℕ} (s : Fin m → G) : Finset G :=
  B.filter (fun b => ∀ j, b + s j ∈ A)

/-- **Local sifted set `C'(s) = C ∩ ⋂_j (s_j - A)`** (KM Lemma 4.11):
`c ∈ C'(s) ↔ c ∈ C ∧ ∀ j, s_j - c ∈ A`. -/
def siftC262 (A C : Finset G) {m : ℕ} (s : Fin m → G) : Finset G :=
  C.filter (fun c => ∀ j, s j - c ∈ A)

theorem mem_siftB262 {A B : Finset G} {m : ℕ} {s : Fin m → G} {b : G} :
    b ∈ siftB262 A B s ↔ b ∈ B ∧ ∀ j, b + s j ∈ A := by
  simp [siftB262]

theorem mem_siftC262 {A C : Finset G} {m : ℕ} {s : Fin m → G} {c : G} :
    c ∈ siftC262 A C s ↔ c ∈ C ∧ ∀ j, s j - c ∈ A := by
  simp [siftC262]

theorem siftB262_subset (A B : Finset G) {m : ℕ} (s : Fin m → G) :
    siftB262 A B s ⊆ B := Finset.filter_subset _ _

theorem siftC262_subset (A C : Finset G) {m : ℕ} (s : Fin m → G) :
    siftC262 A C s ⊆ C := Finset.filter_subset _ _

/-! ## §1. Per-coordinate and tuple counts -/

/-- **Per-coordinate local count**: for fixed `b c`,
`#{t : b + t ∈ A ∧ t - c ∈ A} = R_A⁻(b + c)` (bijection
`t ↦ (b + t, t - c)`; this is the `R_A⁻(b+c) = |(A-b) ∩ (A+c)|`
step of the paper's Lemma 4.11 proof, in `t`-coordinates). -/
theorem count_siftLoc262 (A : Finset G) (b c : G) :
    (∑ t : G, (if b + t ∈ A ∧ t - c ∈ A then (1 : ℕ) else 0))
      = rMinus241 A (b + c) := by
  classical
  rw [← Finset.card_filter]
  show (Finset.univ.filter (fun t => b + t ∈ A ∧ t - c ∈ A)).card
    = rMinus241 A (b + c)
  unfold rMinus241
  apply Finset.card_bij (fun t _ => (b + t, t - c))
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨ht'.1, ht'.2⟩, ?_⟩
    have : (b + t) - (t - c) = b + c := by abel
    exact this
  · intro t _ u _ htu
    have h1 := congrArg Prod.fst htu
    simp only at h1
    have h := congrArg (fun y => y - b) h1
    simpa using h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp'.1
    have hdiff : p.1 - p.2 = b + c := hp'.2
    refine ⟨p.1 - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · have heq : b + (p.1 - b) = p.1 := by abel
      rw [heq]; exact hp1
    · have heq : (p.1 - b) - c = p.2 := by
        have h : p.2 = p.1 - (b + c) := by rw [← hdiff]; abel
        rw [h]; abel
      rw [heq]; exact hp2
    · have e1 : b + (p.1 - b) = p.1 := by abel
      have e2 : (p.1 - b) - c = p.2 := by
        have h : p.2 = p.1 - (b + c) := by rw [← hdiff]; abel
        rw [h]; abel
      exact Prod.ext e1 e2

/-- **Tuple local count, general exponent `m`**: for fixed `b c`,
`#{s : b,c locally sifted by s} = R_A⁻(b+c)^m` (indicator factorizes
over coordinates; Sub266 `ite_and_forall_eq_prod258`, `sum_prod_pi258`). -/
theorem count_siftGenLoc262 (A : Finset G) (m : ℕ) (b c : G) :
    (∑ s : Fin m → G, (if (∀ j, b + s j ∈ A) ∧ (∀ j, s j - c ∈ A)
        then (1 : ℕ) else 0))
      = (rMinus241 A (b + c)) ^ m := by
  classical
  calc (∑ s : Fin m → G, (if (∀ j, b + s j ∈ A) ∧ (∀ j, s j - c ∈ A)
          then (1 : ℕ) else 0))
      = ∑ s : Fin m → G, ∏ j,
          (if b + s j ∈ A ∧ s j - c ∈ A then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun s _ =>
          ite_and_forall_eq_prod258 (fun j => b + s j ∈ A)
            (fun j => s j - c ∈ A)
    _ = ∏ j : Fin m, ∑ t : G,
          (if b + t ∈ A ∧ t - c ∈ A then (1 : ℕ) else 0) :=
        sum_prod_pi258 (fun _j t => if b + t ∈ A ∧ t - c ∈ A then (1 : ℕ) else 0)
    _ = ∏ _j : Fin m, rMinus241 A (b + c) :=
        Finset.prod_congr rfl fun j _ => count_siftLoc262 A b c
    _ = (rMinus241 A (b + c)) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## §2. Local weighted sifting identity (`Φ_f` sums) -/

/-- **KM Lemma 4.11 identity**: `Σ_s Σ_{b∈B'(s)} Σ_{c∈C'(s)} f(b+c)
= Σ_x R_{B,C}(x)·R_A⁻(x)^m·f(x)` (paper proof, first display, at
exponent `m`). Proof: expand the sifted sets, swap sums, inner
`s`-count is `count_siftGenLoc262`, then group pairs by `x = b+c`. -/
theorem sum_sift_weighted_loc262 (A B C : Finset G) (m : ℕ) (f : G → ℝ) :
    (∑ s : Fin m → G, ∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
      = ∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x := by
  classical
  have hsqf : ∀ s : Fin m → G,
      (∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
        = ∑ b ∈ B, ∑ c ∈ C,
            (if (∀ j, b + s j ∈ A) ∧ (∀ j, s j - c ∈ A) then f (b + c) else 0) := by
    intro s
    simp only [siftB262, siftC262, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : ∀ j, b + s j ∈ A
    · rw [if_pos hb]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : ∀ j, s j - c ∈ A <;> simp [hb, hc]
    · simp [hb]
  calc (∑ s : Fin m → G, ∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
      = ∑ b ∈ B, ∑ c ∈ C, ((rMinus241 A (b + c) : ℝ)) ^ m * f (b + c) := by
        rw [Finset.sum_congr rfl (fun s _ => hsqf s), Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hterm : ∀ s : Fin m → G,
            (if (∀ j, b + s j ∈ A) ∧ (∀ j, s j - c ∈ A) then f (b + c) else (0 : ℝ))
              = (if (∀ j, b + s j ∈ A) ∧ (∀ j, s j - c ∈ A) then (1 : ℝ) else 0)
                * f (b + c) := by
          intro s
          by_cases hs : (∀ j, b + s j ∈ A) ∧ (∀ j, s j - c ∈ A) <;> simp [hs]
        rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.sum_mul]
        have hc := count_siftGenLoc262 A m b c
        have hcR : ((∑ s : Fin m → G,
              (if (∀ j, b + s j ∈ A) ∧ (∀ j, s j - c ∈ A) then (1 : ℕ) else 0) : ℕ) : ℝ)
            = ((rMinus241 A (b + c) : ℝ)) ^ m := by
          exact_mod_cast hc
        rw [Nat.cast_sum] at hcR
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcR
        rw [hcR]
    _ = ∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x := by
        rw [← Finset.sum_product']
        calc (∑ p ∈ B ×ˢ C, ((rMinus241 A (p.1 + p.2) : ℝ)) ^ m * f (p.1 + p.2))
            = ∑ x : G, ∑ p ∈ (B ×ˢ C).filter (fun p => p.1 + p.2 = x),
                ((rMinus241 A (p.1 + p.2) : ℝ)) ^ m * f (p.1 + p.2) :=
              (Finset.sum_fiberwise_of_maps_to
                (g := fun p : G × G => p.1 + p.2)
                (s := B ×ˢ C) (t := Finset.univ)
                (fun p _ => Finset.mem_univ _)
                (fun p => ((rMinus241 A (p.1 + p.2) : ℝ)) ^ m * f (p.1 + p.2))).symm
          _ = ∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hconst : ∀ p ∈ (B ×ˢ C).filter (fun p => p.1 + p.2 = x),
                  ((rMinus241 A (p.1 + p.2) : ℝ)) ^ m * f (p.1 + p.2)
                    = ((rMinus241 A x : ℝ)) ^ m * f x := by
                intro p hp
                rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              have hfib : ((B ×ˢ C).filter (fun p => p.1 + p.2 = x)).card
                  = rSum262 B C x := rfl
              rw [hfib]
              ring

/-- **Local `Φ_1` identity** (`f ≡ 1` case):
`Σ_s |B'(s)|·|C'(s)| = Σ_x R_{B,C}(x)·R_A⁻(x)^m`. -/
theorem sum_card_mul_siftLoc262 (A B C : Finset G) (m : ℕ) :
    (∑ s : Fin m → G, ((siftB262 A B s).card : ℝ)
        * ((siftC262 A C s).card : ℝ))
      = ∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m := by
  classical
  have h := sum_sift_weighted_loc262 A B C m (fun _ => (1 : ℝ))
  have hterm : ∀ s : Fin m → G,
      (∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, (1 : ℝ))
        = ((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ) := by
    intro s
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun s _ => hterm s)] at h
  simpa using h

/-! ## §3. KM Proposition 4.1(ii) via Sub270's Proposition 4.8(iv) -/

/-- **KM Proposition 4.1(ii) (weighted pigeonhole with half-average
size)**: for nonnegative `g h` on a nonempty finite type with
`Σ h > 0`, some `j` has `g j ≤ (2η)·h j` (η = `(Σ g)/(Σ h)`) and
`h j ≥ (Σ h)/(2·|ι|)` (= `½μ(h)`). Proof: the large indices
`I = {i : h i ≥ μ/2}` carry `≥ ½ Σ h` (each complement term is
`< μ/2`, so the complement sum is `≤ |ι|·μ/2 = Σ h / 2`); then
Sub270's `weighted_pigeonhole_subset259` (Prop 4.8(iv)) at `τ = 1/2`
on `I`. This is the "variant (ii)" the paper applies in Lemma 4.11. -/
theorem weighted_pigeonhole_half262 {ι : Type*} [Fintype ι] [Nonempty ι]
    (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    (hsum : 0 < ∑ i, h i) :
    ∃ j, g j ≤ (2 * ((∑ i, g i) / (∑ i, h i))) * h j
      ∧ (∑ i, h i) / (2 * (Fintype.card ι : ℝ)) ≤ h j := by
  classical
  set S : ℝ := ∑ i, h i with hSdef
  set μ : ℝ := S / (Fintype.card ι : ℝ) with hμdef
  have hcardposR : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hμnn : 0 ≤ μ := div_nonneg hsum.le hcardposR.le
  set I : Finset ι := Finset.univ.filter (fun i => μ / 2 ≤ h i) with hIdef
  have hlarge : (1 / 2 : ℝ) * (∑ i, h i) ≤ ∑ i ∈ I, h i := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => μ / 2 ≤ h i) h
    have hnot_le : (∑ i ∈ Finset.univ.filter (fun i => ¬ μ / 2 ≤ h i), h i) ≤ S / 2 := by
      calc (∑ i ∈ Finset.univ.filter (fun i => ¬ μ / 2 ≤ h i), h i)
          ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ μ / 2 ≤ h i), μ / 2 :=
            Finset.sum_le_sum fun i hi =>
              le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i : ι, μ / 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => by positivity)
        _ = S / 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμdef]
            have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcardposR
            field_simp
    have hSeq : (∑ i, h i) = S := rfl
    rw [hSeq]
    linarith [hsplit, hnot_le]
  obtain ⟨j, hjI, _hjpos, hjle⟩ := weighted_pigeonhole_subset259
    (Finset.univ : Finset ι) I g h
    (fun i _ => hg i) (fun i _ => hh i) hsum
    (Finset.subset_univ I)
    (show (0 : ℝ) < 1 / 2 by norm_num) hlarge
  have hjhalf : μ / 2 ≤ h j := (Finset.mem_filter.mp hjI).2
  refine ⟨j, ?_, ?_⟩
  · have heq : ((∑ i, g i) / (∑ i, h i)) / (1 / 2 : ℝ)
        = 2 * ((∑ i, g i) / (∑ i, h i)) := by
      field_simp
    rwa [heq] at hjle
  · have heq : μ / 2 = S / (2 * (Fintype.card ι : ℝ)) := by
      rw [hμdef]
      have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcardposR
      field_simp
    rw [← heq]
    exact hjhalf

/-! ## §4. KM Lemma 4.11 (counting form, paper exact) -/

/-- **KM Lemma 4.11 (local sifting, counting) at general exponent `m`**
(paper: `k = m ≥ 1`, tuple `s ∈ G^k`, `Φ_f(s) = Σ_{b∈B'(s),c∈C'(s)} f(b+c)`,
`Φ_1(s) = |B'(s)||C'(s)|`): some tuple `s` gives `B'(s) ⊆ B`, `C'(s) ⊆ C` with
`(Σ_{b,c} f(b+c))/(|B'||C'|) ≤ 2·(Σ_x R_{B,C}(x)R_A⁻(x)^m f(x))
/(Σ_x R_{B,C}(x)R_A⁻(x)^m)` and `½·(Σ_x R_{B,C}(x)R_A⁻(x)^m)/|G|^m ≤ |B'||C'|`.
Proof (paper): `sum_sift_weighted_loc262` + Proposition 4.1(ii)
(`weighted_pigeonhole_half262`) at `g = Φ_f`, `h = Φ_1`
(`μ(h) = (Σ_x R_{B,C}R_A⁻^m)/|G|^m`). The degenerate case
`Σ_x R_{B,C}R_A⁻^m = 0` is split off (both sides `0` in Lean). -/
theorem lemma411_counting_gen262 (A B C : Finset G) (m : ℕ)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Fin m → G,
      siftB262 A B s ⊆ B ∧ siftC262 A C s ⊆ C
      ∧ (∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
          / (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ))
        ≤ 2 * (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x)
          / (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m)
      ∧ (1 / 2 : ℝ)
          * (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m)
          / ((Fintype.card G : ℝ) ^ m)
        ≤ ((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ) := by
  classical
  set S : ℝ := ∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m with hSdef
  set Wtot : ℝ := ∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x
    with hWdef
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hSnn : 0 ≤ S :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hsumPhi1 : (∑ s : Fin m → G, ((siftB262 A B s).card : ℝ)
        * ((siftC262 A C s).card : ℝ)) = S :=
    sum_card_mul_siftLoc262 A B C m
  have hsumPhif : (∑ s : Fin m → G,
        ∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c)) = Wtot :=
    sum_sift_weighted_loc262 A B C m f
  by_cases hSpos : 0 < S
  · -- Nondegenerate case: Proposition 4.1(ii).
    obtain ⟨s, hsle, hge⟩ := weighted_pigeonhole_half262
      (fun s : Fin m → G => ∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
      (fun s : Fin m → G => ((siftB262 A B s).card : ℝ)
        * ((siftC262 A C s).card : ℝ))
      (fun s => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => hf (b + c))
      (fun s => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by rw [hsumPhi1]; exact hSpos)
    rw [hsumPhif, hsumPhi1] at hsle
    have hcardtuple : (Fintype.card (Fin m → G) : ℝ)
        = (Fintype.card G : ℝ) ^ m := by simp
    rw [hsumPhi1, hcardtuple] at hge
    have hsize : (1 / 2 : ℝ) * S / ((Fintype.card G : ℝ) ^ m)
        ≤ ((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ) := by
      have heq : S / (2 * (Fintype.card G : ℝ) ^ m)
          = (1 / 2 : ℝ) * S / ((Fintype.card G : ℝ) ^ m) := by
        have hne : ((Fintype.card G : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (ne_of_gt hNpos)
        field_simp
      rwa [heq] at hge
    have hprodpos : (0 : ℝ) < ((siftB262 A B s).card : ℝ)
        * ((siftC262 A C s).card : ℝ) :=
      lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hSpos) (pow_pos hNpos m)) hsize
    refine ⟨s, siftB262_subset A B s, siftC262_subset A C s, ?_, hsize⟩
    rw [div_le_iff₀ hprodpos]
    have hsle' : (∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
        ≤ (2 * Wtot / S)
          * (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ)) := by
      have heq : (2 : ℝ) * Wtot / S = 2 * (Wtot / S) := by rw [mul_div_assoc]
      rw [heq]
      exact hsle
    exact hsle'
  · -- Degenerate case `S = 0`: every `Φ_1(s) = 0` and `Wtot = 0`.
    have hS0 : S = 0 := le_antisymm (le_of_not_gt hSpos) hSnn
    have hterm0 : ∀ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset G))
        (f := fun x : G => (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m)
        (fun x _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))).mp hS0
      exact fun x => h x (Finset.mem_univ x)
    have hW0 : Wtot = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [hterm0 x]
      simp
    have hPhi0 : ((siftB262 A B (0 : Fin m → G)).card : ℝ)
        * ((siftC262 A C (0 : Fin m → G)).card : ℝ) = 0 := by
      have hsum0 : (∑ s : Fin m → G, ((siftB262 A B s).card : ℝ)
          * ((siftC262 A C s).card : ℝ)) = 0 := by rw [hsumPhi1, hS0]
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset (Fin m → G)))
        (f := fun s : Fin m → G => ((siftB262 A B s).card : ℝ)
          * ((siftC262 A C s).card : ℝ))
        (fun s _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp hsum0
      exact h (0 : Fin m → G) (Finset.mem_univ _)
    have hnum0 : (∑ b ∈ siftB262 A B (0 : Fin m → G),
        ∑ c ∈ siftC262 A C (0 : Fin m → G), f (b + c)) = 0 := by
      rcases mul_eq_zero.mp hPhi0 with hB0 | hC0
      · have hBempty : siftB262 A B (0 : Fin m → G) = ∅ :=
          Finset.card_eq_zero.mp (by exact_mod_cast hB0)
        simp [hBempty]
      · have hCempty : siftC262 A C (0 : Fin m → G) = ∅ :=
          Finset.card_eq_zero.mp (by exact_mod_cast hC0)
        simp [hCempty]
    refine ⟨(0 : Fin m → G), siftB262_subset A B _, siftC262_subset A C _, ?_, ?_⟩
    · rw [hnum0, hW0, hS0]
      simp
    · rw [hS0]
      simp only [mul_zero, zero_div]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **KM Lemma 4.11 (counting form), paper's `k ≥ 1` shape**: for a
finite abelian group `G`, sets `A B C ⊆ G`, `f : G → ℝ≥0` and an integer
`k ≥ 1`, there is `s = (s₁,…,s_k) ∈ G^k` with
`B' = B ∩ (A-s₁) ∩ ⋯ ∩ (A-s_k)`, `C' = C ∩ (s₁-A) ∩ ⋯ ∩ (s_k-A)` satisfying
`1/(|B'||C'|) Σ_{b∈B'}Σ_{c∈C'} f(b+c)
 ≤ 2·(Σ_x R_{B,C}(x)R_A⁻(x)^k f(x))/(Σ_x R_{B,C}(x)R_A⁻(x)^k)` and
`|B'||C'| ≥ ½·(Σ_x R_{B,C}(x)R_A⁻(x)^k)/|G|^k`. -/
theorem lemma411_counting262 (A B C : Finset G) (k : ℕ) (_hk : 1 ≤ k)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Fin k → G,
      siftB262 A B s ⊆ B ∧ siftC262 A C s ⊆ C
      ∧ (∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
          / (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ))
        ≤ 2 * (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ k * f x)
          / (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ k)
      ∧ (1 / 2 : ℝ)
          * (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ k)
          / ((Fintype.card G : ℝ) ^ k)
        ≤ ((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ) :=
  lemma411_counting_gen262 A B C k f hf

/-! ## §5. Convolution density `B*C` and weighted-norm conversions -/

/-- **Paper convolution density of subsets `(B*C)(x) = 𝔼_y B(y)C(x-y)`**
(KM §3.2): Sub276's `convR260` at the subset densities (Sub270
`densR259`). Def. 4.12's weight in Corollary 4.13. -/
noncomputable def convDens262 (B C : Finset G) : G → ℝ :=
  convR260 (densR259 B) (densR259 C)

/-- Count form of the convolution: `#{y : y ∈ B ∧ x-y ∈ C} = R_{B,C}(x)`
(bijection `y ↦ (y, x-y)`). -/
theorem count_sum262 (B C : Finset G) (x : G) :
    (∑ y : G, (if y ∈ B ∧ x - y ∈ C then (1 : ℕ) else 0))
      = rSum262 B C x := by
  classical
  rw [← Finset.card_filter]
  show (Finset.univ.filter (fun y => y ∈ B ∧ x - y ∈ C)).card
    = rSum262 B C x
  unfold rSum262
  apply Finset.card_bij (fun y _ => (y, x - y))
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hy'.1, hy'.2⟩, ?_⟩
    have : y + (x - y) = x := by abel
    exact this
  · intro y _ z _ hyz
    have h1 := congrArg Prod.fst hyz
    simpa using h1
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp'.1
    have hsum : p.1 + p.2 = x := hp'.2
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, ?_⟩, ?_⟩
    · have heq : x - p.1 = p.2 := by rw [← hsum]; abel
      rw [heq]; exact hp2
    · have e2 : x - p.1 = p.2 := by rw [← hsum]; abel
      exact Prod.ext rfl e2

/-- **`(B*C)(x) = (|G|/(|B||C|))·R_{B,C}(x)`** for nonempty `B C`
(convolution analogue of Sub270 `starDens_eq259`). -/
theorem convDens_eq262 {B C : Finset G} (hB : B.Nonempty) (hC : C.Nonempty)
    (x : G) :
    convDens262 B C x
      = ((Fintype.card G : ℝ) / ((B.card : ℝ) * (C.card : ℝ)))
        * (rSum262 B C x : ℝ) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hBne := cardA_ne259 hB
  have hCne := cardA_ne259 hC
  have hc := count_sum262 B C x
  have hcR : (∑ y : G, (if y ∈ B ∧ x - y ∈ C then (1 : ℝ) else 0))
      = (rSum262 B C x : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hc
    simpa using hcast
  have hterm : ∀ y : G, densR259 B y * densR259 C (x - y)
      = (if y ∈ B ∧ x - y ∈ C then (1 : ℝ) else 0)
        * (((Fintype.card G : ℝ) / (B.card : ℝ))
          * ((Fintype.card G : ℝ) / (C.card : ℝ))) := by
    intro y
    by_cases h1 : y ∈ B <;> by_cases h2 : x - y ∈ C
    · have hy : y ∈ B ∧ x - y ∈ C := ⟨h1, h2⟩
      rw [if_pos hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (y ∈ B ∧ x - y ∈ C) := fun h => h2 h.2
      rw [if_neg hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (y ∈ B ∧ x - y ∈ C) := fun h => h1 h.1
      rw [if_neg hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (y ∈ B ∧ x - y ∈ C) := fun h => h1 h.1
      rw [if_neg hy]
      simp [densR259, h1, h2]
  unfold convDens262 convR260 expectReal259
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.sum_mul, hcR]
  field_simp

theorem convDens262_nonneg {B C : Finset G} (hB : B.Nonempty) (hC : C.Nonempty)
    (x : G) :
    0 ≤ convDens262 B C x := by
  rw [convDens_eq262 hB hC x]
  positivity

/-- Grouping sum pairs by sum:
`Σ_x R_{B,C}(x)·f(x) = Σ_{b∈B} Σ_{c∈C} f(b+c)`. -/
theorem sum_rSum_mul262 (B C : Finset G) (f : G → ℝ) :
    (∑ x : G, (rSum262 B C x : ℝ) * f x)
      = ∑ b ∈ B, ∑ c ∈ C, f (b + c) := by
  classical
  calc (∑ x : G, (rSum262 B C x : ℝ) * f x)
      = ∑ x : G, ∑ p ∈ (B ×ˢ C).filter (fun p => p.1 + p.2 = x), f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hfib : ((B ×ˢ C).filter (fun p => p.1 + p.2 = x)).card
            = rSum262 B C x := rfl
        rw [hfib]
    _ = ∑ x : G, ∑ p ∈ (B ×ˢ C).filter (fun p => p.1 + p.2 = x),
          f (p.1 + p.2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ B ×ˢ C, f (p.1 + p.2) :=
        Finset.sum_fiberwise_of_maps_to
          (g := fun p : G × G => p.1 + p.2) (s := B ×ˢ C) (t := Finset.univ)
          (fun p _ => Finset.mem_univ _) (fun p => f (p.1 + p.2))
    _ = ∑ b ∈ B, ∑ c ∈ C, f (b + c) :=
        Finset.sum_product' B C (fun b c => f (b + c))

/-- **Inner product with a convolution density**:
`⟨B*C, f⟩ = (Σ_{b∈B}Σ_{c∈C} f(b+c))/(|B||C|)`. -/
theorem innerExp_convDens262 {B C : Finset G} (hB : B.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) :
    innerExp259 (convDens262 B C) f
      = (∑ b ∈ B, ∑ c ∈ C, f (b + c)) / (((B.card : ℝ) * (C.card : ℝ))) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hBne := cardA_ne259 hB
  have hCne := cardA_ne259 hC
  have hterm : ∀ x : G, convDens262 B C x * f x
      = (((Fintype.card G : ℝ) / ((B.card : ℝ) * (C.card : ℝ))))
        * ((rSum262 B C x : ℝ) * f x) := by
    intro x
    rw [convDens_eq262 hB hC x]
    ring
  unfold innerExp259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum,
    sum_rSum_mul262]
  field_simp

/-- `B*C` is a density function: `𝔼_x (B*C)(x) = 1`. -/
theorem expect_convDens262 {B C : Finset G} (hB : B.Nonempty) (hC : C.Nonempty) :
    expectReal259 (convDens262 B C) = 1 := by
  have h := innerExp_convDens262 hB hC (fun _ => (1 : ℝ))
  have hBne := cardA_ne259 hB
  have hCne := cardA_ne259 hC
  unfold innerExp259 at h
  simp only [mul_one] at h
  have heq : expectReal259 (convDens262 B C)
      = (∑ b ∈ B, ∑ c ∈ C, (1 : ℝ)) / (((B.card : ℝ) * (C.card : ℝ))) := h
  rw [heq]
  have hsum : (∑ b ∈ B, ∑ c ∈ C, (1 : ℝ))
      = ((B.card : ℝ) * (C.card : ℝ)) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  exact div_self (mul_ne_zero hBne hCne)

/-- `B*C` as a KM density (Sub276 `isDensity260`), for nonempty `B C`. -/
theorem isDensity_convDens262 {B C : Finset G} (hB : B.Nonempty)
    (hC : C.Nonempty) :
    isDensity260 (convDens262 B C) :=
  ⟨fun x => convDens262_nonneg hB hC x, expect_convDens262 hB hC⟩

/-- **KM Definition 4.12 (weighted `k`-(semi)norm), restated**:
`‖f‖_{k,W} = ⟨W, |f|^k⟩^{1/k}` is Sub282's `knormLoc261`
(`locExpect261`/`knormPowLoc261` reused, not duplicated). -/
theorem weightedNorm412262 (W f : G → ℝ) (k : ℕ) :
    knormLoc261 W f k
      = (locExpect261 W (fun x => |f x| ^ k)) ^ ((k : ℝ)⁻¹) := rfl

/-- Weighted numerator conversion:
`Σ_x R_{B,C}(x)·R_A⁻(x)^m·f(x)
 = |B||C|·(|A|²/|G|)^m · ⟨B*C, (A⋆A)^m·f⟩`
(the `⟨·⟩` is Sub282's `locExpect261`). Proof: `R_{B,C}` and `R_A⁻`
in density terms (`convDens_eq262`, Sub270 `starDens_eq259`). -/
theorem sum_rSum_pow_mul_eq262 {A B C : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (m : ℕ) (f : G → ℝ) :
    (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x)
      = ((B.card : ℝ) * (C.card : ℝ)
          * (((A.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ^ m))
        * locExpect261 (convDens262 B C)
            (fun x => (starDens259 A x) ^ m * f x) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hBne := cardA_ne259 hB
  have hCne := cardA_ne259 hC
  have hAne := cardA_ne259 hA
  have hrSum_eq : ∀ x : G, (rSum262 B C x : ℝ)
      = (((B.card : ℝ) * (C.card : ℝ)) / (Fintype.card G : ℝ))
        * convDens262 B C x := by
    intro x
    rw [convDens_eq262 hB hC x]
    field_simp
  have hrMinus_eq : ∀ x : G, (rMinus241 A x : ℝ)
      = (((A.card : ℝ) ^ 2) / (Fintype.card G : ℝ)) * starDens259 A x := by
    intro x
    rw [starDens_eq259 hA x]
    field_simp
  have hterm : ∀ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x
      = ((((B.card : ℝ) * (C.card : ℝ)) / (Fintype.card G : ℝ))
          * (((A.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ^ m))
        * (convDens262 B C x * ((starDens259 A x) ^ m * f x)) := by
    intro x
    rw [hrSum_eq x, hrMinus_eq x, mul_pow]
    ring
  calc (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x)
      = ((((B.card : ℝ) * (C.card : ℝ)) / (Fintype.card G : ℝ))
          * (((A.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ^ m))
        * ∑ x : G, convDens262 B C x * ((starDens259 A x) ^ m * f x) := by
        rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
    _ = ((B.card : ℝ) * (C.card : ℝ)
          * (((A.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ^ m))
        * locExpect261 (convDens262 B C)
            (fun x => (starDens259 A x) ^ m * f x) := by
        unfold locExpect261 expectReal259
        field_simp

/-- Denominator conversion (`f ≡ 1` case):
`Σ_x R_{B,C}(x)·R_A⁻(x)^m
 = |B||C|·(|A|²/|G|)^m · ‖A⋆A‖_{m,B*C}^m`
(`‖·‖_{m,B*C}^m` is Sub282's `knormPowLoc261` at `W = B*C`, using
`A⋆A ≥ 0`). -/
theorem sum_rSum_pow_eq262 {A B C : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (m : ℕ) :
    (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m)
      = ((B.card : ℝ) * (C.card : ℝ)
          * (((A.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ^ m))
        * knormPowLoc261 (convDens262 B C) (starDens259 A) m := by
  classical
  have h := sum_rSum_pow_mul_eq262 hA hB hC m (fun _ => (1 : ℝ))
  have hloc : locExpect261 (convDens262 B C)
        (fun x => (starDens259 A x) ^ m * (1 : ℝ))
      = knormPowLoc261 (convDens262 B C) (starDens259 A) m := by
    unfold knormPowLoc261
    congr 1
    funext x
    rw [mul_one, abs_of_nonneg (starDens259_nonneg hA x)]
  rw [hloc] at h
  simpa using h

/-! ## §6. KM Lemma 4.11 (density form) -/

/-- **KM Lemma 4.11 (local sifting, density form) at exponent `m`**:
under `0 < ‖A⋆A‖_{m,B*C}^m` (Def. 4.12, Sub282), some tuple `s` gives
`B'(s) ⊆ B`, `C'(s) ⊆ C` with
`⟨B'(s)*C'(s), f⟩ ≤ 2·⟨B*C, (A⋆A)^m·f⟩/‖A⋆A‖_{m,B*C}^m`
and the counting size bound of Lemma 4.11. Proof: counting Lemma 4.11
+ `sum_rSum_pow_mul_eq262`/`sum_rSum_pow_eq262` (the common factor
`|B||C|(|A|²/|G|)^m > 0` cancels in the ratio). -/
theorem lemma411_density262 {A B C : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (m : ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hKpos : 0 < knormPowLoc261 (convDens262 B C) (starDens259 A) m) :
    ∃ s : Fin m → G,
      siftB262 A B s ⊆ B ∧ siftC262 A C s ⊆ C
      ∧ innerExp259 (convDens262 (siftB262 A B s) (siftC262 A C s)) f
          ≤ 2 * (locExpect261 (convDens262 B C)
              (fun x => (starDens259 A x) ^ m * f x)
            / knormPowLoc261 (convDens262 B C) (starDens259 A) m)
      ∧ (1 / 2 : ℝ)
          * (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m)
          / ((Fintype.card G : ℝ) ^ m)
        ≤ ((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hApos : (0 : ℝ) < (A.card : ℝ) := cardA_posR259 hA
  have hBpos : (0 : ℝ) < (B.card : ℝ) := cardA_posR259 hB
  have hCpos : (0 : ℝ) < (C.card : ℝ) := cardA_posR259 hC
  set Ffac : ℝ := (B.card : ℝ) * (C.card : ℝ)
    * (((A.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ^ m) with hFdef
  have hFpos : 0 < Ffac := by
    rw [hFdef]
    positivity
  have hFne : Ffac ≠ 0 := ne_of_gt hFpos
  have hKne : knormPowLoc261 (convDens262 B C) (starDens259 A) m ≠ 0 :=
    ne_of_gt hKpos
  have hSeq : (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m)
      = Ffac * knormPowLoc261 (convDens262 B C) (starDens259 A) m :=
    sum_rSum_pow_eq262 hA hB hC m
  have hWeq : (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x)
      = Ffac * locExpect261 (convDens262 B C)
          (fun x => (starDens259 A x) ^ m * f x) :=
    sum_rSum_pow_mul_eq262 hA hB hC m f
  have hSpos : 0 < ∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m := by
    rw [hSeq]
    exact mul_pos hFpos hKpos
  obtain ⟨s, hsubB, hsubC, hwcount, hsizecount⟩ :=
    lemma411_counting_gen262 A B C m f hf
  have hprodpos : (0 : ℝ) < ((siftB262 A B s).card : ℝ)
      * ((siftC262 A C s).card : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hSpos) (pow_pos hNpos m)) hsizecount
  have hB' : (siftB262 A B s).Nonempty :=
    Finset.card_pos.mp (by
      have h1 : (0 : ℝ) < ((siftB262 A B s).card : ℝ) := by
        by_contra hc
        push_neg at hc
        have h0 : ((siftB262 A B s).card : ℝ) = 0 :=
          le_antisymm hc (Nat.cast_nonneg _)
        rw [h0] at hprodpos
        simp at hprodpos
      exact_mod_cast h1)
  have hC' : (siftC262 A C s).Nonempty :=
    Finset.card_pos.mp (by
      have h1 : (0 : ℝ) < ((siftC262 A C s).card : ℝ) := by
        by_contra hc
        push_neg at hc
        have h0 : ((siftC262 A C s).card : ℝ) = 0 :=
          le_antisymm hc (Nat.cast_nonneg _)
        rw [h0] at hprodpos
        simp at hprodpos
      exact_mod_cast h1)
  refine ⟨s, hsubB, hsubC, ?_, hsizecount⟩
  calc innerExp259 (convDens262 (siftB262 A B s) (siftC262 A C s)) f
      = (∑ b ∈ siftB262 A B s, ∑ c ∈ siftC262 A C s, f (b + c))
          / (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ)) :=
        innerExp_convDens262 hB' hC' f
    _ ≤ 2 * (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m * f x)
          / (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ m) :=
        hwcount
    _ = 2 * (locExpect261 (convDens262 B C)
            (fun x => (starDens259 A x) ^ m * f x)
          / knormPowLoc261 (convDens262 B C) (starDens259 A) m) := by
        rw [hWeq, hSeq]
        field_simp

/-! ## §7. The `2^{-ε/2}` base bound and power algebra -/

/-- `2^{ε/2} ≤ 1 + ε/2` for `ε ∈ [0,1]` (rpow; two-point convexity of
`exp` at `0, log 2` with weights `1-ε/2, ε/2`, as in the tree's
`two_thirds_mul_le_log_one_add` proof pattern). -/
theorem two_pow_half_le262 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (2 : ℝ) ^ (ε / 2) ≤ 1 + ε / 2 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr (by linarith [hε1] : ε / 2 ≤ 1)) (by linarith [hε0] : (0 : ℝ) ≤ ε / 2)
    (by ring : (1 - ε / 2) + ε / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (show (0 : ℝ) < 2 by norm_num)] at hconv
  have heq : (2 : ℝ) ^ (ε / 2) = Real.exp ((ε / 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  linarith [hconv]

/-- **Base bound** `((1+ε)/(1+2ε)) ≤ 2^{-ε/2}` for `ε ∈ [0,1]`
(rpow on the right): `2^{ε/2} ≤ 1+ε/2 ≤ (1+2ε)/(1+ε)`, the second
inequality being `ε² ≤ ε`. The weighted-norm monotonicity exponent
step in Corollary 4.13's `≤ 2·2^{-εk'/2}`. -/
theorem ratio_le_two_pow_neg262 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + ε) / (1 + 2 * ε) ≤ (2 : ℝ) ^ (-(ε / 2)) := by
  have hTpos : (0 : ℝ) < (2 : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hge : 1 + ε / 2 ≤ (1 + 2 * ε) / (1 + ε) := by
    rw [le_div_iff₀ (show (0 : ℝ) < 1 + ε by linarith)]
    have hεε : ε * ε ≤ ε := by
      calc ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε0
        _ = ε := mul_one ε
    have heq : (1 + ε / 2) * (1 + ε) = 1 + 2 * ε - (ε - ε * ε) / 2 := by ring
    rw [heq]
    linarith [hεε]
  have hcomb : (2 : ℝ) ^ (ε / 2) ≤ (1 + 2 * ε) / (1 + ε) :=
    le_trans (two_pow_half_le262 hε0 hε1) hge
  have hinv := inv_anti₀ hTpos hcomb
  rw [inv_div] at hinv
  have hneg : (2 : ℝ) ^ (-(ε / 2)) = ((2 : ℝ) ^ (ε / 2))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [hneg]
  exact hinv

/-- Power algebra: `((a²/N)^m)/N^m = (a/N)^(2m)`. -/
theorem aux_pow262 (a N : ℝ) (m : ℕ) :
    ((a ^ 2) / N) ^ m / (N ^ m) = (a / N) ^ (2 * m) := by
  rw [div_pow, div_pow, div_div, ← pow_mul, ← pow_add]
  congr 2
  ring

/-- `((2^{-d}))^{2k'} = 2^{-2dk'}` (rpow with real exponent `-2dk'` on
the right; `d` real as in the paper's `|A| = 2^{-d}|G|`). -/
theorem pow_two_neg262 {d : ℝ} (k' : ℕ) :
    ((2 : ℝ) ^ (-d)) ^ (2 * k') = (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-d)) (2 * k'),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

/-! ## §8. KM Corollary 4.13 (local robust witness) -/

/-- Sublevel indicator of Corollary 4.13:
`f(x) = 𝟙((A⋆A)(x) ≤ 1+ε)` (paper: "sublevel-set indicator"). -/
noncomputable def sublevelInd262 (A : Finset G) (ε : ℝ) : G → ℝ :=
  fun x => if starDens259 A x ≤ 1 + ε then (1 : ℝ) else 0

theorem sublevelInd262_nonneg (A : Finset G) (ε : ℝ) (x : G) :
    0 ≤ sublevelInd262 A ε x := by
  unfold sublevelInd262
  split_ifs <;> norm_num

/-- **KM Corollary 4.13 (sifting a local robust witness)**: let
`|G| = N`, `|A| = 2^{-d}·N` (`d` real), `B C ⊆ G` nonempty, `k ≥ 1`,
`ε ∈ [0,1]`, `k' ≥ k`. If `‖A⋆A‖_{k,B*C} ≥ 1+2ε` (Def. 4.12 =
Sub282 `knormLoc261` at `W = B*C`, `f = A⋆A`), then for the sublevel
indicator `f = 𝟙(A⋆A ≤ 1+ε)` there are `B' ⊆ B`, `C' ⊆ C` with
`⟨B'*C', f⟩ ≤ 2·((1+ε)/(1+2ε))^{k'} ≤ 2·(2^{-ε/2})^{k'}`,
`|B'||C'|/(|B||C|) ≥ ½·2^{-2dk'}`, and each of `|B'|/|B|`, `|C'|/|C|`
`≥ ½·2^{-2dk'}` (the paper's "in particular", valid since the other
ratio is `≤ 1`). Proof: Lemma 4.11 (density) at `k'`; numerator
`⟨B*C,(A⋆A)^{k'}f⟩ ≤ (1+ε)^{k'}` pointwise on `{f=1}`;
denominator `‖A⋆A‖_{k',B*C}^{k'} ≥ (1+2ε)^{k'}` by Sub282 moment
monotonicity (`eps_pow_le_knormPowLoc261_of_le` at `k ≤ k'`);
size from `Σ_x R_{B,C}R_A⁻^{k'} = |B||C|(|A|²/|G|)^{k'}‖A⋆A‖_{k',B*C}^{k'}`
and `‖A⋆A‖_{k',B*C}^{k'} ≥ 1`. Corrected exponent `2^{-2dk'}`
(paper proof's last display slips to `2^{-dk'}`). -/
theorem cor413_local_witness262 {A B C : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty)
    {k k' : ℕ} (hk : 1 ≤ k) (hk' : k ≤ k')
    {d ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hAcard : (A.card : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ))
    (hnorm : 1 + 2 * ε
      ≤ knormLoc261 (convDens262 B C) (starDens259 A) k) :
    ∃ B' C' : Finset G, B' ⊆ B ∧ C' ⊆ C
      ∧ innerExp259 (convDens262 B' C') (sublevelInd262 A ε)
          ≤ 2 * (((1 + ε) / (1 + 2 * ε)) ^ k')
      ∧ innerExp259 (convDens262 B' C') (sublevelInd262 A ε)
          ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k')
      ∧ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
          ≤ (((B'.card : ℝ) * (C'.card : ℝ)) / ((B.card : ℝ) * (C.card : ℝ)))
      ∧ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
          ≤ (B'.card : ℝ) / (B.card : ℝ)
      ∧ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
          ≤ (C'.card : ℝ) / (C.card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hNne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hNpos
  have hApos : (0 : ℝ) < (A.card : ℝ) := cardA_posR259 hA
  have hBpos : (0 : ℝ) < (B.card : ℝ) := cardA_posR259 hB
  have hCpos : (0 : ℝ) < (C.card : ℝ) := cardA_posR259 hC
  have hBne : (B.card : ℝ) ≠ 0 := ne_of_gt hBpos
  have hCne : (C.card : ℝ) ≠ 0 := ne_of_gt hCpos
  have hWdens : isDensity260 (convDens262 B C) := isDensity_convDens262 hB hC
  have hWnn : ∀ x, 0 ≤ convDens262 B C x := hWdens.1
  -- Weighted-norm monotonicity `k ≤ k'` (Sub282), denominator bound.
  have hden_ge : (1 + 2 * ε) ^ k'
      ≤ knormPowLoc261 (convDens262 B C) (starDens259 A) k' :=
    eps_pow_le_knormPowLoc261_of_le hWdens (starDens259 A)
      (by omega : k ≠ 0) hk' (1 + 2 * ε) (by linarith) hnorm
  have h1le : (1 : ℝ) ≤ (1 + 2 * ε) ^ k' :=
    one_le_pow₀ (by linarith)
  have hKge1 : (1 : ℝ)
      ≤ knormPowLoc261 (convDens262 B C) (starDens259 A) k' :=
    le_trans h1le hden_ge
  have hKpos : 0 < knormPowLoc261 (convDens262 B C) (starDens259 A) k' :=
    lt_of_lt_of_le (by norm_num) hKge1
  have hdenpos : (0 : ℝ) < (1 + 2 * ε) ^ k' := by positivity
  -- Apply density Lemma 4.11 at exponent `k'`.
  obtain ⟨s, hsubB, hsubC, hw, hsize⟩ :=
    lemma411_density262 hA hB hC k' (sublevelInd262 A ε)
      (sublevelInd262_nonneg A ε) hKpos
  -- Numerator bound: `(A⋆A)^{k'}·f ≤ (1+ε)^{k'}` pointwise.
  have hpoint : ∀ x, (starDens259 A x) ^ k' * sublevelInd262 A ε x
      ≤ (1 + ε) ^ k' := by
    intro x
    by_cases hx : starDens259 A x ≤ 1 + ε
    · have hf1 : sublevelInd262 A ε x = 1 := by
        unfold sublevelInd262
        rw [if_pos hx]
      rw [hf1, mul_one]
      exact pow_le_pow_left₀ (starDens259_nonneg hA x) hx k'
    · have hf0 : sublevelInd262 A ε x = 0 := by
        unfold sublevelInd262
        rw [if_neg hx]
      rw [hf0, mul_zero]
      positivity
  have hnum_le : locExpect261 (convDens262 B C)
        (fun x => (starDens259 A x) ^ k' * sublevelInd262 A ε x)
      ≤ (1 + ε) ^ k' := by
    have hmono := locExpect261_mono hWnn hpoint
    rwa [locExpect261_const hWdens ((1 + ε) ^ k')] at hmono
  have hnum_nn : 0 ≤ locExpect261 (convDens262 B C)
        (fun x => (starDens259 A x) ^ k' * sublevelInd262 A ε x) :=
    locExpect261_nonneg hWnn fun x =>
      mul_nonneg (pow_nonneg (starDens259_nonneg hA x) _)
        (sublevelInd262_nonneg A ε x)
  have hratio : locExpect261 (convDens262 B C)
          (fun x => (starDens259 A x) ^ k' * sublevelInd262 A ε x)
        / knormPowLoc261 (convDens262 B C) (starDens259 A) k'
      ≤ ((1 + ε) ^ k') / ((1 + 2 * ε) ^ k') := by
    calc locExpect261 (convDens262 B C)
            (fun x => (starDens259 A x) ^ k' * sublevelInd262 A ε x)
          / knormPowLoc261 (convDens262 B C) (starDens259 A) k'
        ≤ ((1 + ε) ^ k')
          / knormPowLoc261 (convDens262 B C) (starDens259 A) k' :=
          by gcongr
      _ ≤ ((1 + ε) ^ k') / ((1 + 2 * ε) ^ k') := by
          gcongr
  have hweight1 : innerExp259 (convDens262 (siftB262 A B s) (siftC262 A C s))
        (sublevelInd262 A ε)
      ≤ 2 * (((1 + ε) / (1 + 2 * ε)) ^ k') := by
    calc innerExp259 (convDens262 (siftB262 A B s) (siftC262 A C s))
          (sublevelInd262 A ε)
        ≤ 2 * (locExpect261 (convDens262 B C)
            (fun x => (starDens259 A x) ^ k' * sublevelInd262 A ε x)
          / knormPowLoc261 (convDens262 B C) (starDens259 A) k') := hw
      _ ≤ 2 * (((1 + ε) ^ k') / ((1 + 2 * ε) ^ k')) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = 2 * (((1 + ε) / (1 + 2 * ε)) ^ k') := by rw [div_pow]
  have hweight2 : innerExp259 (convDens262 (siftB262 A B s) (siftC262 A C s))
        (sublevelInd262 A ε)
      ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k') := by
    refine le_trans hweight1 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_left₀
      (div_nonneg (by linarith) (by linarith))
      (ratio_le_two_pow_neg262 hε0 hε1) k'
  -- Size bound: product ratio `≥ ½·(|A|/|G|)^{2k'}·‖A⋆A‖_{k',B*C}^{k'}`.
  set Ffac : ℝ := (B.card : ℝ) * (C.card : ℝ)
    * (((A.card : ℝ) ^ 2 / (Fintype.card G : ℝ)) ^ k') with hFdef
  have hSeq : (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ k')
      = Ffac * knormPowLoc261 (convDens262 B C) (starDens259 A) k' :=
    sum_rSum_pow_eq262 hA hB hC k'
  have hBCpos : (0 : ℝ) < (B.card : ℝ) * (C.card : ℝ) := mul_pos hBpos hCpos
  have hδ : (A.card : ℝ) / (Fintype.card G : ℝ) = (2 : ℝ) ^ (-d) := by
    rw [hAcard]
    field_simp
  have hsize_ratio : (1 / 2 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * k'))
        * knormPowLoc261 (convDens262 B C) (starDens259 A) k'
      ≤ (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ))
        / ((B.card : ℝ) * (C.card : ℝ)) := by
    rw [le_div_iff₀ hBCpos]
    calc ((1 / 2 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * k'))
          * knormPowLoc261 (convDens262 B C) (starDens259 A) k')
          * ((B.card : ℝ) * (C.card : ℝ))
        = (1 / 2 : ℝ)
            * (∑ x : G, (rSum262 B C x : ℝ) * ((rMinus241 A x : ℝ)) ^ k')
            / ((Fintype.card G : ℝ) ^ k') := by
          rw [hSeq, hFdef, ← aux_pow262 (A.card : ℝ) (Fintype.card G : ℝ) k']
          field_simp
      _ ≤ ((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ) := hsize
  have hsize_prod : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      ≤ (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ))
        / ((B.card : ℝ) * (C.card : ℝ)) := by
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * k')) := by positivity
    have hle : (1 / 2 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * k')) * 1
        ≤ (1 / 2 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * k'))
          * knormPowLoc261 (convDens262 B C) (starDens259 A) k' :=
      mul_le_mul_of_nonneg_left hKge1 hnn
    have hδpow : ((2 : ℝ) ^ (-d)) ^ (2 * k')
        = (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) := pow_two_neg262 k'
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
        = (1 / 2 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * k')) * 1 := by
          rw [hδ, hδpow]
          ring
      _ ≤ (1 / 2 : ℝ) * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * k'))
          * knormPowLoc261 (convDens262 B C) (starDens259 A) k' := hle
      _ ≤ (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ))
          / ((B.card : ℝ) * (C.card : ℝ)) := hsize_ratio
  -- Individual ratios from the product ratio (other ratio `≤ 1`).
  have hratio_eq : (((siftB262 A B s).card : ℝ) * ((siftC262 A C s).card : ℝ))
        / ((B.card : ℝ) * (C.card : ℝ))
      = (((siftB262 A B s).card : ℝ) / (B.card : ℝ))
        * (((siftC262 A C s).card : ℝ) / (C.card : ℝ)) := by
    field_simp
  have hB'le : ((siftB262 A B s).card : ℝ) / (B.card : ℝ) ≤ 1 := by
    rw [div_le_one hBpos]
    exact_mod_cast Finset.card_le_card hsubB
  have hC'le : ((siftC262 A C s).card : ℝ) / (C.card : ℝ) ≤ 1 := by
    rw [div_le_one hCpos]
    exact_mod_cast Finset.card_le_card hsubC
  have hB'nn : (0 : ℝ) ≤ ((siftB262 A B s).card : ℝ) / (B.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hBpos.le
  have hC'nn : (0 : ℝ) ≤ ((siftC262 A C s).card : ℝ) / (C.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hCpos.le
  have hsize_B : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      ≤ ((siftB262 A B s).card : ℝ) / (B.card : ℝ) := by
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
        ≤ (((siftB262 A B s).card : ℝ) / (B.card : ℝ))
          * (((siftC262 A C s).card : ℝ) / (C.card : ℝ)) := by
          rwa [hratio_eq] at hsize_prod
      _ ≤ ((siftB262 A B s).card : ℝ) / (B.card : ℝ) := by
          calc (((siftB262 A B s).card : ℝ) / (B.card : ℝ))
                * (((siftC262 A C s).card : ℝ) / (C.card : ℝ))
              ≤ (((siftB262 A B s).card : ℝ) / (B.card : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hC'le hB'nn
            _ = ((siftB262 A B s).card : ℝ) / (B.card : ℝ) := mul_one _
  have hsize_C : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      ≤ ((siftC262 A C s).card : ℝ) / (C.card : ℝ) := by
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
        ≤ (((siftB262 A B s).card : ℝ) / (B.card : ℝ))
          * (((siftC262 A C s).card : ℝ) / (C.card : ℝ)) := by
          rwa [hratio_eq] at hsize_prod
      _ ≤ ((siftC262 A C s).card : ℝ) / (C.card : ℝ) := by
          calc (((siftB262 A B s).card : ℝ) / (B.card : ℝ))
                * (((siftC262 A C s).card : ℝ) / (C.card : ℝ))
              ≤ 1 * (((siftC262 A C s).card : ℝ) / (C.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hB'le hC'nn
            _ = ((siftC262 A C s).card : ℝ) / (C.card : ℝ) := one_mul _
  exact ⟨siftB262 A B s, siftC262 A C s, hsubB, hsubC, hweight1, hweight2,
    hsize_prod, hsize_B, hsize_C⟩

end Erdos787Analytic.Sub284Km411

#print axioms Erdos787Analytic.Sub284Km411.count_siftLoc262
#print axioms Erdos787Analytic.Sub284Km411.count_siftGenLoc262
#print axioms Erdos787Analytic.Sub284Km411.sum_sift_weighted_loc262
#print axioms Erdos787Analytic.Sub284Km411.sum_card_mul_siftLoc262
#print axioms Erdos787Analytic.Sub284Km411.weighted_pigeonhole_half262
#print axioms Erdos787Analytic.Sub284Km411.lemma411_counting_gen262
#print axioms Erdos787Analytic.Sub284Km411.lemma411_counting262
#print axioms Erdos787Analytic.Sub284Km411.convDens_eq262
#print axioms Erdos787Analytic.Sub284Km411.innerExp_convDens262
#print axioms Erdos787Analytic.Sub284Km411.sum_rSum_pow_mul_eq262
#print axioms Erdos787Analytic.Sub284Km411.sum_rSum_pow_eq262
#print axioms Erdos787Analytic.Sub284Km411.lemma411_density262
#print axioms Erdos787Analytic.Sub284Km411.ratio_le_two_pow_neg262
#print axioms Erdos787Analytic.Sub284Km411.cor413_local_witness262
