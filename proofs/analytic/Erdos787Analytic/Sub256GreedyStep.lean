import Erdos787Analytic.Sub203HostPrefix

/-!
# Sub255 scratch: one-step greedy midpoint lemma + strengthened `hno`

Scratch only: `C:\Temp\opencode\sub255_greedy_step.lean`. No edits to
`proofs/`. Verify with `lake env lean C:\Temp\opencode\sub255_greedy_step.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`.

Witnesses are midpoints in `Xp` (in the application `2 * Xp` is disjoint
from `Y` by the diagonal export, so midpoint pairs are `Y`-sum-free pairs).
- `sum_midNeigh_card255`: pair count = sum of degrees.
- `exists_midNeigh_ge255`: pair count `>= |B|^2 / K` gives a vertex of
  midpoint-degree `>= |B| / K`.
- `exists_midNeigh_erase_ge255`: if `2K <= |B|` the next greedy set
  `Neigh(v) \ {v}` has card `>= |B| / (2K)` (loses at most a `2K` factor).
- `strengthened_hno255`: if `P` is a midpoint-clique prefix (all distinct
  `P`-pairs and all `P x B` pairs have a midpoint in `Xp`), `P` disjoint
  from `B`, `|P| = r <= k`, then every `C ⊆ B` with `|C| = k - r` has a
  distinct pair with sum in `Y` (from `hno` at `k` applied to `P ∪ C`).
- `add_notMem_host_of_stage255`: stage cross sums `Sfail + B` avoid the
  host `A` (candidate removal + upward closure; cf.
  `Sub42PrefixBridge.sumFreeWrt_union_of_stage`).
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub256GreedyStep

/-- `a, b` have a midpoint in `Xp`. (`abbrev` so that `Finset.filter`
finds the decidable bounded-exists instance.) -/
abbrev midPair255 (Xp : Finset ℤ) (a b : ℤ) : Prop :=
  ∃ z ∈ Xp, a + b = 2 * z

/-- Midpoint neighbours of `v` inside `B` (witness in `Xp`). -/
def midNeigh255 (Xp B : Finset ℤ) (v : ℤ) : Finset ℤ :=
  B.filter (fun u => midPair255 Xp v u)

/-- Ordered midpoint-pair count in `B`. -/
def midPairCount255 (Xp B : Finset ℤ) : ℕ :=
  ((B ×ˢ B).filter (fun p : ℤ × ℤ => midPair255 Xp p.1 p.2)).card

theorem midPair255_symm {Xp : Finset ℤ} {a b : ℤ} (h : midPair255 Xp a b) :
    midPair255 Xp b a := by
  obtain ⟨z, hz, hsum⟩ := h
  exact ⟨z, hz, by rw [add_comm]; exact hsum⟩

/-- Pair count = sum of midpoint degrees. -/
theorem sum_midNeigh_card255 (Xp B : Finset ℤ) :
    (∑ v ∈ B, (midNeigh255 Xp B v).card) = midPairCount255 Xp B := by
  classical
  unfold midPairCount255 midNeigh255
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _hv
  rw [Finset.card_filter]

/-- **One-step greedy (existence of a high-degree vertex).** If the
ordered midpoint-pair count in `B` is at least `|B|^2 / K`, some
`v ∈ B` has at least `|B| / K` midpoint neighbours in `B`. -/
theorem exists_midNeigh_ge255 {Xp B : Finset ℤ} {K : ℝ} (hK : 0 < K)
    (hBne : B.Nonempty)
    (hpair : ((B.card : ℝ) ^ 2) / K ≤ (midPairCount255 Xp B : ℝ)) :
    ∃ v ∈ B, ((B.card : ℝ) / K) ≤ ((midNeigh255 Xp B v).card : ℝ) := by
  obtain ⟨v, hvB, hvmax⟩ :=
    B.exists_max_image (fun v => (midNeigh255 Xp B v).card) hBne
  have hnR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hsum_le :
      (∑ u ∈ B, ((midNeigh255 Xp B u).card : ℝ))
        ≤ (B.card : ℝ) * ((midNeigh255 Xp B v).card : ℝ) := by
    calc (∑ u ∈ B, ((midNeigh255 Xp B u).card : ℝ))
        ≤ ∑ _u ∈ B, ((midNeigh255 Xp B v).card : ℝ) := by
          apply Finset.sum_le_sum
          intro u hu
          exact_mod_cast hvmax u hu
      _ = (B.card : ℝ) * ((midNeigh255 Xp B v).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_eq : ((midPairCount255 Xp B : ℝ))
      = ∑ u ∈ B, ((midNeigh255 Xp B u).card : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_midNeigh_card255 Xp B)
    simpa using h.symm
  have hle : ((B.card : ℝ) ^ 2) / K
      ≤ (B.card : ℝ) * ((midNeigh255 Xp B v).card : ℝ) :=
    le_trans hpair (hsum_eq ▸ hsum_le)
  refine ⟨v, hvB, ?_⟩
  have hmul : ((B.card : ℝ) / K) * (B.card : ℝ)
      ≤ ((midNeigh255 Xp B v).card : ℝ) * (B.card : ℝ) := by
    have e : ((B.card : ℝ) / K) * (B.card : ℝ) = ((B.card : ℝ) ^ 2) / K := by
      field_simp
    rw [e, mul_comm]
    exact hle
  exact le_of_mul_le_mul_right hmul hnR

/-- **One-step greedy loss.** If moreover `B ⊆ Xp` (so `v` is its own
midpoint neighbour, via witness `v`) and `2K ≤ |B|`, the next set
`midNeigh255 Xp B v \ {v}` still has card at least `|B| / (2K)`:
the step loses at most a factor `2K`. -/
theorem exists_midNeigh_erase_ge255 {Xp B : Finset ℤ} {K : ℝ} (hK : 0 < K)
    (hBXp : B ⊆ Xp) (hBne : B.Nonempty)
    (hpair : ((B.card : ℝ) ^ 2) / K ≤ (midPairCount255 Xp B : ℝ))
    (h2K : 2 * K ≤ (B.card : ℝ)) :
    ∃ v ∈ B, ((B.card : ℝ) / (2 * K))
      ≤ (((midNeigh255 Xp B v).erase v).card : ℝ) := by
  obtain ⟨v, hvB, hdeg⟩ := exists_midNeigh_ge255 hK hBne hpair
  have hvXp : v ∈ Xp := hBXp hvB
  have hvmem : v ∈ midNeigh255 Xp B v := by
    unfold midNeigh255 midPair255
    rw [Finset.mem_filter]
    exact ⟨hvB, v, hvXp, by ring⟩
  have hcardpos : 0 < (midNeigh255 Xp B v).card :=
    Finset.card_pos.mpr ⟨v, hvmem⟩
  have herase : (((midNeigh255 Xp B v).erase v).card : ℝ)
      = ((midNeigh255 Xp B v).card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hvmem]
    rw [Nat.cast_sub hcardpos]
    simp
  have h2KR : (0 : ℝ) < 2 * K := by linarith
  have heq : ((B.card : ℝ) / K) = 2 * ((B.card : ℝ) / (2 * K)) := by
    field_simp
  have hge1 : (1 : ℝ) ≤ ((B.card : ℝ) / (2 * K)) := by
    rw [le_div_iff₀ h2KR]
    linarith [h2K]
  refine ⟨v, hvB, ?_⟩
  rw [herase]
  linarith [hdeg, heq, hge1]

/-- **Strengthened `hno` on the greedy residual.** Hypotheses: `P` is the
greedy prefix, `|P| = r ≤ k`, `P ⊆ X`, `B ⊆ X`, `P` disjoint from `B`;
every distinct pair inside `P` and every `P × B` pair has a midpoint in
`Xp`; `Xp` is `Y`-diagonal (`z + z ∉ Y`); and `hno` holds at `k` on `X`.
Then every `C ⊆ B` with `|C| = k - r` contains a distinct pair with sum
in `Y`. (For `k - r = 1` the hypotheses are inconsistent as soon as such
a `C` exists, so the conclusion holds vacuously by contradiction.) -/
theorem strengthened_hno255 {k r : ℕ} {X Y Xp P B : Finset ℤ}
    (hno : ∀ K ⊆ X, K.card = k →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hPX : P ⊆ X) (hBX : B ⊆ X)
    (hdisj : Disjoint P B) (hPcard : P.card = r) (hrk : r ≤ k)
    (hdiag : ∀ z ∈ Xp, z + z ∉ Y)
    (hmidPP : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → midPair255 Xp a b)
    (hmidPB : ∀ a ∈ P, ∀ b ∈ B, midPair255 Xp a b)
    {C : Finset ℤ} (hCB : C ⊆ B) (hCcard : C.card = k - r) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a + b ∈ Y := by
  classical
  by_contra hcon
  push Not at hcon
  -- `K := P ∪ C` is a `k`-subset of `X`.
  have hdisjPC : Disjoint P C := hdisj.mono_right hCB
  have hKcard : (P ∪ C).card = k := by
    rw [Finset.card_union_of_disjoint hdisjPC, hPcard, hCcard]
    omega
  have hKsub : P ∪ C ⊆ X :=
    Finset.union_subset hPX (hCB.trans hBX)
  obtain ⟨a, haK, b, hbK, habne, hsum⟩ := hno (P ∪ C) hKsub hKcard
  have hmid_sum_notMemY : ∀ {x y : ℤ}, midPair255 Xp x y → x + y ∈ Y → False := by
    intro x y hmid hsumY
    obtain ⟨z, hzXp, hz⟩ := hmid
    rw [hz, two_mul] at hsumY
    exact hdiag z hzXp hsumY
  rcases Finset.mem_union.mp haK with haP | haC <;>
    rcases Finset.mem_union.mp hbK with hbP | hbC
  · exact hmid_sum_notMemY (hmidPP a haP b hbP habne) hsum
  · exact hmid_sum_notMemY (hmidPB a haP b (hCB hbC)) hsum
  · exact hmid_sum_notMemY (midPair255_symm (hmidPB b hbP a (hCB haC))) hsum
  · exact hcon a haC b hbC habne hsum

/-- **Stage cross sums avoid the host.** If `B ⊆ stageCandidate Z (i+1) S`
and `S ⊆ Z i`, then `s + b ∉ A` for every `s ∈ S`, `b ∈ B`: otherwise
upward closure in `Z i` puts `s + b ∈ Z i`, i.e. `b ∈ Z i - S`,
contradicting the candidate removal. (The cross case of
`Sub42PrefixBridge.sumFreeWrt_union_of_stage`, isolated.) -/
theorem add_notMem_host_of_stage255 {A : Finset ℤ} {Z : ℕ → Finset ℤ}
    {i : ℕ} {S B : Finset ℤ}
    (hApos : ∀ a ∈ A, 0 < a) (hZ : Sub42PrefixBridge.PrefixFamily A Z)
    (hSsub : S ⊆ Z i)
    (hBsub : B ⊆ Sub42PrefixBridge.stageCandidate Z (i + 1) S)
    {s b : ℤ} (hs : s ∈ S) (hb : b ∈ B) : s + b ∉ A := by
  intro hsumA
  have hbmem := Sub42PrefixBridge.mem_stageCandidate_succ.mp (hBsub hb)
  have hbpos : 0 < b :=
    Sub42PrefixBridge.pos_of_mem_prefix hApos hZ hbmem.1
  have hsZ : s ∈ Z i := hSsub hs
  have hsumZ : s + b ∈ Z i :=
    Sub42PrefixBridge.mem_prefix_of_mem_of_le hZ hsZ hsumA (by linarith)
  apply hbmem.2.2
  rw [Finset.mem_sub]
  exact ⟨s + b, hsumZ, s, hs, add_sub_cancel_left s b⟩

end Erdos787Analytic.Sub256GreedyStep

#print axioms Erdos787Analytic.Sub256GreedyStep.exists_midNeigh_ge255
#print axioms Erdos787Analytic.Sub256GreedyStep.exists_midNeigh_erase_ge255
#print axioms Erdos787Analytic.Sub256GreedyStep.strengthened_hno255
#print axioms Erdos787Analytic.Sub256GreedyStep.add_notMem_host_of_stage255
