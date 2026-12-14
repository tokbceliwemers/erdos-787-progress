import Erdos787Analytic.Sub253UniformHno

/-!
# Sub257 (scratch): blockwise `YTransfer253` attempt — exact block data,
digit-box contrast (report), and a parametric counterexample to the
blockwise cross step from Step-1 block data alone.

Scratch only: `C:\Temp\opencode\sub257_ytransfer_blocks.lean`
(report `C:\Temp\opencode\sub257_ytransfer_blocks.md`, numerics
`sub257_ytransfer_blocks_numeric.py`). No edits to `proofs/`.
Verify with `lake env lean C:\Temp\opencode\sub257_ytransfer_blocks.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verbatim Step-1 block data (`Sub253UniformHno`, read in full)

`exists_maximal_sumfree253` (Sub253:134-165): for `A Y : Finset ℤ` there is
`S ⊆ A` with
* `SumFreeY253 Y S`: no distinct `a,b∈S` have `a+b∈Y` (Sub253:97-98);
* card-maximality: every `Y`-sum-free `T⊆A` has `T.card ≤ S.card`;
* partner property: `∀x∈A, x∉S → ∃s∈S, x+s∈Y`
  (proof: else `insert x S` is sum-free and larger, Sub253:148-165).

In `yPair_lower_aux253` (Sub253:169-338) this one block is used, then strong
induction on `B=A∖S`: `|S|<kf` (Sub253:181-187: a `kf`-subset of the sum-free
`S⊆X` would contradict `hno`), `|S|≥1` if `A` nonempty, a choice
`σ:B→S` of `Y`-partners, and three disjoint counted pieces of the distinct
`Y`-pair filter of `A`: pairs inside `B`, `(x,σx)`, `(σx,x)`
(Sub253:205-298), giving `yPairCount B Y + 2|B| ≤ yPairCount A Y`.
Iterating the recursion, `A` is partitioned into blocks
`S₁,S₂,…` (each card-maximal sum-free in the remaining set, each `<kf`
by the displayed argument, each later element has a `Y`-partner in every
earlier block), with `0` distinct `Y`-pairs inside a block and all counted
`Y`-pairs cross-block.  `sumFreeY_card_lt_kf257` below extracts the
`|S|<kf` step as a standalone lemma.

## What a same-`L` blockwise induction would need, and why it fails

Writing `A=S⊔B`, `yPairCount A = yPairCount B + crossY(S,B)` (within `S`
contributes `0`) and
`intPairCount X'' A = intPairCount X'' B + intPairCount X'' S + crossInt(S,B)`
(ordered cross terms).  Closing the induction at the *same* `L` by
allocating the new block would require the cross step

  `crossY(S,B) ≤ L * (intPairCount X'' S + crossInt_{X''}(S,B))`.   (*)

Step-1 block data alone do **not** imply (*) for any fixed `L`:
`blockwise_counterexample257` below gives, for every real `L`, finite
`X''=A={3⁰,…,3^{n-1}}`, `Y=` all distinct pair sums, first block
`S={1}` (card-maximal sum-free: every sum-free subset has card `≤1`),
`B=A∖{1}`, with
* partner property and `hno` at `kf=2` on `X=X''`, diagonal `a+a∉Y`
  (`add_self_notMem_Y257`, `hno` component of the package);
* `intPairCount X'' S = 1 = |S|`, `crossInt = 0`
  (distinct powers of 3 have no midpoint in `A`: `pow3257_add_eq`);
* `crossY(S,B) = 2(n−1)` ordered pairs, `n−1 > L` by choice of `n`,
so (*) fails, and even the full transfer for `A=X''` fails:
`yPairCount A Y = n(n−1)`, `intPairCount A A = n`
(`yPairCount_A257`, `intPairCount_A257`, `not_YTransfer257`).

The counterexample violates the *other* produced fields in an essential
way (quantified in the report): doubling `|A+A|/|A|=(n+1)/2` (distinct
pair sums are injective in base 3 — `doubling_lower257` §6:
`n(n+1)≤2|A+A|`), near-ambient `|Y|/|X|≈(n−1)/2` for
`X=A`, the `hkbig`/raw threshold coupling at `kf=2`, and the produced
`N`-embedding bounds.  Hence: **the blockwise step (*) is false from
Step-1 block data (+`hno` at `kf=2`, +diagonal avoidance) alone; a proof
of `YTransfer253 ((Dd kf)^C1)` at produced tuples, if it exists, must
use doubling + near-ambient + scale/embedding globally, not blockwise
induction allocating cross pairs to the new block.**  This does not
disprove the produced statement (see report verdict).

Digit-box numerics (`sub257_ytransfer_blocks_numeric.py`): for
`Y=(Xp+Xp)∖2Xp` on a digit box, `Y`-sum-free blocks are parity classes,
`intPair` of a block is its square, and the observed ratios are
`y/int = 2^m−1`, first-block ratio `=2|B|/|S|` — the powers-of-3
pathology (`intPair(S)=|S|`, `crossInt=0`, `crossY=2|S||B|` with `|S|=1`,
`|B|` free) is exactly what doubling excludes there (`|A|` for a parity
transversal is `≤2^m≈` doubling, not free).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub253UniformHno
open Erdos787Analytic.Sub252MainTerm
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub265YTransferBlocks

/-! ## §1. Extracted Step-1 block size bound -/

/-- **Block size `<kf`** (Sub253:181-187 extracted): a `Y`-sum-free
`S⊆X` has `|S|<kf` under `hno` at `kf` on `X`. -/
theorem sumFreeY_card_lt_kf257 {kf : ℕ} {X Y S : Finset ℤ}
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hSX : S ⊆ X) (hfree : SumFreeY253 Y S) : S.card < kf := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨K, hKS, hKcard⟩ := Finset.exists_subset_card_eq hnot
  obtain ⟨a, haK, b, hbK, hab, hsum⟩ := hno K (hKS.trans hSX) hKcard
  exact hfree a (hKS haK) b (hKS hbK) hab hsum

/-! ## §2. Powers-of-3 family: definitions and the AP lemma -/

/-- `3^i` as an integer (via ℕ). -/
def pow3257 (i : ℕ) : ℤ := ((3 ^ i : ℕ) : ℤ)

/-- `A257 n = {3^0, …, 3^{n-1}}` in ℤ. -/
def A257 (n : ℕ) : Finset ℤ := (Finset.range n).image pow3257

/-- `Y257 n` = all sums of two distinct elements of `A257 n`. -/
def Y257 (n : ℕ) : Finset ℤ :=
  (((A257 n) ×ˢ (A257 n)).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)

/-- Ordered cross `Y`-pair count between disjoint `S,B` (both orientations). -/
noncomputable def crossY257 (S B Y : Finset ℤ) : ℝ :=
  ((((S ×ˢ B).filter (fun p => p.1 + p.2 ∈ Y)).card : ℝ))
    + ((((B ×ˢ S).filter (fun p => p.1 + p.2 ∈ Y)).card : ℝ))

/-- Ordered cross `2X`-pair count between disjoint `S,B` (both orientations). -/
noncomputable def crossInt257 (X S B : Finset ℤ) : ℝ :=
  ((((S ×ˢ B).filter (fun p => p.1 + p.2 ∈ X.image (fun z => z + z))).card : ℝ))
    + ((((B ×ˢ S).filter (fun p => p.1 + p.2 ∈ X.image (fun z => z + z))).card : ℝ))

theorem pow3257_injective : Function.Injective pow3257 := by
  intro i j h
  unfold pow3257 at h
  have hnat : (3 ^ i : ℕ) = 3 ^ j := by exact_mod_cast h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) hnat

theorem mem_A257 {n : ℕ} {x : ℤ} :
    x ∈ A257 n ↔ ∃ i < n, pow3257 i = x := by
  simp [A257]

theorem card_A257 (n : ℕ) : (A257 n).card = n := by
  rw [A257, Finset.card_image_of_injective _ pow3257_injective, Finset.card_range]

/-- Auxiliary AP lemma for `i≤j`: divide by `3^i`, then case-split on the
remaining exponents (mod-3 obstruction in the `≥1,≥1` case). -/
theorem pow3_aux257 {i j k : ℕ} (hij : i ≤ j) (h : 3 ^ i + 3 ^ j = 2 * 3 ^ k) :
    i = j ∧ i = k := by
  have hkge : i ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hle1 : 3 ^ (k + 1) ≤ 3 ^ i :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hsucc : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
    have hpos : 0 < 3 ^ k := pow_pos (by norm_num) _
    have hle2 : 3 ^ i ≤ 2 * 3 ^ k :=
      le_trans (Nat.le_add_right _ _) h.le
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hkge
  have hmul : 3 ^ i * (1 + 3 ^ d) = 3 ^ i * (2 * 3 ^ e) := by
    have hh := h
    rw [pow_add, pow_add] at hh
    calc 3 ^ i * (1 + 3 ^ d) = 3 ^ i + 3 ^ i * 3 ^ d := by ring
      _ = 2 * (3 ^ i * 3 ^ e) := hh
      _ = 3 ^ i * (2 * 3 ^ e) := by ring
  have h2 : 1 + 3 ^ d = 2 * 3 ^ e :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) i) hmul
  have hd : d = 0 := by
    rcases d with _ | d' <;> rcases e with _ | e'
    · rfl
    · exfalso
      have hge : (3 : ℕ) ≤ 3 ^ (e' + 1) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) (by omega : 1 ≤ e' + 1)
        simpa using this
      have h2' : 1 + 1 = 2 * 3 ^ (e' + 1) := by simpa using h2
      omega
    · exfalso
      have hge : (3 : ℕ) ≤ 3 ^ (d' + 1) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) (by omega : 1 ≤ d' + 1)
        simpa using this
      have h2' : 1 + 3 ^ (d' + 1) = 2 * 1 := by simpa using h2
      omega
    · exfalso
      rw [pow_succ, pow_succ] at h2
      omega
  have he : e = 0 := by
    subst hd
    simp at h2
    rcases e with _ | e'
    · rfl
    · exfalso
      have hge : (3 : ℕ) ≤ 3 ^ (e' + 1) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) (by omega : 1 ≤ e' + 1)
        simpa using this
      omega
  subst hd
  subst he
  exact ⟨by simp, by simp⟩

/-- **Distinct powers of 3 have no midpoint in powers of 3** (ℕ form):
`3^i+3^j=2·3^k` forces `i=j=k`. -/
theorem pow3_add_eq257 {i j k : ℕ} (h : 3 ^ i + 3 ^ j = 2 * 3 ^ k) :
    i = j ∧ i = k := by
  rcases le_total i j with hij | hji
  · exact pow3_aux257 hij h
  · have h2 : 3 ^ j + 3 ^ i = 2 * 3 ^ k := by
      rw [add_comm (3 ^ i) (3 ^ j)] at h
      exact h
    obtain ⟨hbag, hbk⟩ := pow3_aux257 hji h2
    exact ⟨hbag.symm, hbag.symm.trans hbk⟩

/-- ℤ form of the AP lemma for `pow3257`. -/
theorem pow3257_add_eq257 {i j k : ℕ}
    (h : pow3257 i + pow3257 j = 2 * pow3257 k) : i = j ∧ i = k := by
  apply pow3_add_eq257 (i := i) (j := j) (k := k)
  unfold pow3257 at h
  exact_mod_cast h

theorem pow3257_add_ne257 {i j k : ℕ} (hij : i ≠ j) :
    pow3257 i + pow3257 j ≠ 2 * pow3257 k :=
  fun h => hij (pow3257_add_eq257 h).1

/-! ## §3. `Y`-membership, diagonal avoidance, sum-free singletons -/

theorem add_mem_Y257 {n : ℕ} {a b : ℤ} (ha : a ∈ A257 n) (hb : b ∈ A257 n)
    (hab : a ≠ b) : a + b ∈ Y257 n := by
  unfold Y257
  apply Finset.mem_image.mpr
  refine ⟨(a, b), ?_, rfl⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩

/-- Diagonal avoidance: `a+a∉Y` for `a∈A257 n` (distinct pair sums are
never doubles: base-3 digit argument via `pow3257_add_eq257`). -/
theorem add_self_notMem_Y257 {n : ℕ} {a : ℤ} (ha : a ∈ A257 n) :
    a + a ∉ Y257 n := by
  intro hmem
  obtain ⟨k, _hk, rfl⟩ := mem_A257.mp ha
  obtain ⟨p, hp, hpsum⟩ := Finset.mem_image.mp hmem
  have hp' := Finset.mem_filter.mp hp
  have hpmem := Finset.mem_product.mp hp'.1
  obtain ⟨i, _hi, hip⟩ := mem_A257.mp hpmem.1
  obtain ⟨j, _hj, hjp⟩ := mem_A257.mp hpmem.2
  have heq : pow3257 i + pow3257 j = 2 * pow3257 k := by
    calc pow3257 i + pow3257 j = p.1 + p.2 := by rw [hip, hjp]
      _ = pow3257 k + pow3257 k := hpsum
      _ = 2 * pow3257 k := by ring
  obtain ⟨hij, _hik⟩ := pow3257_add_eq257 heq
  apply hp'.2
  rw [← hip, ← hjp, hij]

/-- No distinct pair of `A257 n` has sum a double of an element of `A257 n`;
hence no cross `2A`-pairs between distinct elements either. -/
theorem add_notMem_two257 {n : ℕ} {a b : ℤ} (ha : a ∈ A257 n) (hb : b ∈ A257 n)
    (hab : a ≠ b) : a + b ∉ (A257 n).image (fun z => z + z) := by
  intro hmem
  obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp hmem
  obtain ⟨i, _hi, hia⟩ := mem_A257.mp ha
  obtain ⟨j, _hj, hjb⟩ := mem_A257.mp hb
  obtain ⟨k, _hk, hkc⟩ := mem_A257.mp hc
  have heq : pow3257 i + pow3257 j = 2 * pow3257 k := by
    calc pow3257 i + pow3257 j = a + b := by rw [hia, hjb]
      _ = c + c := hceq.symm
      _ = 2 * pow3257 k := by rw [← hkc]; ring
  obtain ⟨hij, _hik⟩ := pow3257_add_eq257 heq
  apply hab
  rw [← hia, ← hjb, hij]

theorem sumFree_singleton257 (Y : Finset ℤ) (x : ℤ) :
    SumFreeY253 Y {x} := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  subst ha
  subst hb
  exact (hab rfl).elim

/-- Every `Y257`-sum-free subset of `A257 n` has card `≤1` (any two distinct
elements form a `Y`-pair by construction of `Y257`). -/
theorem card_le_one_of_sumFree257 {n : ℕ} {T : Finset ℤ} (hT : T ⊆ A257 n)
    (hfree : SumFreeY253 (Y257 n) T) : T.card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  by_contra hab
  exact hfree a ha b hb hab (add_mem_Y257 (hT ha) (hT hb) hab)

theorem one_mem_A257 {n : ℕ} (hn : 1 ≤ n) : (1 : ℤ) ∈ A257 n :=
  mem_A257.mpr ⟨0, hn, by simp [pow3257]⟩

/-! ## §4. Exact pair counts on the powers-of-3 family -/

/-- `intPairCount A A = |A|`: the filter is exactly the diagonal. -/
theorem intPairCount_A257 (n : ℕ) :
    intPairCount (A257 n) (A257 n) = (n : ℝ) := by
  unfold intPairCount
  have hfilter :
      ((A257 n ×ˢ A257 n).filter
        (fun p => p.1 + p.2 ∈ (A257 n).image (fun z => z + z))) = (A257 n).diag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag]
    constructor
    · rintro ⟨⟨ha, hb⟩, hsum⟩
      exact ⟨ha, by
        have hnot := add_notMem_two257 ha hb
        by_contra hne
        exact hnot hne hsum⟩
    · rintro ⟨ha, heq⟩
      refine ⟨⟨ha, by rw [← heq]; exact ha⟩, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨p.1, ha, by simp [heq]⟩
  rw [hfilter, Finset.diag_card, card_A257]

/-- `yPairCount A (Y257) = |A|(|A|−1)`: the filter is exactly `offDiag`. -/
theorem yPairCount_A257 (n : ℕ) :
    yPairCount253 (A257 n) (Y257 n) = (n : ℝ) * ((n : ℝ) - 1) := by
  unfold yPairCount253
  have hfilter :
      ((A257 n ×ˢ A257 n).filter
        (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y257 n)) = (A257 n).offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, _⟩
      exact ⟨ha, hb, hab⟩
    · rintro ⟨ha, hb, hab⟩
      exact ⟨⟨ha, hb⟩, hab, add_mem_Y257 ha hb hab⟩
  rw [hfilter, Finset.offDiag_card, card_A257]
  have hle : n ≤ n * n := by
    cases n with
    | zero => simp
    | succ m =>
      have : 1 ≤ m + 1 := by omega
      calc m + 1 = (m + 1) * 1 := by ring
        _ ≤ (m + 1) * (m + 1) :=
            Nat.mul_le_mul_left _ this
  rw [Nat.cast_sub hle, Nat.cast_mul]
  ring

theorem intPairCount_singleton257 {n : ℕ} (hn : 1 ≤ n) :
    intPairCount (A257 n) ({1} : Finset ℤ) = 1 := by
  unfold intPairCount
  rw [Finset.singleton_product_singleton]
  have hmem : (1 : ℤ) + 1 ∈ (A257 n).image (fun z => z + z) :=
    Finset.mem_image.mpr ⟨1, one_mem_A257 hn, rfl⟩
  have hf : (({(1, 1)} : Finset (ℤ × ℤ)).filter
      (fun p => p.1 + p.2 ∈ (A257 n).image (fun z => z + z))) = {(1, 1)} := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact hmem
  rw [hf]
  simp

/-- Cross `2A`-pairs from `{1}` to `B=A∖{1}` (and back): none. -/
theorem crossInt257_singleton {n : ℕ} (hn : 1 ≤ n) :
    crossInt257 (A257 n) ({1} : Finset ℤ) (A257 n \ {1}) = 0 := by
  unfold crossInt257
  have h1mem : (1 : ℤ) ∈ A257 n := one_mem_A257 hn
  have hempty1 :
      (({1} : Finset ℤ) ×ˢ (A257 n \ {1})).filter
        (fun p => p.1 + p.2 ∈ (A257 n).image (fun z => z + z)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro p hp hsum
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hp1eq : p.1 = 1 := Finset.mem_singleton.mp hp1
    have hp2d := Finset.mem_sdiff.mp hp2
    have hp2ne : p.2 ≠ 1 := fun h => hp2d.2 (Finset.mem_singleton.mpr h)
    have hne : p.1 ≠ p.2 := by
      rw [hp1eq]
      exact fun h => hp2ne h.symm
    have ha1 : p.1 ∈ A257 n := by rw [hp1eq]; exact h1mem
    exact add_notMem_two257 ha1 hp2d.1 hne hsum
  have hempty2 :
      ((A257 n \ {1}) ×ˢ ({1} : Finset ℤ)).filter
        (fun p => p.1 + p.2 ∈ (A257 n).image (fun z => z + z)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro p hp hsum
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hp2eq : p.2 = 1 := Finset.mem_singleton.mp hp2
    have hp1d := Finset.mem_sdiff.mp hp1
    have hp1ne : p.1 ≠ 1 := fun h => hp1d.2 (Finset.mem_singleton.mpr h)
    have hne : p.1 ≠ p.2 := by
      rw [hp2eq]
      exact hp1ne
    have ha2 : p.2 ∈ A257 n := by rw [hp2eq]; exact h1mem
    exact add_notMem_two257 hp1d.1 ha2 hne hsum
  rw [hempty1, hempty2]
  simp

/-- Cross `Y`-pairs from `{1}` to `B=A∖{1}` (and back): all of them,
`2(n−1)` ordered. -/
theorem crossY257_singleton {n : ℕ} (hn : 1 ≤ n) :
    crossY257 ({1} : Finset ℤ) (A257 n \ {1}) (Y257 n)
      = 2 * ((n : ℝ) - 1) := by
  unfold crossY257
  have h1mem : (1 : ℤ) ∈ A257 n := one_mem_A257 hn
  have hfull1 :
      (({1} : Finset ℤ) ×ˢ (A257 n \ {1})).filter
        (fun p => p.1 + p.2 ∈ Y257 n)
        = ({1} : Finset ℤ) ×ˢ (A257 n \ {1}) := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hp1eq : p.1 = 1 := Finset.mem_singleton.mp hp1
    have hp2d := Finset.mem_sdiff.mp hp2
    have hp2ne : p.2 ≠ 1 := fun h => hp2d.2 (Finset.mem_singleton.mpr h)
    have hne : p.1 ≠ p.2 := by
      rw [hp1eq]
      exact fun h => hp2ne h.symm
    have ha1 : p.1 ∈ A257 n := by rw [hp1eq]; exact h1mem
    exact add_mem_Y257 ha1 hp2d.1 hne
  have hfull2 :
      ((A257 n \ {1}) ×ˢ ({1} : Finset ℤ)).filter
        (fun p => p.1 + p.2 ∈ Y257 n)
        = (A257 n \ {1}) ×ˢ ({1} : Finset ℤ) := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hp2eq : p.2 = 1 := Finset.mem_singleton.mp hp2
    have hp1d := Finset.mem_sdiff.mp hp1
    have hp1ne : p.1 ≠ 1 := fun h => hp1d.2 (Finset.mem_singleton.mpr h)
    have hne : p.1 ≠ p.2 := by
      rw [hp2eq]
      exact hp1ne
    have ha2 : p.2 ∈ A257 n := by rw [hp2eq]; exact h1mem
    exact add_mem_Y257 hp1d.1 ha2 hne
  have hcardB : (A257 n \ {1}).card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1mem),
      card_A257]
    simp
  rw [hfull1, hfull2, Finset.card_product, Finset.card_product, hcardB]
  simp [Nat.cast_sub hn]
  ring

/-! ## §5. The parametric counterexample package -/

/-- **Counterexample to the blockwise cross step (*) and to full
`YTransfer253` under Step-1 block data alone.**  For every real `L`
there are finite data `X''=A257 n`, `Y=Y257 n`, first block `S={1}`,
`B=A257 n∖{1}` satisfying: `S` card-maximal `Y`-sum-free in `X''`,
`|S|=1<2`, the partner property, diagonal avoidance, `hno` at `kf=2`
on `X=X''`; and
`crossInt=0`, `intPairCount X'' S=1`, `crossY=2(n−1)>L`, with
`n−1>L`, so both (*) and `yPairCount ≤ L·intPairCount` fail. -/
theorem blockwise_counterexample257 (L : ℝ) :
    ∃ n : ℕ, ∃ X'' Y S B : Finset ℤ,
      X'' = A257 n ∧ Y = Y257 n ∧ S = {1} ∧ B = A257 n \ {1} ∧ 1 ≤ n ∧
      S ⊆ X'' ∧ Disjoint S B ∧ S ∪ B = X'' ∧ S.card < 2 ∧
      SumFreeY253 Y S ∧
      (∀ T ⊆ X'', SumFreeY253 Y T → T.card ≤ S.card) ∧
      (∀ x ∈ X'', x ∉ S → ∃ s ∈ S, x + s ∈ Y) ∧
      (∀ a ∈ X'', a + a ∉ Y) ∧
      (∀ K ⊆ X'', K.card = 2 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
      intPairCount X'' S = 1 ∧ crossInt257 X'' S B = 0 ∧
      crossY257 S B Y = 2 * ((n : ℝ) - 1) ∧
      yPairCount253 X'' Y = (n : ℝ) * ((n : ℝ) - 1) ∧
      intPairCount X'' X'' = (n : ℝ) ∧
      L < (n : ℝ) - 1 ∧
      ¬ yPairCount253 X'' Y ≤ L * intPairCount X'' X'' ∧
      ¬ crossY257 S B Y ≤ L * (intPairCount X'' S + crossInt257 X'' S B) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|L| + 2)
  have hnR2 : (2 : ℝ) < (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ |L| := abs_nonneg L
    linarith
  have hn1 : 1 ≤ n := by
    have h2 : 2 < n := by exact_mod_cast hnR2
    omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLlt : L < (n : ℝ) - 1 := by
    have hle := le_abs_self L
    linarith
  have h1mem : (1 : ℤ) ∈ A257 n := one_mem_A257 hn1
  refine ⟨n, A257 n, Y257 n, {1}, A257 n \ {1}, rfl, rfl, rfl, rfl, hn1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.singleton_subset_iff.mpr h1mem
  · rw [Finset.disjoint_singleton_left]
    simp
  · ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact h1mem
      · exact hx
    · intro hx
      by_cases h : x = 1
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
  · simp
  · exact sumFree_singleton257 _ _
  · intro T hT hfree
    have hle1 := card_le_one_of_sumFree257 hT hfree
    simp
    exact hle1
  · intro x hx hxS
    refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
    have hxne : x ≠ 1 := by
      intro h
      apply hxS
      rw [h]
      exact Finset.mem_singleton_self 1
    exact add_mem_Y257 hx h1mem hxne
  · intro a ha
    exact add_self_notMem_Y257 ha
  · intro K hK hKcard
    have h1lt : 1 < K.card := by omega
    obtain ⟨a, haK, b, hbK, hab⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨a, haK, b, hbK, hab, add_mem_Y257 (hK haK) (hK hbK) hab⟩
  · exact intPairCount_singleton257 hn1
  · exact crossInt257_singleton hn1
  · exact crossY257_singleton hn1
  · exact yPairCount_A257 n
  · exact intPairCount_A257 n
  · exact hLlt
  · intro hle
    rw [yPairCount_A257 n, intPairCount_A257 n] at hle
    have hpos : (0 : ℝ) < (n : ℝ) * (((n : ℝ) - 1) - L) :=
      mul_pos hnR (by linarith)
    have hexp : (n : ℝ) * (((n : ℝ) - 1) - L)
        = (n : ℝ) * ((n : ℝ) - 1) - L * (n : ℝ) := by ring
    rw [hexp] at hpos
    linarith
  · intro hle
    rw [crossY257_singleton hn1, intPairCount_singleton257 hn1,
      crossInt257_singleton hn1] at hle
    simp at hle
    have hpos1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    linarith

/-- Corollary: for every `L` some weakened tuple (Step-1 block data +
`hno` at `kf=2` + diagonal avoidance, **without** doubling/near/scale)
violates `YTransfer253 · · L` at `A=X''`. -/
theorem not_YTransfer257 (L : ℝ) :
    ∃ n : ℕ, ¬ YTransfer253 (A257 n) (Y257 n) L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|L| + 2)
  refine ⟨n, ?_⟩
  intro hT
  have h := hT (A257 n) (Finset.Subset.refl _)
  rw [yPairCount_A257 n, intPairCount_A257 n] at h
  have hnR2 : (2 : ℝ) < (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ |L| := abs_nonneg L
    linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith
  have hLlt : L < (n : ℝ) - 1 := by
    have hle := le_abs_self L
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) * (((n : ℝ) - 1) - L) :=
    mul_pos hnR (by linarith)
  have hexp : (n : ℝ) * (((n : ℝ) - 1) - L)
      = (n : ℝ) * ((n : ℝ) - 1) - L * (n : ℝ) := by ring
  rw [hexp] at hpos
  linarith

/-! ## §6. The counterexample violates doubling (for every fixed bound)

Distinct pair sums of powers of 3 are injective as unordered pairs
(interval argument: `3^j < 3^i+3^j ≤ 2·3^j < 3^{j+1}` for `i≤j` recovers
`j`, then cancellation recovers `i`).  Hence `|A+A| ≥ #{(i,j): i≤j<n}
= n(n+1)/2`, so no fixed doubling constant `D` (in particular not
`Dd 2` at `kf=2`) accommodates the whole family. -/

/-- Unordered pair-sum injectivity for powers of 3 (ℕ form). -/
theorem pow3_pair_inj257 {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (h : 3 ^ i + 3 ^ j = 3 ^ k + 3 ^ l) : i = k ∧ j = l := by
  have hi0 : 0 < 3 ^ i := pow_pos (by norm_num) _
  have hk0 : 0 < 3 ^ k := pow_pos (by norm_num) _
  have hb1 : 3 ^ j < 3 ^ i + 3 ^ j := by omega
  have hb2 : 3 ^ i + 3 ^ j < 3 ^ (j + 1) := by
    have hle : 3 ^ i ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hij
    have hsucc : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ]; ring
    have hj0 : 0 < 3 ^ j := pow_pos (by norm_num) _
    omega
  have hb3 : 3 ^ l < 3 ^ k + 3 ^ l := by omega
  have hb4 : 3 ^ k + 3 ^ l < 3 ^ (l + 1) := by
    have hle : 3 ^ k ≤ 3 ^ l := pow_le_pow_right₀ (by norm_num) hkl
    have hsucc : 3 ^ (l + 1) = 3 * 3 ^ l := by rw [pow_succ]; ring
    have hl0 : 0 < 3 ^ l := pow_pos (by norm_num) _
    omega
  have hjl : j = l := by
    rcases lt_trichotomy j l with hlt | heq | hgt
    · exfalso
      have hle : 3 ^ (j + 1) ≤ 3 ^ l :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    · exact heq
    · exfalso
      have hle : 3 ^ (l + 1) ≤ 3 ^ j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  subst hjl
  have hik : 3 ^ i = 3 ^ k := Nat.add_right_cancel h
  exact ⟨Nat.pow_right_injective (by norm_num : 2 ≤ 3) hik, rfl⟩

/-- Indices `i≤j` in `range n`. -/
def lePairs257 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.1 ≤ p.2)

theorem card_lePairs257_mul_two (n : ℕ) :
    2 * (lePairs257 n).card = n * (n + 1) := by
  classical
  have hmaps : Set.MapsTo Prod.snd ((lePairs257 n) : Set (ℕ × ℕ))
      ((Finset.range n) : Set ℕ) := by
    intro p hp
    have hp' : p ∈ lePairs257 n := hp
    have hpf := Finset.mem_filter.mp hp'
    exact (Finset.mem_product.mp hpf.1).2
  have hcard : (lePairs257 n).card
      = ∑ j ∈ Finset.range n,
          ((lePairs257 n).filter (fun p => p.2 = j)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ j < n,
      ((lePairs257 n).filter (fun p => p.2 = j)).card = j + 1 := by
    intro j hj
    rw [← Finset.card_range (j + 1)]
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpL := Finset.mem_filter.mp hp'.1
      have hpmem := Finset.mem_product.mp hpL.1
      rw [Finset.mem_range] at hpmem ⊢
      omega
    · intro p hp q hq hpq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      exact Prod.ext hpq (by rw [hp'.2, hq'.2])
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨(i, j), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      rw [lePairs257, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · rw [Finset.mem_range]; omega
      · rw [Finset.mem_range]; exact hj
  have hsumfib : (∑ j ∈ Finset.range n,
        ((lePairs257 n).filter (fun p => p.2 = j)).card)
      = ∑ j ∈ Finset.range n, (j + 1) :=
    Finset.sum_congr rfl (fun j hj => hfiber j (Finset.mem_range.mp hj))
  have h2sum : 2 * (∑ j ∈ Finset.range n, (j + 1)) = n * (n + 1) := by
    have hsplit : (∑ j ∈ Finset.range n, (j + 1))
        = (∑ j ∈ Finset.range n, j) + n := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hsplit]
    have hid := Finset.sum_range_id_mul_two n
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at hid
      calc 2 * ((∑ j ∈ Finset.range (m + 1), j) + (m + 1))
          = (∑ j ∈ Finset.range (m + 1), j) * 2 + 2 * (m + 1) := by ring
        _ = (m + 1) * (m + 1 + 1) := by rw [hid]; ring
  rw [hcard, hsumfib]
  exact h2sum

/-- Doubling lower bound for the powers family:
`n(n+1) ≤ 2·|A257 n + A257 n|`. -/
theorem doubling_lower257 (n : ℕ) :
    n * (n + 1) ≤ 2 * ((A257 n + A257 n).card) := by
  classical
  have hsub : (lePairs257 n).image
        (fun p => pow3257 p.1 + pow3257 p.2) ⊆ A257 n + A257 n := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    have hp' := Finset.mem_filter.mp hp
    have hpmem := Finset.mem_product.mp hp'.1
    have hm1 : p.1 < n := Finset.mem_range.mp hpmem.1
    have hm2 : p.2 < n := Finset.mem_range.mp hpmem.2
    apply Finset.mem_add.mpr
    exact ⟨pow3257 p.1, mem_A257.mpr ⟨p.1, hm1, rfl⟩,
      pow3257 p.2, mem_A257.mpr ⟨p.2, hm2, rfl⟩, rfl⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => pow3257 p.1 + pow3257 p.2)
      ↑(lePairs257 n) := by
    intro p hp q hq hpq
    have hp' : p ∈ lePairs257 n := hp
    have hq' : q ∈ lePairs257 n := hq
    have hpL := (Finset.mem_filter.mp hp').2
    have hqL := (Finset.mem_filter.mp hq').2
    have hnat : (3 ^ p.1 + 3 ^ p.2 : ℕ) = 3 ^ q.1 + 3 ^ q.2 := by
      have h : pow3257 p.1 + pow3257 p.2 = pow3257 q.1 + pow3257 q.2 := hpq
      unfold pow3257 at h
      exact_mod_cast h
    obtain ⟨h1, h2⟩ := pow3_pair_inj257 hpL hqL hnat
    exact Prod.ext h1 h2
  have hcardimg : ((lePairs257 n).image
        (fun p => pow3257 p.1 + pow3257 p.2)).card = (lePairs257 n).card :=
    Finset.card_image_of_injOn hinj
  calc n * (n + 1) = 2 * (lePairs257 n).card
        := (card_lePairs257_mul_two n).symm
    _ = 2 * ((lePairs257 n).image
          (fun p => pow3257 p.1 + pow3257 p.2)).card := by rw [hcardimg]
    _ ≤ 2 * ((A257 n + A257 n).card) :=
        Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)

/-- No fixed doubling constant accommodates the powers family. -/
theorem doubling_violation257 (D : ℝ) :
    ∃ n : ℕ, D * (n : ℝ) < (((A257 n + A257 n).card) : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |D| + 2)
  refine ⟨n, ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ |D| := abs_nonneg D
    linarith
  have hcast : (n : ℝ) * ((n : ℝ) + 1)
      ≤ 2 * (((A257 n + A257 n).card) : ℝ) := by
    have h := doubling_lower257 n
    have h' : ((n * (n + 1) : ℕ) : ℝ)
        ≤ ((2 * ((A257 n + A257 n).card) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith [h']
  have hpos : (0 : ℝ) < (n : ℝ) * (((n : ℝ) + 1) - 2 * D) :=
    mul_pos hnR (by linarith [le_abs_self D])
  nlinarith [hcast, hpos]

end Erdos787Analytic.Sub265YTransferBlocks

#print axioms Erdos787Analytic.Sub265YTransferBlocks.sumFreeY_card_lt_kf257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.pow3_add_eq257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.add_self_notMem_Y257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.intPairCount_A257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.yPairCount_A257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.crossInt257_singleton
#print axioms Erdos787Analytic.Sub265YTransferBlocks.crossY257_singleton
#print axioms Erdos787Analytic.Sub265YTransferBlocks.blockwise_counterexample257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.not_YTransfer257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.doubling_lower257
#print axioms Erdos787Analytic.Sub265YTransferBlocks.doubling_violation257
