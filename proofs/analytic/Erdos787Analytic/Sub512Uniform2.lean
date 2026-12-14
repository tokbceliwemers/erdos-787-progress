import Erdos787Analytic.Sub499Sampler
import Erdos787Analytic.Sub252MainTerm
import Erdos787Analytic.Sub314Iiiv
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub507Uniform

/-!
# Sub487Uniform2 — the max-form `Equip487` does NOT imply a uniform
# `C/α`-type (or `(Dd kf)^198`) loss: a formalised obstruction family

Scratch only: `C:\Temp\opencode\sub487_uniform2.lean` (+ `.md`).
No edits to `proofs/`.  Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub487_uniform2.lean` (retry once).

## Verdict

The corrected hypothesis package

* `(i')` fibre equidistribution of `2S = {z+z | z∈S}` (`twoS38`, the
  dilation, *not* `S+S`) only on fibres meeting `S+S` (the only fibres
  the span argument in Sub507 ever evaluates, at points `a+b`, `a,b∈V⊆S`), and
* `(ii')` `max_{ψ∉span Γ} ‖rel_{2S} ψ‖ ≤ 1/2`

does **not** imply `|V|² ≤ Lam'·pairSet241c S V` with `Lam'` bounded by
any function of `α` alone that is `≤ (Dd kf)^198` under the produced
density floor `α ≥ 1/(544 (Dd kf)^4)`.  §5 below gives, for every real
bound `B` (in particular `B = (Dd kf)^198`), an instance
`(N, S, V, γ, α)` with `Equip487 γ S α`, `α ≥ 1/2` (hence above the
produced floor for `kf ≥ 1`), `V ⊆ S`, and

`|V|² > B · pairSet241c S V`,  in fact `pairSet241c S V = |V|`.

The instance is the trivial frequency family `γ ≡ ∅` (`r = 0`), for
which `ker Φ_γ = G`, `span Γ = {0}`, `(i')` is the exact identity
`fiberDens = α`, and `(ii')` is `max_{ψ≠0} ‖rel_{2S} ψ‖ ≤ 1/2`.
`S` is the complement of two short intervals `I, I'` in `ZMod N`
(`N` odd, `|I| = |I'| = 3^k`), plus `V`, a Stanley (base-3, digits
`0/1`) subset of `I`.  `V` has no nontrivial 3-term arithmetic
progression, `S ∩ I = V`, `S ∩ I' = ∅`; hence for `a,b∈V`,
`a+b ∈ 2S` iff `(a+b)/2 ∈ S` iff `a = b` (the odd-sum case lands in
the empty hole `I'`).  So `pairSet = |V| = 2^k`, ratio `= 2^k → ∞`
with `α ≥ 31/32` fixed.  `(ii')` holds by the trivial triangle bound:
for `χ≠0`, `Σ_{S} conj χ = -Σ_{holes} conj χ + Σ_V conj χ`, of norm
`≤ 2·3^k + 2^k ≤ 3^{k+1}`, against `|S| ≥ N-2·3^k` with `N ≥ 16·3^k`.

So Sub507's `L²` hypothesis `(ii)` was load-bearing in shape, but at
the *produced* strength `θ ≤ (Dd)^198/(32N)` it is unachievable
(random `S` has `Σ_out‖rel_{2S}‖² ≈ 1/α`); the max-form `(ii')` is
achievable but insufficient.  A correct uniform lemma for the
produced tuples must use extra structure beyond `(i')+(ii')`
(e.g. the doubling/Freiman embedding of the produced `X''`, via a
GAP-box argument) — see the `.md`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub507Uniform
open Erdos787Analytic.Sub56PairEnergyDirect
open Erdos787Analytic.Sub215FourierPair
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub512Uniform2

set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

/-! ## §1. The corrected hypothesis package `Equip487` -/

/-- Frequency family empty (`r = 0`). -/
noncomputable def gammaEmpty487 {N : ℕ} [NeZero N] :
    Fin 0 → AddChar (ZMod N) ℂ :=
  Fin.elim0

/-- **Equip487**: the support-restricted fibre equidistribution `(i')`
for `2S = twoS38 S` (dilation), plus the max-form out-of-span bound
`(ii')`.  `(i')` is required only at points `t` whose `Φ_γ`-fibre meets
`S+S` (stated as `Φ_γ t = Φ_γ (a+b)` for some `a,b∈S`): exactly the
points at which the Sub507 span argument evaluates `fiberDens`,
namely `t = a+b` with `a,b∈V⊆S`. -/
def Equip487 {N : ℕ} [NeZero N] {r : ℕ} (γ : Fin r → AddChar (ZMod N) ℂ)
    (S : Finset (ZMod N)) (α : ℝ) : Prop :=
  S.Nonempty ∧
  ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) / (N : ℝ) = α ∧
  0 < α ∧
  (∀ t : ZMod N, (∃ a ∈ S, ∃ b ∈ S,
      coordMap γ t = coordMap γ (a + b)) →
    α / 2 ≤ fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) t ∧
    fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) t ≤ 2 * α) ∧
  (∀ ψ : AddChar (ZMod N) ℂ, ψ ∉ spanChars268 γ →
    ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ≤ 1 / 2)

/-! ## §2. Stanley sets: large 3-AP-free subsets of `[0, 3^k)` -/

/-- Stanley set: numbers `< 3^k` whose base-3 digits are `0` or `1`,
built by appending the *lowest* digit (for the AP induction). -/
def stanley487 : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (stanley487 k).image (fun t => 3 * t)
      ∪ (stanley487 k).image (fun t => 3 * t + 1)

theorem zero_mem_stanley487 (k : ℕ) : 0 ∈ stanley487 k := by
  induction k with
  | zero => simp [stanley487]
  | succ k ih =>
      simp only [stanley487, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨0, ih, by simp⟩

theorem stanley487_lt {k a : ℕ} (ha : a ∈ stanley487 k) : a < 3 ^ k := by
  induction k generalizing a with
  | zero =>
      simp [stanley487] at ha
      omega
  | succ k ih =>
      simp only [stanley487, Finset.mem_union, Finset.mem_image] at ha
      obtain (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) := ha
      · have := ih ht
        calc 3 * t < 3 * 3 ^ k := by omega
          _ = 3 ^ (k + 1) := by rw [pow_succ]; ring
      · have := ih ht
        calc 3 * t + 1 < 3 * 3 ^ k := by omega
          _ = 3 ^ (k + 1) := by rw [pow_succ]; ring

theorem stanley487_card (k : ℕ) : (stanley487 k).card = 2 ^ k := by
  induction k with
  | zero => simp [stanley487]
  | succ k ih =>
      have hdisj : Disjoint ((stanley487 k).image (fun t => 3 * t))
          ((stanley487 k).image (fun t => 3 * t + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        rw [Finset.mem_image] at hx hx2
        obtain ⟨a, -, rfl⟩ := hx
        obtain ⟨b, -, hb⟩ := hx2
        omega
      have h1 : (((stanley487 k).image (fun t => 3 * t)).card)
          = (stanley487 k).card := by
        apply Finset.card_image_of_injective
        intro a b hab
        change 3 * a = 3 * b at hab
        omega
      have h2 : (((stanley487 k).image (fun t => 3 * t + 1)).card)
          = (stanley487 k).card := by
        apply Finset.card_image_of_injective
        intro a b hab
        change 3 * a + 1 = 3 * b + 1 at hab
        omega
      simp only [stanley487, Finset.card_union_of_disjoint hdisj, h1, h2, ih,
        pow_succ]
      ring

/-- **Stanley sets are 3-AP-free**: `a + b = 2m` with `a,b,m` in the
Stanley set forces `a = b` (hence `a = b = m`).  Induction on digits:
`a₀+b₀ ≡ 2m₀ (mod 3)` with digits in `{0,1}` forces equal low digits. -/
theorem stanley487_ap_free {k a b m : ℕ} (ha : a ∈ stanley487 k)
    (hb : b ∈ stanley487 k) (hm : m ∈ stanley487 k)
    (h : a + b = 2 * m) : a = b := by
  induction k generalizing a b m with
  | zero =>
      simp [stanley487] at ha hb hm
      omega
  | succ k ih =>
      simp only [stanley487, Finset.mem_union, Finset.mem_image] at ha hb hm
      obtain (⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩) := ha <;>
        obtain (⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩) := hb <;>
        obtain (⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩) := hm
      all_goals
        (have h' : a' + b' = 2 * m' := by omega
         have := ih ha' hb' hm' h'
         omega)

/-! ## §3. The obstruction instance: `S = (G ∖ holes) ∪ V` -/

/-- Shift `(N+1)/2` as an element of `ZMod N` (start of the second hole). -/
noncomputable def shift487 (N : ℕ) : ZMod N :=
  (((N + 1) / 2 : ℕ) : ZMod N)

/-- First hole: representatives `[0, L)`. -/
noncomputable def interval487 {N : ℕ} [NeZero N] (L : ℕ) : Finset (ZMod N) :=
  (Finset.range L).image (fun a : ℕ => (a : ZMod N))

/-- Second hole: representatives `[(N+1)/2, (N+1)/2 + L)`. -/
noncomputable def interval2_487 {N : ℕ} [NeZero N] (L : ℕ) : Finset (ZMod N) :=
  (Finset.Ico ((N + 1) / 2) ((N + 1) / 2 + L)).image (fun a : ℕ => (a : ZMod N))

/-- The two holes for the `k`-th Stanley set (`L = 3^k`). -/
noncomputable def holes487 {N : ℕ} [NeZero N] (k : ℕ) : Finset (ZMod N) :=
  interval487 (3 ^ k) ∪ interval2_487 (3 ^ k)

/-- `V`: the Stanley set cast into `ZMod N`. -/
noncomputable def V487 {N : ℕ} [NeZero N] (k : ℕ) : Finset (ZMod N) :=
  (stanley487 k).image (fun a : ℕ => (a : ZMod N))

/-- `S`: everything except the two holes, plus `V` inside the first hole. -/
noncomputable def S487 {N : ℕ} [NeZero N] (k : ℕ) : Finset (ZMod N) :=
  (Finset.univ \ holes487 k) ∪ V487 k

/-- Density of `S487`. -/
noncomputable def alpha487 {N : ℕ} [NeZero N] (k : ℕ) : ℝ :=
  ((S487 (N := N) k).card : ℝ) / (N : ℝ)

section Params

variable {N k : ℕ} [NeZero N] (hNodd : Odd N) (hNk : 16 * 3 ^ k ≤ N)

include hNodd hNk in
theorem three_pow_pos487 : 0 < 3 ^ k := pow_pos (by norm_num) k

include hNodd hNk in
theorem three_pow_le_N487 : 3 ^ k ≤ N := by
  have h1 : 0 < 3 ^ k := pow_pos (by norm_num) k
  omega

include hNodd hNk in
theorem three_pow_lt_N487 : 3 ^ k < N := by
  have h1 : 0 < 3 ^ k := pow_pos (by norm_num) k
  omega

include hNodd in
theorem two_mul_shift487 : 2 * ((N + 1) / 2) = N + 1 := by
  obtain ⟨q, hq⟩ := hNodd
  omega

include hNodd hNk in
theorem shift_add_le487 : (N + 1) / 2 + 3 ^ k ≤ N := by
  have h1 : 0 < 3 ^ k := pow_pos (by norm_num) k
  omega

include hNodd hNk in
theorem le_shift487 : 3 ^ k ≤ (N + 1) / 2 := by
  have h1 : 0 < 3 ^ k := pow_pos (by norm_num) k
  omega

/-- Membership in a cast image of naturals, via `ZMod.val`. -/
theorem mem_cast_image_iff487 {A : Finset ℕ} (hA : ∀ a ∈ A, a < N)
    {x : ZMod N} : x ∈ A.image (fun a : ℕ => (a : ZMod N)) ↔ x.val ∈ A := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [ZMod.val_natCast_of_lt (hA a ha)]
  · intro hx
    exact ⟨x.val, hx, by simp⟩

include hNodd hNk in
theorem mem_interval487 {x : ZMod N} :
    x ∈ interval487 (3 ^ k) ↔ x.val < 3 ^ k := by
  have hA : ∀ a ∈ Finset.range (3 ^ k), a < N :=
    fun a ha => lt_of_lt_of_le (Finset.mem_range.mp ha) (three_pow_le_N487 hNodd hNk)
  simpa [interval487, Finset.mem_range] using
    (mem_cast_image_iff487 (N := N) hA)

include hNodd hNk in
theorem mem_interval2_487 {x : ZMod N} :
    x ∈ interval2_487 (3 ^ k) ↔
      (N + 1) / 2 ≤ x.val ∧ x.val < (N + 1) / 2 + 3 ^ k := by
  have hA : ∀ a ∈ Finset.Ico ((N + 1) / 2) ((N + 1) / 2 + 3 ^ k), a < N := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have := shift_add_le487 hNodd hNk
    omega
  simpa [interval2_487, Finset.mem_Ico] using
    (mem_cast_image_iff487 (N := N) hA)

include hNodd hNk in
theorem interval_card487 : (interval487 (N := N) (3 ^ k)).card = 3 ^ k := by
  unfold interval487
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have haN : a < N :=
    lt_of_lt_of_le (Finset.mem_range.mp ha) (three_pow_le_N487 hNodd hNk)
  have hbN : b < N :=
    lt_of_lt_of_le (Finset.mem_range.mp hb) (three_pow_le_N487 hNodd hNk)
  have := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hbN] at this

include hNodd hNk in
theorem interval2_card487 : (interval2_487 (N := N) (3 ^ k)).card = 3 ^ k := by
  unfold interval2_487
  rw [Finset.card_image_of_injOn, Nat.card_Ico]
  · simp
  · intro a ha b hb hab
    have ha := Finset.mem_Ico.mp (Finset.mem_coe.mp ha)
    have hb := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
    have hle := shift_add_le487 hNodd hNk
    have haN : a < N := by omega
    have hbN : b < N := by omega
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hbN] at this

include hNodd hNk in
theorem intervals_disjoint487 :
    Disjoint (interval487 (N := N) (3 ^ k)) (interval2_487 (N := N) (3 ^ k)) := by
  rw [Finset.disjoint_left]
  intro x hx hx2
  rw [mem_interval487 hNodd hNk] at hx
  rw [mem_interval2_487 hNodd hNk] at hx2
  have := le_shift487 hNodd hNk
  omega

include hNodd hNk in
theorem holes_card487 : (holes487 (N := N) k).card = 2 * 3 ^ k := by
  unfold holes487
  rw [Finset.card_union_of_disjoint (intervals_disjoint487 hNodd hNk),
    interval_card487 hNodd hNk, interval2_card487 hNodd hNk]
  ring

include hNodd hNk in
theorem mem_V487 {x : ZMod N} : x ∈ V487 (N := N) k ↔ x.val ∈ stanley487 k := by
  have hA : ∀ a ∈ stanley487 k, a < N :=
    fun a ha => lt_of_lt_of_le (stanley487_lt ha) (three_pow_le_N487 hNodd hNk)
  exact mem_cast_image_iff487 (N := N) hA

include hNodd hNk in
theorem V487_card : (V487 (N := N) k).card = 2 ^ k := by
  unfold V487
  rw [Finset.card_image_of_injOn, stanley487_card]
  intro a ha b hb hab
  have haN : a < N :=
    lt_of_lt_of_le (stanley487_lt ha) (three_pow_le_N487 hNodd hNk)
  have hbN : b < N :=
    lt_of_lt_of_le (stanley487_lt hb) (three_pow_le_N487 hNodd hNk)
  have := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hbN] at this

include hNodd hNk in
theorem V487_subset_interval487 : V487 (N := N) k ⊆ interval487 (3 ^ k) := by
  intro x hx
  rw [mem_V487 hNodd hNk] at hx
  rw [mem_interval487 hNodd hNk]
  exact stanley487_lt hx

include hNodd hNk in
theorem V487_subset_holes487 : V487 (N := N) k ⊆ holes487 k := by
  intro x hx
  exact Finset.mem_union_left _ (V487_subset_interval487 hNodd hNk hx)

include hNodd hNk in
theorem S487_card : (S487 (N := N) k).card = N - 2 * 3 ^ k + 2 ^ k := by
  have hdisj : Disjoint (Finset.univ \ holes487 (N := N) k) (V487 (N := N) k) := by
    rw [Finset.disjoint_left]
    intro x hx hxV
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (V487_subset_holes487 hNodd hNk hxV)
  unfold S487
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, ZMod.card N, holes_card487 hNodd hNk, V487_card hNodd hNk]

include hNodd hNk in
theorem S487_nonempty : (S487 (N := N) k).Nonempty := by
  refine ⟨((0 : ℕ) : ZMod N), ?_⟩
  apply Finset.mem_union_right
  rw [mem_V487 hNodd hNk]
  simpa using zero_mem_stanley487 k

include hNodd hNk in
theorem eq_V487_of_mem_S487_interval {x : ZMod N} (hxS : x ∈ S487 (N := N) k)
    (hxI : x ∈ interval487 (3 ^ k)) : x ∈ V487 (N := N) k := by
  unfold S487 at hxS
  rcases Finset.mem_union.mp hxS with h | h
  · rw [Finset.mem_sdiff] at h
    exact absurd (Finset.mem_union_left _ hxI) h.2
  · exact h

include hNodd hNk in
theorem not_mem_S487_interval2 {x : ZMod N} (hxS : x ∈ S487 (N := N) k)
    (hxI : x ∈ interval2_487 (3 ^ k)) : False := by
  unfold S487 at hxS
  rcases Finset.mem_union.mp hxS with h | h
  · rw [Finset.mem_sdiff] at h
    exact h.2 (Finset.mem_union_right _ hxI)
  · have hxI1 : x ∈ interval487 (3 ^ k) :=
      V487_subset_interval487 hNodd hNk h
    exact Finset.disjoint_left.mp (intervals_disjoint487 hNodd hNk) hxI1 hxI

include hNodd hNk in
theorem V487_subset_S487 : V487 (N := N) k ⊆ S487 (N := N) k := by
  intro x hx
  unfold S487
  exact Finset.mem_union_right _ hx

include hNodd hNk in
theorem double_inj487 : Function.Injective (fun z : ZMod N => z + z) :=
  Erdos787Analytic.injective_add_self_of_odd hNodd

/-! ## §4. `pairSet241c S487 V487 = |V487|`: off-diagonal pairs are excluded -/

include hNodd hNk in
theorem pairSet487_eq_card :
    Sub241cPairstep.pairSet241c (S487 (N := N) k) (V487 (N := N) k)
      = ((V487 (N := N) k).card : ℝ) := by
  have hfilter : ((V487 (N := N) k ×ˢ V487 (N := N) k).filter
        (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 (S487 (N := N) k)))
      = (V487 (N := N) k).image (fun a => (a, a)) := by
    ext p
    obtain ⟨x, y⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨⟨hxV, hyV⟩, hmem⟩ := h
      have hxV' := hxV
      have hyV' := hyV
      rw [V487, Finset.mem_image] at hxV hyV
      obtain ⟨va, hva, rfl⟩ := hxV
      obtain ⟨vb, hvb, rfl⟩ := hyV
      rw [Sub38ExtensionEnergy.twoS38, Finset.mem_image] at hmem
      obtain ⟨s, hsS, hseq⟩ := hmem
      change s + s = (va : ZMod N) + (vb : ZMod N) at hseq
      have hvaL : va < 3 ^ k := stanley487_lt hva
      have hvbL : vb < 3 ^ k := stanley487_lt hvb
      rcases Nat.even_or_odd (va + vb) with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- even sum: midpoint `m` lies in the first hole, hence in `V`
        have hmL : m < 3 ^ k := by omega
        have hmN : m < N :=
          lt_of_lt_of_le hmL (three_pow_le_N487 hNodd hNk)
        have hdouble : s + s = (m : ZMod N) + (m : ZMod N) := by
          rw [hseq, ← Nat.cast_add, ← Nat.cast_add, hm]
        have hs_eq : s = (m : ZMod N) := double_inj487 hNodd hNk hdouble
        have hmI : (m : ZMod N) ∈ interval487 (3 ^ k) := by
          rw [mem_interval487 hNodd hNk, ZMod.val_natCast_of_lt hmN]
          exact hmL
        have hmV : (m : ZMod N) ∈ V487 (N := N) k := by
          apply eq_V487_of_mem_S487_interval hNodd hNk _ hmI
          rwa [hs_eq] at hsS
        have hmStan : m ∈ stanley487 k := by
          have h := (mem_V487 hNodd hNk).mp hmV
          rwa [ZMod.val_natCast_of_lt hmN] at h
        have hab : va = vb :=
          stanley487_ap_free hva hvb hmStan (by omega)
        exact ⟨(va : ZMod N), hxV', by simp [hab]⟩
      · -- odd sum: midpoint (mod N) lies in the second, empty hole
        have hmL : m < 3 ^ k := by omega
        have h2shift := two_mul_shift487 hNodd (N := N)
        set c : ZMod N := (((N + 1) / 2 + m : ℕ) : ZMod N) with hcdef
        have hcI2 : c ∈ interval2_487 (3 ^ k) := by
          rw [mem_interval2_487 hNodd hNk]
          have hcm : c.val = (N + 1) / 2 + m := by
            rw [hcdef, ZMod.val_natCast_of_lt]
            have hle := shift_add_le487 hNodd hNk
            omega
          rw [hcm]
          constructor <;> omega
        have hdc : c + c = (va : ZMod N) + (vb : ZMod N) := by
          calc c + c = ((2 * ((N + 1) / 2 + m) : ℕ) : ZMod N) := by
                rw [hcdef]; push_cast; ring
            _ = ((N + (2 * m + 1) : ℕ) : ZMod N) := by
                congr 1
                omega
            _ = ((2 * m + 1 : ℕ) : ZMod N) := by
                push_cast
                simp
            _ = ((va + vb : ℕ) : ZMod N) := by rw [hm]
            _ = (va : ZMod N) + (vb : ZMod N) := by push_cast; ring
        have hs_eq : s = c := double_inj487 hNodd hNk (hseq.trans hdc.symm)
        rw [hs_eq] at hsS
        exact (not_mem_S487_interval2 hNodd hNk hsS hcI2).elim
    · rintro ⟨a, haV, hx, hy⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hx]; exact haV
      · rw [← hy]; exact haV
      · rw [← hx, ← hy]
        unfold Sub38ExtensionEnergy.twoS38
        exact Finset.mem_image_of_mem _ (V487_subset_S487 hNodd hNk haV)
  unfold Sub241cPairstep.pairSet241c
  rw [hfilter, Finset.card_image_of_injOn]
  · intro a _ b _ hab
    exact congrArg Prod.fst hab

/-! ## §5. Fourier bound `(ii')` and `Equip487` for the instance -/

theorem norm_sum_conj_char_le487 {A : Finset (ZMod N)} (χ : AddChar (ZMod N) ℂ) :
    ‖∑ x ∈ A, (starRingEnd ℂ) (χ x)‖ ≤ (A.card : ℝ) := by
  calc ‖∑ x ∈ A, (starRingEnd ℂ) (χ x)‖
      ≤ ∑ x ∈ A, ‖(starRingEnd ℂ) (χ x)‖ := norm_sum_le _ _
    _ = (A.card : ℝ) := by
        simp [AddChar.norm_apply]

include hNodd hNk in
theorem rel_twoS487_eq {S : Finset (ZMod N)} (hS : S.Nonempty)
    (ψ : AddChar (ZMod N) ℂ) :
    relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ
      = relCoeff264 S (ψ + ψ) := by
  have hT : (Sub38ExtensionEnergy.twoS38 S).Nonempty := hS.image _
  rw [relCoeff264_apply442 hT, relCoeff264_apply442 hS, card_twoS38 hNodd]
  congr 1
  unfold Sub38ExtensionEnergy.twoS38
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [AddChar.map_add_eq_mul]
  · intro x _ y _ hxy
    change x + x = y + y at hxy
    exact double_inj487 hNodd hNk hxy

include hNodd hNk in
theorem norm_rel_S487_le {χ : AddChar (ZMod N) ℂ} (hχ : χ ≠ 0) :
    ‖relCoeff264 (S487 (N := N) k) χ‖ ≤ 1 / 2 := by
  have hSne : (S487 (N := N) k).Nonempty := S487_nonempty hNodd hNk
  have hdisj : Disjoint (Finset.univ \ holes487 (N := N) k) (V487 (N := N) k) := by
    rw [Finset.disjoint_left]
    intro x hx hxV
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (V487_subset_holes487 hNodd hNk hxV)
  have hχsum : (∑ x : ZMod N, χ x) = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
  have hzero : (∑ x : ZMod N, (starRingEnd ℂ) (χ x)) = 0 := by
    have h := congrArg (starRingEnd ℂ) hχsum
    simpa [map_sum] using h
  have hsplit := Finset.sum_sdiff
    (f := fun x : ZMod N => (starRingEnd ℂ) (χ x))
    (Finset.subset_univ (holes487 (N := N) k))
  rw [hzero] at hsplit
  have hsdiff_eq : (∑ x ∈ Finset.univ \ holes487 (N := N) k,
        (starRingEnd ℂ) (χ x))
      = -(∑ x ∈ holes487 (N := N) k, (starRingEnd ℂ) (χ x)) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hsumS : (∑ x ∈ S487 (N := N) k, (starRingEnd ℂ) (χ x))
      = -(∑ x ∈ holes487 (N := N) k, (starRingEnd ℂ) (χ x))
        + ∑ x ∈ V487 (N := N) k, (starRingEnd ℂ) (χ x) := by
    unfold S487
    rw [Finset.sum_union hdisj, hsdiff_eq]
  have hnormsum : ‖∑ x ∈ S487 (N := N) k, (starRingEnd ℂ) (χ x)‖
      ≤ ((holes487 (N := N) k).card : ℝ) + ((V487 (N := N) k).card : ℝ) := by
    calc ‖∑ x ∈ S487 (N := N) k, (starRingEnd ℂ) (χ x)‖
        = ‖-(∑ x ∈ holes487 (N := N) k, (starRingEnd ℂ) (χ x))
            + ∑ x ∈ V487 (N := N) k, (starRingEnd ℂ) (χ x)‖ := by rw [hsumS]
      _ ≤ ‖∑ x ∈ holes487 (N := N) k, (starRingEnd ℂ) (χ x)‖
            + ‖∑ x ∈ V487 (N := N) k, (starRingEnd ℂ) (χ x)‖ := by
          have h := norm_add_le
            (-(∑ x ∈ holes487 (N := N) k, (starRingEnd ℂ) (χ x)))
            (∑ x ∈ V487 (N := N) k, (starRingEnd ℂ) (χ x))
          simpa using h
      _ ≤ ((holes487 (N := N) k).card : ℝ)
            + ((V487 (N := N) k).card : ℝ) :=
          add_le_add (norm_sum_conj_char_le487 χ) (norm_sum_conj_char_le487 χ)
  have hScardge : (N : ℝ) - 2 * (3 ^ k : ℝ) ≤ ((S487 (N := N) k).card : ℝ) := by
    have hnat : N - 2 * 3 ^ k ≤ (S487 (N := N) k).card := by
      rw [S487_card hNodd hNk]
      exact Nat.le_add_right _ _
    have hcast : (((N - 2 * 3 ^ k : ℕ)) : ℝ) ≤ ((S487 (N := N) k).card : ℝ) :=
      by exact_mod_cast hnat
    have hsub : ((N - 2 * 3 ^ k : ℕ) : ℝ) = (N : ℝ) - 2 * (3 ^ k : ℝ) := by
      rw [Nat.cast_sub (by have h1 : 0 < 3 ^ k := pow_pos (by norm_num) k; omega)]
      push_cast
      ring
    rwa [hsub] at hcast
  have hVle : (2 ^ k : ℝ) ≤ (3 ^ k : ℝ) := by
    have h : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    exact_mod_cast h
  have hSpos : (0 : ℝ) < ((S487 (N := N) k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  rw [relCoeff264_apply442 hSne]
  have hnormrel : ‖(((S487 (N := N) k).card : ℂ))⁻¹
        * ∑ x ∈ S487 (N := N) k, (starRingEnd ℂ) (χ x)‖
      = ‖∑ x ∈ S487 (N := N) k, (starRingEnd ℂ) (χ x)‖
        / ((S487 (N := N) k).card : ℝ) := by
    simp only [norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    rw [mul_comm]
  rw [hnormrel, div_le_iff₀ hSpos]
  have hholes : ((holes487 (N := N) k).card : ℝ) = 2 * (3 ^ k : ℝ) := by
    rw [holes_card487 hNodd hNk]
    push_cast
    ring
  have hVcard : ((V487 (N := N) k).card : ℝ) = (2 ^ k : ℝ) := by
    rw [V487_card hNodd hNk]
    push_cast
    ring
  have hNkR : 16 * (3 ^ k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNk
  have h3pos : (0 : ℝ) < (3 ^ k : ℝ) := by positivity
  linarith [hnormsum, hScardge, hVle, hNkR, h3pos]

theorem coordKer_gammaEmpty487 :
    coordKer (gammaEmpty487 (N := N)) = Finset.univ := by
  ext y
  simp only [Finset.mem_univ, iff_true]
  rw [mem_coordKer]
  intro i
  exact Fin.elim0 i

theorem fiberDens_gammaEmpty487 (T : Finset (ZMod N)) (t : ZMod N) :
    fiberDens486 (gammaEmpty487 (N := N)) T t
      = (T.card : ℝ) / (N : ℝ) := by
  have hcard : ((Finset.univ.filter (fun h => t + h ∈ T))).card = T.card := by
    apply Finset.card_bij (fun h _ => t + h)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      exact hh
    · intro a _ b _ hab
      have h := congrArg (fun z : ZMod N => -t + z) hab
      simpa using h
    · intro s hs
      refine ⟨s - t, ?_, by simp⟩
      simp [hs]
  unfold fiberDens486
  rw [coordKer_gammaEmpty487, hcard, Finset.card_univ, ZMod.card]

include hNodd hNk in
theorem alpha487_pos : 0 < alpha487 (N := N) k := by
  unfold alpha487
  apply div_pos
  · exact_mod_cast Finset.card_pos.mpr (S487_nonempty hNodd hNk)
  · exact_mod_cast NeZero.pos N

include hNodd hNk in
theorem equip487_S487 :
    Equip487 (gammaEmpty487 (N := N)) (S487 (N := N) k) (alpha487 (N := N) k) := by
  have hSne : (S487 (N := N) k).Nonempty := S487_nonempty hNodd hNk
  have hαpos : 0 < alpha487 (N := N) k := alpha487_pos hNodd hNk
  refine ⟨hSne, ?_, hαpos, ?_, ?_⟩
  · unfold alpha487
    rw [card_twoS38 hNodd]
  · intro t _
    have hdens : fiberDens486 (gammaEmpty487 (N := N))
          (Sub38ExtensionEnergy.twoS38 (S487 (N := N) k)) t
        = alpha487 (N := N) k := by
      rw [fiberDens_gammaEmpty487]
      unfold alpha487
      rw [card_twoS38 hNodd]
    rw [hdens]
    constructor <;> linarith [hαpos]
  · intro ψ hψout
    have hψne : ψ ≠ 0 := by
      by_contra hψ0
      apply hψout
      rw [mem_spanChars268]
      intro y _
      rw [hψ0]
      simp
    have hχne : ψ + ψ ≠ 0 := by
      intro hzero
      have hinj := addChar_add_self_injective215 hNodd
      apply hψne
      apply hinj
      simpa using hzero
    rw [rel_twoS487_eq hNodd hNk hSne ψ]
    exact norm_rel_S487_le hNodd hNk hχne

include hNodd hNk in
theorem alpha487_ge_half : (1 : ℝ) / 2 ≤ alpha487 (N := N) k := by
  have hnat : N - 2 * 3 ^ k ≤ (S487 (N := N) k).card := by
    rw [S487_card hNodd hNk]
    exact Nat.le_add_right _ _
  have hcast : (((N - 2 * 3 ^ k : ℕ)) : ℝ) ≤ ((S487 (N := N) k).card : ℝ) :=
    by exact_mod_cast hnat
  have hsub : ((N - 2 * 3 ^ k : ℕ) : ℝ) = (N : ℝ) - 2 * (3 ^ k : ℝ) := by
    rw [Nat.cast_sub (by have h1 : 0 < 3 ^ k := pow_pos (by norm_num) k; omega)]
    push_cast
    ring
  rw [hsub] at hcast
  have hNkR : 16 * (3 ^ k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNk
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold alpha487
  rw [le_div_iff₀ hNpos]
  linarith [hcast, hNkR]

include hNodd hNk in
theorem ratio_gt487_of_lt {B : ℝ} (hB : B < (2 : ℝ) ^ k) :
    B * Sub241cPairstep.pairSet241c (S487 (N := N) k) (V487 (N := N) k)
      < ((V487 (N := N) k).card : ℝ) ^ 2 := by
  rw [pairSet487_eq_card hNodd hNk, V487_card hNodd hNk]
  push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc B * (2 : ℝ) ^ k < (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
        mul_lt_mul_of_pos_right hB hpos
    _ = ((2 : ℝ) ^ k) ^ 2 := by ring

end Params

/-! ## §6. Obstruction for every bound `B`, in particular `(Dd kf)^198` -/

/-- For every real bound `B` there is an `Equip487` instance (with
`α ≥ 1/2`) and `V ⊆ S` violating `|V|² ≤ B·pairSet`: take
`2^k > B` and `N = 64·3^k+1`. -/
theorem exists_equip487_not_uniform487 (B : ℝ) :
    ∃ k : ℕ,
      Equip487 (gammaEmpty487 (N := 64 * 3 ^ k + 1))
          (S487 (N := 64 * 3 ^ k + 1) k) (alpha487 (N := 64 * 3 ^ k + 1) k) ∧
      (1 : ℝ) / 2 ≤ alpha487 (N := 64 * 3 ^ k + 1) k ∧
      ¬ (∀ V ⊆ S487 (N := 64 * 3 ^ k + 1) k,
          ((V.card : ℝ)) ^ 2
            ≤ B * Sub241cPairstep.pairSet241c (S487 (N := 64 * 3 ^ k + 1) k) V) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (show (1 : ℝ) < 2 by norm_num)
  have h3pos : 0 < 3 ^ k := pow_pos (by norm_num) k
  have hNodd : Odd (64 * 3 ^ k + 1) := ⟨32 * 3 ^ k, by ring⟩
  have hNk : 16 * 3 ^ k ≤ 64 * 3 ^ k + 1 := by omega
  refine ⟨k, equip487_S487 hNodd hNk, alpha487_ge_half hNodd hNk, ?_⟩
  intro hall
  have hsub : V487 (N := 64 * 3 ^ k + 1) k ⊆ S487 (N := 64 * 3 ^ k + 1) k :=
    V487_subset_S487 hNodd hNk
  have h := hall (V487 (N := 64 * 3 ^ k + 1) k) hsub
  have hgt := ratio_gt487_of_lt hNodd hNk hk
  linarith [h, hgt]

/-- Specialisation to the produced loss bound: for `1 ≤ kf` there is an
`Equip487` instance above the produced density floor
`α ≥ 1/(544 (Dd kf)^4)` (indeed `α ≥ 1/2`) violating the uniform bound
with `B = (Dd kf)^198`.  Hence no proof of `uniformZMod487` with
`Lam' ≤ (Dd kf)^198` from `(i')+(ii')` alone can exist. -/
theorem exists_equip487_not_uniform487_dd198 {kf : ℕ} (hkf : 1 ≤ kf) :
    ∃ k : ℕ,
      Equip487 (gammaEmpty487 (N := 64 * 3 ^ k + 1))
          (S487 (N := 64 * 3 ^ k + 1) k) (alpha487 (N := 64 * 3 ^ k + 1) k) ∧
      1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ alpha487 (N := 64 * 3 ^ k + 1) k ∧
      ¬ (∀ V ⊆ S487 (N := 64 * 3 ^ k + 1) k,
          ((V.card : ℝ)) ^ 2
            ≤ (Sub69MdblBound.Dd kf) ^ 198
              * Sub241cPairstep.pairSet241c (S487 (N := 64 * 3 ^ k + 1) k) V) := by
  obtain ⟨k, hE, hαhalf, hnot⟩ :=
    exists_equip487_not_uniform487 ((Sub69MdblBound.Dd kf) ^ 198)
  refine ⟨k, hE, ?_, hnot⟩
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hkf
  have hle544 : (544 : ℝ) ≤ 544 * (Sub69MdblBound.Dd kf) ^ 4 := by
    have h := one_le_pow₀ hDd1 (n := 4)
    nlinarith [h]
  have hfloor : 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) ≤ 1 / 544 :=
    one_div_le_one_div_of_le (by norm_num) hle544
  linarith [hfloor, hαhalf]

end Erdos787Analytic.Sub512Uniform2

#print axioms Erdos787Analytic.Sub512Uniform2.pairSet487_eq_card
#print axioms Erdos787Analytic.Sub512Uniform2.equip487_S487
#print axioms Erdos787Analytic.Sub512Uniform2.exists_equip487_not_uniform487
#print axioms Erdos787Analytic.Sub512Uniform2.exists_equip487_not_uniform487_dd198
