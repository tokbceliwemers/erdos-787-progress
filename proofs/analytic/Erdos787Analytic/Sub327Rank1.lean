import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub313B2

/-!
# Sub270 (rank-1 field `hRank1Needed269`): the field as stated is FALSE

Scratch only: `C:\Temp\opencode\sub270_rank1.lean` (+ report
`C:\Temp\opencode\sub270_rank1.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub270_rank1.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim field (`Sub322KmRecord2.lean:264-269`, record parameters
`K63 Cprog Csize C10 Cd2 Cr Css`, `ManyPropsWeak` from Sub313B2,
`StepProps269` from Sub322 lines 79-86)

```lean
  hRank1Needed269 : ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      ManyPropsWeak (1 / 2) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
```

## Main result: this is false for every choice of the parameters

Counterexample family (all `k ≥ 1`): `N = 4k+1`, `A = [1,N] \ {2k+1}`
(the interval with its centre removed), in `Fin 1 → ℤ`.

* `|A| = 4k`, `μ = 4k/(4k+1)`, `midCount(A) ≤ 8k² − 4k + 1` (pair
  counting: even-sum pairs in `[1,N]²` number `(2k+1)² + (2k)²`, and
  the three disjoint families {midpoint = centre, both endpoints in
  `A`}, {first endpoint = centre}, {second endpoint = centre}
  contribute `4k + 2k + 2k` pairs outside the good count).
* `¬ ManyPropsWeak (1/2)`: `(1/2)μ|A|² = 32k³/(4k+1) > 8k²−4k+1`
  since `(8k²−4k+1)(4k+1) = 32k³ − 8k² + 1 < 32k³` for `k ≥ 1`.
* For `k > 256`, `μ = 4k/(4k+1) > 1024/1025`, so
  `(1 + 1/1024)·μ > 1 ≥ density265 c'` for every `c'`: the step
  disjunct of `StepProps269` is impossible for *any* `c'`
  (its density component alone), irrespective of
  `K63, Csize, C10, Cd2, Cr` and of the size/rank/midCount components.

Hence `hRank1Needed269_false` below: the `∀`-statement of the field
is false at `d0 = 1, k = 512` (`N = 2049`, `μ = 2048/2049`), for all
record parameters. Any repair must weaken `κ = 1/2` (the hole family
has `midCount/(μ|A|²) → 1/2⁻`) and/or change the density-increment
factor, and/or restrict the density regime.

## Positive fragments also proved here (the "available route" pieces)

* `many_of_small270`: diagonal triples give `midCount ≥ |A|`, hence
  `ManyPropsWeak (1/2)` whenever `μ·|A| ≤ 2` (small-set regime).
* `loss269_one_ge_one`: at rank 1, `loss269 ≥ 1` under the record
  nonnegativity fields, so `2^{-loss} ≤ 1/2`.
* `exists_step_of_prefix_gain270`: the prefix-sub-box construction
  of a step: if a prefix box `[1,t]` (anchored, no translation
  needed) has density `≥ (1+1/1024)μ` and retains
  `≥ 2^{-loss269}·|A|` points, then `c' = ⟨1, [t], A ∩ [t]⟩`
  satisfies `StepProps269` (midCount monotonicity is
  `midCount261_mono`). Halving gives density `≥ μ` on some half;
  the strict `(1+1/1024)` gain and the retention are the genuine
  remaining inputs (not available in general: see the hole family,
  where no step exists at all).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub322KmRecord2

namespace Erdos787Analytic.Sub327Rank1

/-! ## §1. The hole family: definitions -/

/-- Interval `[1, 4k+1]` in `ℤ`. -/
def I270 (k : ℕ) : Finset ℤ := Finset.Icc 1 (4 * (k : ℤ) + 1)

/-- Centre of `[1, 4k+1]`. -/
def ctr270 (k : ℕ) : ℤ := 2 * (k : ℤ) + 1

/-- The hole set `[1,4k+1] \ {centre}` in `ℤ`. -/
def S270 (k : ℕ) : Finset ℤ := (I270 k).erase (ctr270 k)

/-- Embedding `ℤ → (Fin 1 → ℤ)`. -/
def emb270 (x : ℤ) : Fin 1 → ℤ := fun _ => x

/-- The hole set as a subset of `Fin 1 → ℤ`. -/
def A270 (k : ℕ) : Finset (Fin 1 → ℤ) := (S270 k).image emb270

/-- Box sides for the hole family. -/
def Ns270 (k : ℕ) : Fin 1 → ℕ := fun _ => 4 * k + 1

/-- Odd points of `[1,4k+1]`, as an explicit image. -/
def Odd270 (k : ℕ) : Finset ℤ :=
  (Finset.range (2 * k + 1)).image (fun i : ℕ => 2 * (i : ℤ) + 1)

/-- Even points of `[1,4k+1]`, as an explicit image. -/
def Even270 (k : ℕ) : Finset ℤ :=
  (Finset.range (2 * k)).image (fun i : ℕ => 2 * (i : ℤ) + 2)

/-- Even-sum pairs in `[1,4k+1]²`. -/
def E270 (k : ℕ) : Finset (ℤ × ℤ) :=
  ((I270 k) ×ˢ (I270 k)).filter (fun q => Even (q.1 + q.2))

/-- Good pairs for the hole set: even sum, midpoint in the set.
Its cardinality is `midCount261 (A270 k)` (lemma `midCount270_eq`). -/
def G270 (k : ℕ) : Finset (ℤ × ℤ) :=
  ((S270 k) ×ˢ (S270 k)).filter
    (fun q => Even (q.1 + q.2) ∧ (q.1 + q.2) / 2 ∈ S270 k)

/-- Pairs in `[1,N]²` whose midpoint is the centre, endpoints in `S`. -/
def E1270 (k : ℕ) : Finset (ℤ × ℤ) :=
  ((I270 k) ×ˢ (I270 k)).filter
    (fun q => q.1 + q.2 = 2 * ctr270 k ∧ q.1 ∈ S270 k ∧ q.2 ∈ S270 k)

/-- Pairs `(centre, y)` with `y` odd, `y ≠ centre`. -/
def E2270 (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Odd270 k).erase (ctr270 k)).image (fun y => (ctr270 k, y))

/-- Pairs `(x, centre)` with `x` odd, `x ≠ centre`. -/
def E3270 (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Odd270 k).erase (ctr270 k)).image (fun x => (x, ctr270 k))

theorem mem_I270 {k : ℕ} {x : ℤ} :
    x ∈ I270 k ↔ 1 ≤ x ∧ x ≤ 4 * (k : ℤ) + 1 := by
  simp [I270, Finset.mem_Icc]

theorem mem_S270 {k : ℕ} {x : ℤ} :
    x ∈ S270 k ↔ 1 ≤ x ∧ x ≤ 4 * (k : ℤ) + 1 ∧ x ≠ ctr270 k := by
  simp only [S270, Finset.mem_erase, mem_I270]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, h1, h2⟩

theorem ctr270_mem_I270 (k : ℕ) : ctr270 k ∈ I270 k := by
  rw [mem_I270]
  unfold ctr270
  omega

theorem card_I270 (k : ℕ) : (I270 k).card = 4 * k + 1 := by
  unfold I270
  rw [Int.card_Icc]
  have h : (4 * (k : ℤ) + 1 + 1 - 1) = ((4 * k + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h, Int.toNat_natCast]

theorem card_S270 (k : ℕ) : (S270 k).card = 4 * k := by
  unfold S270
  rw [Finset.card_erase_of_mem (ctr270_mem_I270 k), card_I270]
  omega

theorem emb270_injective : Function.Injective emb270 := by
  intro x y h
  have h0 := congrFun h 0
  simpa [emb270] using h0

theorem mem_A270 {k : ℕ} {x : ℤ} :
    emb270 x ∈ A270 k ↔ x ∈ S270 k := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
    have : y = x := emb270_injective hyx
    subst this
    exact hy
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem A270_subset_box (k : ℕ) : A270 k ⊆ box261 (Ns270 k) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_S270] at hx
  rw [mem_box261]
  intro i
  refine ⟨hx.1, ?_⟩
  have hcast : ((Ns270 k i : ℕ) : ℤ) = 4 * (k : ℤ) + 1 := by
    simp [Ns270]
  rw [hcast]
  exact hx.2.1

theorem card_box270 (k : ℕ) : (box261 (Ns270 k)).card = 4 * k + 1 := by
  rw [card_box261]
  simp [Ns270]

theorem card_A270 (k : ℕ) : (A270 k).card = 4 * k := by
  unfold A270
  rw [Finset.card_image_of_injOn emb270_injective.injOn, card_S270]

theorem density270 (k : ℕ) :
    density261 (A270 k) (box261 (Ns270 k))
      = (4 * (k : ℝ)) / (4 * (k : ℝ) + 1) := by
  simp [density261, card_A270, card_box270]

/-! ## §2. Parity counts and the even-pair count -/

theorem mem_Odd270 {k : ℕ} {x : ℤ} :
    x ∈ Odd270 k ↔ 1 ≤ x ∧ x ≤ 4 * (k : ℤ) + 1 ∧ Odd x := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hi
    refine ⟨by omega, by omega, ⟨(i : ℤ), rfl⟩⟩
  · rintro ⟨h1, h2, m, hm⟩
    refine Finset.mem_image.mpr ⟨m.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · have hm0 : (0 : ℤ) ≤ m := by omega
      rw [Int.toNat_of_nonneg hm0]
      omega

theorem mem_Even270 {k : ℕ} {x : ℤ} :
    x ∈ Even270 k ↔ 1 ≤ x ∧ x ≤ 4 * (k : ℤ) + 1 ∧ Even x := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hi
    refine ⟨by omega, by omega, ⟨(i : ℤ) + 1, by ring⟩⟩
  · rintro ⟨h1, h2, m, hm⟩
    refine Finset.mem_image.mpr ⟨(m - 1).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · have hm0 : (0 : ℤ) ≤ m - 1 := by omega
      rw [Int.toNat_of_nonneg hm0]
      omega

theorem card_Odd270 (k : ℕ) : (Odd270 k).card = 2 * k + 1 := by
  have hinj : Function.Injective (fun i : ℕ => 2 * (i : ℤ) + 1) := by
    intro i j h
    have h2 : 2 * (i : ℤ) + 1 = 2 * (j : ℤ) + 1 := h
    omega
  unfold Odd270
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem card_Even270 (k : ℕ) : (Even270 k).card = 2 * k := by
  have hinj : Function.Injective (fun i : ℕ => 2 * (i : ℤ) + 2) := by
    intro i j h
    have h2 : 2 * (i : ℤ) + 2 = 2 * (j : ℤ) + 2 := h
    omega
  unfold Even270
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem ctr270_mem_Odd270 (k : ℕ) : ctr270 k ∈ Odd270 k := by
  rw [mem_Odd270]
  refine ⟨by unfold ctr270; omega, by unfold ctr270; omega, ⟨(k : ℤ), rfl⟩⟩

theorem E270_eq (k : ℕ) :
    E270 k = ((Odd270 k) ×ˢ (Odd270 k)) ∪ ((Even270 k) ×ˢ (Even270 k)) := by
  ext ⟨x, y⟩
  simp only [E270, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
    mem_Odd270, mem_Even270, mem_I270]
  constructor
  · rintro ⟨⟨hxI, hyI⟩, heven⟩
    rcases Int.even_or_odd x with hx | hx
    · rcases Int.even_or_odd y with hy | hy
      · exact Or.inr ⟨⟨hxI.1, hxI.2, hx⟩, ⟨hyI.1, hyI.2, hy⟩⟩
      · obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        obtain ⟨c, hc⟩ := heven
        omega
    · rcases Int.even_or_odd y with hy | hy
      · obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        obtain ⟨c, hc⟩ := heven
        omega
      · exact Or.inl ⟨⟨hxI.1, hxI.2, hx⟩, ⟨hyI.1, hyI.2, hy⟩⟩
  · rintro (⟨⟨hx1, hx2, hx⟩, ⟨hy1, hy2, hy⟩⟩ | ⟨⟨hx1, hx2, hx⟩, ⟨hy1, hy2, hy⟩⟩)
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨a + b + 1, by omega⟩⟩
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨a + b, by omega⟩⟩

theorem card_E270 (k : ℕ) :
    (E270 k).card = (2 * k + 1) ^ 2 + (2 * k) ^ 2 := by
  have hdisj : Disjoint ((Odd270 k) ×ˢ (Odd270 k)) ((Even270 k) ×ˢ (Even270 k)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rw [Finset.mem_product] at h1 h2
    rw [mem_Odd270] at h1
    rw [mem_Even270] at h2
    obtain ⟨a, ha⟩ := h1.1.2.2
    obtain ⟨b, hb⟩ := h2.1.2.2
    omega
  rw [E270_eq, Finset.card_union_of_disjoint hdisj]
  simp [Finset.card_product, card_Odd270, card_Even270, pow_two]

/-! ## §3. The three exceptional families -/

theorem card_E1270 (k : ℕ) : (E1270 k).card = 4 * k := by
  have hctr : ctr270 k = 2 * (k : ℤ) + 1 := rfl
  have hcard : ((I270 k).erase (ctr270 k)).card = (E1270 k).card := by
    apply Finset.card_bij (fun x _ => (x, 2 * ctr270 k - x))
    · intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨hxne, hxI⟩ := hx
      rw [mem_I270] at hxI
      obtain ⟨hx1, hx2⟩ := hxI
      have hyI : 2 * ctr270 k - x ∈ I270 k := by
        rw [mem_I270]
        omega
      have hyne : 2 * ctr270 k - x ≠ ctr270 k := by omega
      have hyS : 2 * ctr270 k - x ∈ S270 k := by
        rw [mem_I270] at hyI
        rw [mem_S270]
        exact ⟨hyI.1, hyI.2, hyne⟩
      have hxS : x ∈ S270 k := by
        rw [mem_S270]
        exact ⟨hx1, hx2, hxne⟩
      have hxImem : x ∈ I270 k := mem_I270.mpr ⟨hx1, hx2⟩
      have hyImem : 2 * ctr270 k - x ∈ I270 k := mem_I270.mpr (by
        rw [mem_I270] at hyI
        exact hyI)
      simp only [E1270, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hxImem, hyImem⟩, by ring, hxS, hyS⟩
    · intro x _ y _ h
      exact congrArg Prod.fst h
    · intro q hq
      simp only [E1270, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hxI, hyI⟩, hsum, hxS, hyS⟩ := hq
      rw [mem_S270] at hxS
      refine ⟨q.1, ?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨hxS.2.2, hxI⟩
      · apply Prod.ext
        · rfl
        · omega
  rw [← hcard]
  exact card_S270 k

theorem card_E2270 (k : ℕ) : (E2270 k).card = 2 * k := by
  have hinj : Set.InjOn (fun y : ℤ => (ctr270 k, y))
      (((Odd270 k).erase (ctr270 k)) : Set ℤ) := by
    intro a _ b _ h
    exact congrArg Prod.snd h
  unfold E2270
  rw [Finset.card_image_of_injOn hinj,
    Finset.card_erase_of_mem (ctr270_mem_Odd270 k), card_Odd270]
  omega

theorem card_E3270 (k : ℕ) : (E3270 k).card = 2 * k := by
  have hinj : Set.InjOn (fun x : ℤ => (x, ctr270 k))
      (((Odd270 k).erase (ctr270 k)) : Set ℤ) := by
    intro a _ b _ h
    exact congrArg Prod.fst h
  unfold E3270
  rw [Finset.card_image_of_injOn hinj,
    Finset.card_erase_of_mem (ctr270_mem_Odd270 k), card_Odd270]
  omega

/-! ## §4. `midCount` of the hole set is the good-pair count -/

theorem val_mem_S270 {k : ℕ} {a : Fin 1 → ℤ} (ha : a ∈ A270 k) :
    a 0 ∈ S270 k := by
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp ha
  have h0 := congrFun hxeq 0
  simp only [emb270] at h0
  rw [← h0]
  exact hx

theorem midCount270_eq (k : ℕ) :
    midCount261 (A270 k) = (G270 k).card := by
  unfold midCount261 midTripleSet261
  apply Finset.card_bij (fun t _ => (t.1 0, t.2.1 0))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨hX, hY, hZ⟩, hsum⟩ := ht
    have hx0 : t.1 0 ∈ S270 k := val_mem_S270 hX
    have hy0 : t.2.1 0 ∈ S270 k := val_mem_S270 hY
    have hz0 : t.2.2 0 ∈ S270 k := val_mem_S270 hZ
    have hsum0 : t.1 0 + t.2.1 0 = t.2.2 0 + t.2.2 0 := by
      have h := congrFun hsum 0
      simpa [Pi.add_apply] using h
    simp only [G270, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx0, hy0⟩, ⟨t.2.2 0, hsum0⟩, ?_⟩
    have hmid : (t.1 0 + t.2.1 0) / 2 = t.2.2 0 := by omega
    rw [hmid]
    exact hz0
  · intro t ht u hu h
    simp only [Finset.mem_filter, Finset.mem_product] at ht hu
    obtain ⟨⟨hX, hY, hZ⟩, hsumt⟩ := ht
    obtain ⟨⟨-, -, -⟩, hsumu⟩ := hu
    have hs1 : t.1 0 = u.1 0 := congrArg Prod.fst h
    have hs2 : t.2.1 0 = u.2.1 0 := congrArg Prod.snd h
    have hsumt0 : t.1 0 + t.2.1 0 = t.2.2 0 + t.2.2 0 := by
      have hh := congrFun hsumt 0
      simpa [Pi.add_apply] using hh
    have hsumu0 : u.1 0 + u.2.1 0 = u.2.2 0 + u.2.2 0 := by
      have hh := congrFun hsumu 0
      simpa [Pi.add_apply] using hh
    have hs3 : t.2.2 0 = u.2.2 0 := by omega
    have hfun : ∀ {a b : Fin 1 → ℤ}, a 0 = b 0 → a = b := by
      intro a b hab
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hab
    exact Prod.ext (hfun hs1) (Prod.ext (hfun hs2) (hfun hs3))
  · intro q hq
    simp only [G270, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hxS, hyS⟩, heven, hmidS⟩ := hq
    obtain ⟨t, ht⟩ := heven
    have hmid_eq : (q.1 + q.2) / 2 = t := by omega
    refine ⟨(emb270 q.1, emb270 q.2, emb270 ((q.1 + q.2) / 2)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact mem_A270.mpr hxS
      · exact mem_A270.mpr hyS
      · exact mem_A270.mpr hmidS
      · funext i
        simp only [Pi.add_apply, emb270]
        omega
    · simp [emb270]

/-! ## §5. Upper bound on the hole midpoint count -/

theorem G270_subset_E270 (k : ℕ) : G270 k ⊆ E270 k := by
  intro q hq
  simp only [G270, Finset.mem_filter, Finset.mem_product] at hq
  obtain ⟨⟨hxS, hyS⟩, heven, -⟩ := hq
  rw [mem_S270] at hxS hyS
  simp only [E270, Finset.mem_filter, Finset.mem_product, mem_I270]
  exact ⟨⟨⟨hxS.1, hxS.2.1⟩, ⟨hyS.1, hyS.2.1⟩⟩, heven⟩

theorem E1270_subset_E270 (k : ℕ) : E1270 k ⊆ E270 k := by
  intro q hq
  simp only [E1270, Finset.mem_filter, Finset.mem_product] at hq
  obtain ⟨⟨hxI, hyI⟩, hsum, -, -⟩ := hq
  simp only [E270, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hxI, hyI⟩, ⟨ctr270 k, by omega⟩⟩

theorem E2270_subset_E270 (k : ℕ) : E2270 k ⊆ E270 k := by
  intro q hq
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
  rw [Finset.mem_erase] at hy
  obtain ⟨-, hyOdd⟩ := hy
  rw [mem_Odd270] at hyOdd
  obtain ⟨hy1, hy2, a, ha⟩ := hyOdd
  have hctr := ctr270_mem_I270 k
  rw [mem_I270] at hctr
  simp only [E270, Finset.mem_filter, Finset.mem_product, mem_I270]
  refine ⟨⟨⟨hctr.1, hctr.2⟩, ⟨hy1, hy2⟩⟩, ?_⟩
  refine ⟨(k : ℤ) + a + 1, ?_⟩
  simp [ctr270] at ha ⊢
  omega

theorem E3270_subset_E270 (k : ℕ) : E3270 k ⊆ E270 k := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  rw [Finset.mem_erase] at hx
  obtain ⟨-, hxOdd⟩ := hx
  rw [mem_Odd270] at hxOdd
  obtain ⟨hx1, hx2, a, ha⟩ := hxOdd
  have hctr := ctr270_mem_I270 k
  rw [mem_I270] at hctr
  simp only [E270, Finset.mem_filter, Finset.mem_product, mem_I270]
  refine ⟨⟨⟨hx1, hx2⟩, ⟨hctr.1, hctr.2⟩⟩, ?_⟩
  refine ⟨(k : ℤ) + a + 1, ?_⟩
  simp [ctr270] at ha ⊢
  omega

theorem disjoint_all270 (k : ℕ) :
    Disjoint (G270 k) (E1270 k) ∧ Disjoint (G270 k) (E2270 k) ∧
    Disjoint (G270 k) (E3270 k) ∧ Disjoint (E1270 k) (E2270 k) ∧
    Disjoint (E1270 k) (E3270 k) ∧ Disjoint (E2270 k) (E3270 k) := by
  have hG : ∀ q ∈ G270 k, q.1 ≠ ctr270 k ∧ q.2 ≠ ctr270 k ∧
      (q.1 + q.2) / 2 ≠ ctr270 k := by
    intro q hq
    simp only [G270, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hxS, hyS⟩, -, hmidS⟩ := hq
    rw [mem_S270] at hxS hyS hmidS
    exact ⟨hxS.2.2, hyS.2.2, hmidS.2.2⟩
  have hE1 : ∀ q ∈ E1270 k, q.1 ≠ ctr270 k ∧ q.2 ≠ ctr270 k ∧
      q.1 + q.2 = 2 * ctr270 k := by
    intro q hq
    simp only [E1270, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨-, -⟩, hsum, hxS, hyS⟩ := hq
    rw [mem_S270] at hxS hyS
    exact ⟨hxS.2.2, hyS.2.2, hsum⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := hG q hq1
    have h2 := hE1 q hq2
    omega
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := hG q hq1
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hq2
    exact h1.1 rfl
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := hG q hq1
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq2
    exact h1.2.1 rfl
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := hE1 q hq1
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hq2
    exact h1.1 rfl
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := hE1 q hq1
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq2
    exact h1.2.1 rfl
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨y, -, hyq⟩ := Finset.mem_image.mp hq1
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq2
    rw [Finset.mem_erase] at hx
    have hfx : q.1 = ctr270 k := by
      have := congrArg Prod.fst hyq
      simpa using this.symm
    have hfx2 : q.1 = x := by
      have := congrArg Prod.fst hxq
      simpa using this.symm
    exact hx.1 (by rw [← hfx2, hfx])

/-- The four families `G, E1, E2, E3` are pairwise disjoint subsets of
`E`, with cards `|G|`, `4k`, `2k`, `2k` against `|E| = (2k+1)²+(2k)²`. -/
theorem midCount270_le (k : ℕ) :
    ((midCount261 (A270 k) : ℕ) : ℝ) ≤ 8 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 1 := by
  obtain ⟨dGE1, dGE2, dGE3, dE1E2, dE1E3, dE2E3⟩ := disjoint_all270 k
  have hunion_sub : (G270 k ∪ E1270 k) ∪ E2270 k ∪ E3270 k ⊆ E270 k := by
    intro q hq
    simp only [Finset.mem_union] at hq
    rcases hq with ((h | h) | h) | h
    · exact G270_subset_E270 k h
    · exact E1270_subset_E270 k h
    · exact E2270_subset_E270 k h
    · exact E3270_subset_E270 k h
  have d12 : Disjoint (G270 k ∪ E1270 k) (E2270 k) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    simp only [Finset.mem_union] at hq
    rcases hq with h | h
    · exact Finset.disjoint_left.mp dGE2 h hq2
    · exact Finset.disjoint_left.mp dE1E2 h hq2
  have d123 : Disjoint ((G270 k ∪ E1270 k) ∪ E2270 k) (E3270 k) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    simp only [Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · exact Finset.disjoint_left.mp dGE3 h hq2
    · exact Finset.disjoint_left.mp dE1E3 h hq2
    · exact Finset.disjoint_left.mp dE2E3 h hq2
  have hcardU : ((G270 k ∪ E1270 k) ∪ E2270 k ∪ E3270 k).card
      = (G270 k).card + (E1270 k).card + (E2270 k).card + (E3270 k).card := by
    rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12,
      Finset.card_union_of_disjoint dGE1]
  have hle := Finset.card_le_card hunion_sub
  rw [hcardU, card_E270, card_E1270, card_E2270, card_E3270] at hle
  rw [midCount270_eq]
  have hcast : ((G270 k).card : ℝ) + 4 * (k : ℝ) + 2 * (k : ℝ) + 2 * (k : ℝ)
      ≤ (2 * (k : ℝ) + 1) ^ 2 + (2 * (k : ℝ)) ^ 2 := by
    have h2 : (((G270 k).card + 4 * k + 2 * k + 2 * k : ℕ) : ℝ)
        ≤ (((2 * k + 1) ^ 2 + (2 * k) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at h2
    linarith [h2]
  have hsq : (2 * (k : ℝ) + 1) ^ 2 + (2 * (k : ℝ)) ^ 2
      = 8 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1 := by
    ring
  rw [hsq] at hcast
  linarith [hcast]

/-! ## §6. The counterexample: neither disjunct holds -/

theorem not_many270 (k : ℕ) (hk : 1 ≤ k) :
    ¬ ManyPropsWeak (1 / 2) ⟨1, Ns270 k, A270 k⟩ := by
  intro hm
  have hm' : (1 / 2 : ℝ) * density261 (A270 k) (box261 (Ns270 k))
      * ((A270 k).card : ℝ) ^ 2 ≤ ((midCount261 (A270 k) : ℕ) : ℝ) := hm
  rw [density270, card_A270] at hm'
  push_cast at hm'
  have hmid := midCount270_le k
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  have hpos : (0 : ℝ) < 4 * (k : ℝ) + 1 := by linarith
  have heq : (1 / 2 : ℝ) * ((4 * (k : ℝ)) / (4 * (k : ℝ) + 1)) * (4 * (k : ℝ)) ^ 2
      = (32 * (k : ℝ) ^ 3) / (4 * (k : ℝ) + 1) := by
    field_simp [hpos.ne']
    ring
  rw [heq] at hm'
  have hle2 : 32 * (k : ℝ) ^ 3
      ≤ (8 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1) :=
    (div_le_iff₀ hpos).mp (le_trans hm' hmid)
  have hexp : (8 * (k : ℝ) ^ 2 - 4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1)
      = 32 * (k : ℝ) ^ 3 - 8 * (k : ℝ) ^ 2 + 1 := by ring
  rw [hexp] at hle2
  linarith [hle2, hk2]

theorem no_step270 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ}
    (k : ℕ) (hk : 256 < k) (c' : Cfg265)
    (hstep : StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns270 k, A270 k⟩ c') : False := by
  obtain ⟨hsub', hdens', -, -, -⟩ := hstep
  have hle1 : density265 c' ≤ 1 := density261_le_one hsub'
  have hμ : density265 ⟨1, Ns270 k, A270 k⟩
      = (4 * (k : ℝ)) / (4 * (k : ℝ) + 1) := density270 k
  have hkR : (256 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 4 * (k : ℝ) + 1 := by linarith
  have hμgt : (1024 : ℝ) / 1025 < (4 * (k : ℝ)) / (4 * (k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    linarith [hkR]
  have hmul := mul_lt_mul_of_pos_left hμgt (show (0 : ℝ) < 1 + 1 / 1024 by norm_num)
  rw [hμ] at hdens'
  norm_num at hmul
  linarith [hdens', hle1, hmul]

/-- **The field `hRank1Needed269` is false for all record parameters**
(at `d0 = 1`, `N = 2049`, `A = [1,2049]` minus its centre). -/
theorem hRank1Needed269_false {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} :
    ¬ (∀ {d0 : ℝ}, 0 ≤ d0 →
        ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
        A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
        ManyPropsWeak (1 / 2) ⟨1, Ns, A⟩ ∨
        ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
          (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') := by
  intro hfield
  have hdens : (2 : ℝ) ^ (-(1 : ℝ))
      ≤ density261 (A270 512) (box261 (Ns270 512)) := by
    rw [density270]
    norm_num [Real.rpow_neg_one]
  rcases hfield (d0 := 1) (Ns := Ns270 512) (A := A270 512) (by norm_num)
      (A270_subset_box 512) hdens with hm | ⟨c', hstep⟩
  · exact not_many270 512 (by norm_num) hm
  · exact no_step270 512 (by norm_num) c' hstep

/-! ## §7. Positive fragments: diagonal regime and prefix-step packaging -/

theorem card_le_midCount261 {r : ℕ} (A : Finset (Fin r → ℤ)) :
    A.card ≤ midCount261 A := by
  have hinj : Set.InjOn (fun a => (a, a, a)) (A : Set (Fin r → ℤ)) := by
    intro a _ b _ h
    exact congrArg Prod.fst h
  have hsub : A.image (fun a => (a, a, a)) ⊆ midTripleSet261 A := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    simp only [midTripleSet261, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, ha, ha⟩, trivial⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  exact hle

/-- Diagonal regime: if `μ·|A| ≤ 2` then the `κ = 1/2` many bound
holds (diagonal triples alone). -/
theorem many_of_small270 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2) :
    ManyPropsWeak (1 / 2) ⟨1, Ns, A⟩ := by
  have hdiag : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
    exact_mod_cast card_le_midCount261 A
  show (1 / 2 : ℝ) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
    ≤ ((midCount261 A : ℕ) : ℝ)
  have hnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hsmall, hdiag, mul_nonneg (show (0 : ℝ) ≤ 2 -
    density261 A (box261 Ns) * (A.card : ℝ) by linarith) hnn]

/-- At rank 1 the loss is at least `1` under record nonnegativity. -/
theorem loss269_one_ge_one {Csize C10 Cd2 Cr d0 : ℝ}
    (h10 : 0 ≤ C10) (hd2 : 0 ≤ Cd2) (hr : 0 ≤ Cr) (hd0 : 0 ≤ d0) :
    1 ≤ loss269 Csize C10 Cd2 Cr d0 1 := by
  have hlog1 : Real.logb 2 ((1 : ℕ) : ℝ) = 0 := by simp
  have hlog2 : Real.logb 2 (((1 : ℕ) : ℝ) + 1) = 1 := by
    rw [show (((1 : ℕ) : ℝ) + 1) = (2 : ℝ) by norm_num]
    exact Real.logb_self_eq_one (by norm_num)
  unfold loss269
  rw [hlog1, hlog2]
  have t1 : (0 : ℝ) ≤ C10 * (d0 + 2) ^ 10 :=
    mul_nonneg h10 (pow_nonneg (by linarith) 10)
  have t2 : (0 : ℝ) ≤ Cd2 * (d0 + 2) ^ 2 * (((1 : ℕ) : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg hd2 (pow_nonneg (by linarith) 2))
    positivity
  have t3 : (0 : ℝ) ≤ Cr * (((1 : ℕ) : ℝ) + 1) * (1 : ℝ) := by
    apply mul_nonneg (mul_nonneg hr (by positivity))
    norm_num
  linarith [t1, t2, t3]

/-- Prefix-step packaging: a prefix box `[1,t]` (anchored at `1`, so
no translation is needed) with density gain `(1+1/1024)μ` and
retention `≥ 2^{-loss269}·|A|` yields a genuine `StepProps269`
successor `c' = ⟨1, [t], A ∩ [t]⟩`. -/
theorem exists_step_of_prefix_gain270 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (t : ℕ)
    (hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 (A ∩ box261 (fun _ => t)) (box261 (fun _ => t)))
    (hsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ ((A ∩ box261 (fun _ => t)).card : ℝ)) :
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  refine ⟨⟨1, fun _ => t, A ∩ box261 (fun _ => t)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.inter_subset_right
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 (A ∩ box261 (fun _ => t)) (box261 (fun _ => t))
    exact hgain
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · exact hsize
  · exact_mod_cast midCount261_mono Finset.inter_subset_left

end Erdos787Analytic.Sub327Rank1

#print axioms Erdos787Analytic.Sub327Rank1.hRank1Needed269_false
#print axioms Erdos787Analytic.Sub327Rank1.not_many270
#print axioms Erdos787Analytic.Sub327Rank1.no_step270
#print axioms Erdos787Analytic.Sub327Rank1.many_of_small270
#print axioms Erdos787Analytic.Sub327Rank1.exists_step_of_prefix_gain270
