import Erdos787Analytic.Sub254SummedIntMid

/-!
# Sub256 scratch: refined (mod-4) pair counting core at B level, and repair
of Sub254 `summedIntMid_of_single_interval254` for empty classes

Scratch only: `C:\Temp\opencode\sub256_carryLP.lean`.  Built against in-tree
oleans (Sub254SummedIntMid, Sub251SummedEquid, Sub249ReachDense); no in-tree
file edited.  Verify with
`lake env lean C:\Temp\opencode\sub256_carryLP.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## What is proved here

1. **Refined midpoint lemma** (`midpoint_class_of_refined256`): if `a b ∈ B`
   (reachable `B`) lie in the same refined class
   `D = (q249 γ (a−zcγ).val mod 4, (a−zcγ).val mod 4)_{γ∈Γ}` for every
   `γ ∈ Γ`, then their ZMod midpoint `m` lies in `B` and in the same
   mod-2 class `C` as `a` (and `b`).  Proof: mod-4 congruence ⇒
   `val`-additivity (`val_add_eq_two_mul249`) with `vm ≡ va (mod 2)`,
   `sval`-additivity (`sval_add_eq_two_mul249`) with `sm ≡ sa (mod 2)`
   (via `p·q + sval = k·val` cast to `ZMod 4`), and `qa + qb = 2·qm`
   with `qm ≡ qa (mod 2)`.  Hence the mod-2 class of the midpoint is
   forced by the mod-4 classes of the endpoints — the "carry" step
   that a sign/class LP over mod-2 data alone cannot see (see
   `sub256_carryLP.md`: that LP has optimum `0`).

2. **B-level mono bound** (`sum_sq_refined_le_sum_P40_class256`,
   `card_sq_div_pow16_le_sum_P40_class256`): under Reach249,
   `Σ_D |B_D|² ≤ Σ_C P40(B_C)` over refined classes `D` (16^|Γ| keys),
   and by Cauchy `|B|²/16^{|Γ|} ≤ Σ_C P40(B_C)`.  I.e. the mono-class
   fraction of B-principal triples is `≥ 1/16^{|Γ|}` of `|B|²`
   (for `d=1`: `≥|B|²/16`, vs. the `1/512` needed under a
   `β³`-retention heuristic — margin ×32 in-tree, ×64–128 numerically).
   This closes the **B-level** mono fraction only; the retention step
   `Tr ⊂ B`, `β ∈ (1/2,1]`, is *not* proved here (fiber/profile union
   bounds are negative at `β=0.75` for `k=7,1429` — numerics in report).

3. **Empty-class repair** (`summedIntMid_of_single_interval256`):
   Sub254's `summedIntMid_of_single_interval254` hypothesis `hSI`
   requires density `≥3/4` for *every* class `C`, including empty
   classes `Tr_C = ∅` (density `0`), so `hSI` is unsatisfiable
   whenever some class is empty
   (`single_interval254_hyp_false_of_empty256`).  The repaired
   hypothesis exempts empty classes; the conclusion is unchanged,
   via Sub254 `summedIntMid_of_classC254` with `c=1/18` (empty classes
   contribute `0 ≤ 0`).

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open Erdos787Analytic.Sub249ReachDense
open Erdos787Analytic.Sub251SummEquid
open Erdos787Analytic.Sub254SummedIntMid

namespace Erdos787Analytic.Sub260CarryLP

set_option maxHeartbeats 1600000

/-! ## §1. Refined (mod-4) class key and its coarsening to Sub249 classes -/

/-- Refined class key of `a` over `Γ`: `(q249 mod 4, val mod 4)` per `γ`
(in `ZMod 4`).  Cofiner than Sub249's `classKey249` (mod 2). -/
noncomputable def refKey256 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (a : ZMod p) : (Γ → ZMod 4 × ZMod 4) :=
  fun γ => (((q249 p (kappa249 γ.1) (a - zc γ.1).val : ℤ) : ZMod 4),
    (((a - zc γ.1).val : ℕ) : ZMod 4))

/-- Coarsening of a refined key to a Sub249 mod-2 class key. -/
def coarsen256 {p : ℕ} [Fact p.Prime] {Γ : Finset (AddChar (ZMod p) ℂ)}
    (D : Γ → ZMod 4 × ZMod 4) : (Γ → ZMod 2 × ZMod 2) :=
  fun γ => (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) (D γ).1,
    ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) (D γ).2)

theorem coarsen256_refKey256 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (a : ZMod p) :
    coarsen256 (refKey256 Γ zc a) = classKey249 Γ zc a := by
  funext γ
  simp only [coarsen256, refKey256, classKey249]
  apply Prod.ext
  · exact map_intCast _ _
  · exact map_natCast _ _

/-- Class of a refined-class element: if `refKey256 a = D` then
`classKey249 a = coarsen256 D`. -/
theorem classKey_of_refKey256 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {a : ZMod p} {D : Γ → ZMod 4 × ZMod 4}
    (ha : refKey256 Γ zc a = D) :
    classKey249 Γ zc a = coarsen256 D := by
  rw [← coarsen256_refKey256 Γ zc a, ha]

/-! ## §2. Refined midpoint lemma: same refined class ⇒ midpoint in same
mod-2 class -/

/-- **Refined midpoint lemma** (`midpoint_class_of_refined256`): same
refined (mod-4) class endpoints in reachable `B` have a midpoint in `B`
in the same mod-2 class. -/
theorem midpoint_class_of_refined256 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {a b : ZMod p} (ha : a ∈ B) (hb : b ∈ B)
    (hRef : refKey256 Γ zc a = refKey256 Γ zc b) :
    ∃ m ∈ B, m + m = a + b ∧ classKey249 Γ zc m = classKey249 Γ zc a := by
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  -- per-character congruences from refined equality
  have hcong : ∀ γ ∈ Γ,
      (a - zc γ).val % 4 = (b - zc γ).val % 4 ∧
      q249 p (kappa249 γ) (a - zc γ).val % 4
        = q249 p (kappa249 γ) (b - zc γ).val % 4 := by
    intro γ hγ
    have h1 := congrFun hRef ⟨γ, hγ⟩
    have hq : ((q249 p (kappa249 γ) (a - zc γ).val : ℤ) : ZMod 4)
        = ((q249 p (kappa249 γ) (b - zc γ).val : ℤ) : ZMod 4) :=
      congrArg Prod.fst h1
    have hv : (((a - zc γ).val : ℕ) : ZMod 4)
        = (((b - zc γ).val : ℕ) : ZMod 4) := congrArg Prod.snd h1
    constructor
    · exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
    · exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hq
    -- note: the two `.mp` give `Nat.ModEq 4` / `Int.ModEq 4`, which unfold
    -- to `% 4` equalities; `exact` above uses defeq of ModEq.
  have hSame : SameClass249 Γ zc a b := by
    intro γ hγ
    obtain ⟨hv4, hq4⟩ := hcong γ hγ
    constructor <;> omega
  obtain ⟨m, hmB, hmm⟩ := midpoint_mem_B249 hpodd hR ha hb hSame
  refine ⟨m, hmB, hmm, ?_⟩
  rw [classKey_eq_iff249]
  intro γ hγ
  obtain ⟨hv4, hq4⟩ := hcong γ hγ
  set k := kappa249 γ with hkdef
  set va := (a - zc γ).val with hvadef
  set vb := (b - zc γ).val with hvbdef
  set vm := (m - zc γ).val with hvmdef
  have hval : va + vb = 2 * vm :=
    val_add_eq_two_mul249 hpodd hmm (hSame γ hγ).1
  have hvm2 : vm % 2 = va % 2 := by omega
  have hqpar : q249 p k va % 2 = q249 p k vb % 2 := by omega
  have hsval : sval249 p k va + sval249 p k vb = 2 * sval249 p k vm :=
    sval_add_eq_two_mul249 hpodd hppos hval hqpar
  -- `sval249 a ≡ sval249 b (mod 4)` cast to ZMod 4
  have ea := p_mul_q249_add_sval249 (p := p) (k := k) (v := va) hppos
  have eb := p_mul_q249_add_sval249 (p := p) (k := k) (v := vb) hppos
  have em := p_mul_q249_add_sval249 (p := p) (k := k) (v := vm) hppos
  have hqa4 : ((q249 p k va : ℤ) : ZMod 4) = ((q249 p k vb : ℤ) : ZMod 4) := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).mpr hq4
  have hva4 : ((va : ℕ) : ZMod 4) = ((vb : ℕ) : ZMod 4) := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv4
  have ea4 : ((p : ZMod 4)) * ((q249 p k va : ℤ) : ZMod 4)
      + ((sval249 p k va : ℤ) : ZMod 4)
      = ((k : ZMod 4)) * ((va : ℕ) : ZMod 4) := by
    have h := congrArg (fun x : ℤ => (x : ZMod 4)) ea
    push_cast at h
    exact h
  have eb4 : ((p : ZMod 4)) * ((q249 p k vb : ℤ) : ZMod 4)
      + ((sval249 p k vb : ℤ) : ZMod 4)
      = ((k : ZMod 4)) * ((vb : ℕ) : ZMod 4) := by
    have h := congrArg (fun x : ℤ => (x : ZMod 4)) eb
    push_cast at h
    exact h
  rw [hqa4, hva4] at ea4
  have hs4 : ((sval249 p k va : ℤ) : ZMod 4)
      = ((sval249 p k vb : ℤ) : ZMod 4) := by
    linear_combination ea4 - eb4
  have hsmod : sval249 p k va % 4 = sval249 p k vb % 4 :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp hs4
  have hsm2 : sval249 p k vm % 2 = sval249 p k va % 2 := by omega
  -- `qa + qb = 2 qm`
  have hqsum : q249 p k va + q249 p k vb = 2 * q249 p k vm := by
    have hkval : ((k * va : ℕ) : ℤ) + ((k * vb : ℕ) : ℤ)
        = 2 * ((k * vm : ℕ) : ℤ) := by
      have hcast : ((va + vb : ℕ) : ℤ) = ((2 * vm : ℕ) : ℤ) := by
        exact_mod_cast hval
      push_cast at hcast ⊢
      linear_combination (k : ℤ) * hcast
    have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hppos.ne'
    have hmul : (p : ℤ) * (q249 p k va + q249 p k vb)
        = (p : ℤ) * (2 * q249 p k vm) := by
      linear_combination ea + eb - 2 * em + hkval - hsval
    exact mul_left_cancel₀ hpne hmul
  have hqm2 : q249 p k vm % 2 = q249 p k va % 2 := by omega
  exact ⟨hvm2, hqm2⟩

/-! ## §3. Counting: refined pairs inject into mono-class triples in `B` -/

/-- `Σ_{m∈B_{C(D)}} rep40(B_D)(m+m) = |B_D|²` for reachable `B`
(adapted from Sub249 `sum_rep40_class_eq_sq249`). -/
theorem sum_rep40_refined256 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (D : Γ → ZMod 4 × ZMod 4) :
    (∑ m ∈ B.filter (fun a => classKey249 Γ zc a = coarsen256 D),
      rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m))
      = (B.filter (fun a => refKey256 Γ zc a = D)).card ^ 2 := by
  classical
  set Bc := B.filter (fun a => refKey256 Γ zc a = D) with hBcdef
  set Bt := B.filter (fun a => classKey249 Γ zc a = coarsen256 D) with hBtdef
  have hmid : ∀ a ∈ Bc, ∀ b ∈ Bc, ∃ m ∈ Bt, m + m = a + b := by
    intro a ha b hb
    have haB : a ∈ B := (Finset.mem_filter.mp ha).1
    have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
    have hka : refKey256 Γ zc a = D := (Finset.mem_filter.mp ha).2
    have hkb : refKey256 Γ zc b = D := (Finset.mem_filter.mp hb).2
    obtain ⟨m, hmB, hmm, hmclass⟩ :=
      midpoint_class_of_refined256 hpodd hR haB hbB (hka.trans hkb.symm)
    refine ⟨m, ?_, hmm⟩
    rw [hBtdef, Finset.mem_filter]
    exact ⟨hmB, by rw [hmclass, classKey_of_refKey256 hka]⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero249 hpodd
  calc (∑ m ∈ Bt, rep40 Bc (m + m))
      = ∑ m ∈ Bt, ∑ q ∈ Bc ×ˢ Bc, (if q.1 + q.2 = m + m then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro m _
        unfold rep40
        rw [Finset.card_filter]
    _ = ∑ q ∈ Bc ×ˢ Bc, ∑ m ∈ Bt, (if q.1 + q.2 = m + m then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ _q ∈ Bc ×ˢ Bc, 1 := by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        obtain ⟨m0, hm0B, hm0eq⟩ := hmid q.1 hq1 q.2 hq2
        have hsum := Finset.sum_eq_single m0 (s := Bt)
          (f := fun m => if q.1 + q.2 = m + m then (1 : ℕ) else 0) (by
            intro m _ hmne
            apply if_neg
            intro heq
            apply hmne
            have hmm : m + m = m0 + m0 := heq.symm.trans hm0eq.symm
            have h3 : (m - m0) + (m - m0) = 0 := by linear_combination hmm
            have h4 : (2 : ZMod p) * (m - m0) = 0 := by linear_combination h3
            rcases mul_eq_zero.mp h4 with h20 | hsub0
            · exact absurd h20 h2ne
            · exact sub_eq_zero.mp hsub0) (by
            intro hcontra
            exact absurd hm0B hcontra)
        rw [hsum, if_pos hm0eq.symm]
    _ = Bc.card ^ 2 := by
        rw [Finset.sum_const, Finset.card_product]
        simp [pow_two]

/-- Per-midpoint: refined pair counts over `D` in one mod-2 fiber `C`
sum to at most the `B_C` pair count at that midpoint. -/
theorem sum_rep40_refined_le256 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {B : Finset (ZMod p)} (C : Γ → ZMod 2 × ZMod 2) (m : ZMod p) :
    (∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
      rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m))
      ≤ rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m) := by
  classical
  have hsub : (Finset.univ.filter (fun D => coarsen256 D = C)).biUnion (fun D =>
        ((B.filter (fun a => refKey256 Γ zc a = D)) ×ˢ
          (B.filter (fun a => refKey256 Γ zc a = D))).filter
          (fun q => q.1 + q.2 = m + m))
      ⊆ ((B.filter (fun a => classKey249 Γ zc a = C)) ×ˢ
          (B.filter (fun a => classKey249 Γ zc a = C))).filter
          (fun q => q.1 + q.2 = m + m) := by
    intro q hq
    obtain ⟨D, hD, hqD⟩ := Finset.mem_biUnion.mp hq
    have hDC : coarsen256 D = C := (Finset.mem_filter.mp hD).2
    obtain ⟨hqBC, hqsum⟩ := Finset.mem_filter.mp hqD
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqBC
    have e1 : classKey249 Γ zc q.1 = C := by
      rw [classKey_of_refKey256 (Finset.mem_filter.mp hq1).2, hDC]
    have e2 : classKey249 Γ zc q.2 = C := by
      rw [classKey_of_refKey256 (Finset.mem_filter.mp hq2).2, hDC]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq1).1, e1⟩,
         Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq2).1, e2⟩⟩, hqsum⟩
  have hdisj : ((Finset.univ.filter (fun D => coarsen256 D = C)) :
      Set (Γ → ZMod 4 × ZMod 4)).Pairwise
      (Function.onFun Disjoint (fun D =>
        ((B.filter (fun a => refKey256 Γ zc a = D)) ×ˢ
          (B.filter (fun a => refKey256 Γ zc a = D))).filter
          (fun q => q.1 + q.2 = m + m))) := by
    intro D _ D' _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro q hqD hqD'
    obtain ⟨hq1, -⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqD).1
    obtain ⟨hq1', -⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqD').1
    have e1 : refKey256 Γ zc q.1 = D := (Finset.mem_filter.mp hq1).2
    have e2 : refKey256 Γ zc q.1 = D' := (Finset.mem_filter.mp hq1').2
    exact hne (e1.symm.trans e2)
  calc (∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
        rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m))
      = ((Finset.univ.filter (fun D => coarsen256 D = C)).biUnion (fun D =>
          ((B.filter (fun a => refKey256 Γ zc a = D)) ×ˢ
            (B.filter (fun a => refKey256 Γ zc a = D))).filter
            (fun q => q.1 + q.2 = m + m))).card := by
        rw [Finset.card_biUnion hdisj]
        exact Finset.sum_congr rfl fun D _ => rfl
    _ ≤ (((B.filter (fun a => classKey249 Γ zc a = C)) ×ˢ
          (B.filter (fun a => classKey249 Γ zc a = C))).filter
          (fun q => q.1 + q.2 = m + m)).card :=
        Finset.card_le_card hsub
    _ = rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m) := rfl

/-- **Refined pair bound** (`sum_sq_refined_le_sum_P40_class256`):
`Σ_D |B_D|² ≤ Σ_C P40(B_C)` for reachable `B`. -/
theorem sum_sq_refined_le_sum_P40_class256 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    (∑ D : Γ → ZMod 4 × ZMod 4,
      (B.filter (fun a => refKey256 Γ zc a = D)).card ^ 2)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          P40 (B.filter (fun a => classKey249 Γ zc a = C)) := by
  classical
  have hfiber : ∀ C : Γ → ZMod 2 × ZMod 2,
      (∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
        ∑ m ∈ B.filter (fun a => classKey249 Γ zc a = C),
          rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m))
      ≤ ∑ m ∈ B.filter (fun a => classKey249 Γ zc a = C),
          rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m) := by
    intro C
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun m _ => sum_rep40_refined_le256 C m
  calc (∑ D : Γ → ZMod 4 × ZMod 4,
        (B.filter (fun a => refKey256 Γ zc a = D)).card ^ 2)
      = ∑ D : Γ → ZMod 4 × ZMod 4,
          ∑ m ∈ B.filter (fun a => classKey249 Γ zc a = coarsen256 D),
            rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m) :=
        Finset.sum_congr rfl fun D _ => (sum_rep40_refined256 hpodd hR D).symm
    _ = ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ∑ m ∈ B.filter (fun a => classKey249 Γ zc a = coarsen256 D),
              rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m) :=
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.univ) (g := coarsen256)
          (f := fun D => ∑ m ∈ B.filter (fun a => classKey249 Γ zc a = coarsen256 D),
            rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m))
          (fun D _ => Finset.mem_univ _)).symm
    _ = ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ∑ m ∈ B.filter (fun a => classKey249 Γ zc a = C),
              rep40 (B.filter (fun a => refKey256 Γ zc a = D)) (m + m) :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D hD => by
          rw [(Finset.mem_filter.mp hD).2]
    _ ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ m ∈ B.filter (fun a => classKey249 Γ zc a = C),
            rep40 (B.filter (fun a => classKey249 Γ zc a = C)) (m + m) :=
        Finset.sum_le_sum fun C _ => hfiber C
    _ = ∑ C : Γ → ZMod 2 × ZMod 2,
          P40 (B.filter (fun a => classKey249 Γ zc a = C)) := rfl

/-! ## §4. Cauchy over refined classes and the B-level mono bound -/

/-- Number of refined class keys: `16^{|Γ|}`. -/
theorem card_refKeys256 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) :
    (Finset.univ : Finset (Γ → ZMod 4 × ZMod 4)).card = 16 ^ Γ.card := by
  rw [Finset.card_univ, Fintype.card_pi]
  simp [Fintype.card_coe]

/-- Refined class sizes sum to `|B|`. -/
theorem sum_card_ref256 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (B : Finset (ZMod p)) :
    (∑ D : Γ → ZMod 4 × ZMod 4, (B.filter (fun a => refKey256 Γ zc a = D)).card)
      = B.card := by
  have h := Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.univ)
    (g := refKey256 Γ zc) (f := fun _ => (1 : ℕ))
    (fun x _ => Finset.mem_univ _)
  simpa using h

/-- Cauchy over refined classes: `|B|²/16^{|Γ|} ≤ Σ_D |B_D|²`. -/
theorem sum_sq_ref_ge256 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (zc : AddChar (ZMod p) ℂ → ZMod p)
    (B : Finset (ZMod p)) :
    ((B.card : ℝ) ^ 2) / (16 : ℝ) ^ Γ.card
      ≤ ∑ D : Γ → ZMod 4 × ZMod 4,
          ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2 := by
  have hsumCard := sum_card_ref256 Γ zc B
  have hkeysF : Fintype.card (Γ → ZMod 4 × ZMod 4) = 16 ^ Γ.card := by
    rw [← Finset.card_univ]
    exact card_refKeys256 Γ
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Γ → ZMod 4 × ZMod 4 => (1 : ℝ))
    (fun D => ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
  have hsumR : (∑ D : Γ → ZMod 4 × ZMod 4,
        ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)) = (B.card : ℝ) := by
    have hcast : (((∑ D : Γ → ZMod 4 × ZMod 4,
          (B.filter (fun a => refKey256 Γ zc a = D)).card) : ℕ) : ℝ)
        = ((B.card : ℕ) : ℝ) := by exact_mod_cast hsumCard
    push_cast at hcast
    exact hcast
  simp only [Finset.sum_const, Finset.card_univ, one_pow, nsmul_eq_mul, mul_one,
    one_mul] at hCS
  rw [hsumR, hkeysF] at hCS
  push_cast at hCS
  have hpowpos : (0 : ℝ) < (16 : ℝ) ^ Γ.card := by positivity
  rw [div_le_iff₀ hpowpos]
  calc (B.card : ℝ) ^ 2 ≤ (16 : ℝ) ^ Γ.card
        * (∑ D : Γ → ZMod 4 × ZMod 4,
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2) := hCS
    _ = (∑ D : Γ → ZMod 4 × ZMod 4,
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
          * (16 : ℝ) ^ Γ.card := by rw [mul_comm]

/-- **B-level mono bound** (`card_sq_div_pow16_le_sum_P40_class256`):
under Reach249, `|B|²/16^{|Γ|} ≤ Σ_C P40(B_C)`.  For `d=1` this is
`|B|²/16 ≤ Σ_C P40(B_C)`, i.e. mono fraction `≥1/16` of `|B|²`
(needed `1/512` under β³-retention + in-tree `P40_B_ge249`). -/
theorem card_sq_div_pow16_le_sum_P40_class256 {p : ℕ} [Fact p.Prime]
    (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    ((B.card : ℝ) ^ 2) / (16 : ℝ) ^ Γ.card
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (B.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
  have hCauchy := sum_sq_ref_ge256 Γ zc B
  have hNat := sum_sq_refined_le_sum_P40_class256 hpodd hR
  have hR2 : (∑ D : Γ → ZMod 4 × ZMod 4,
        ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
      = (((∑ D : Γ → ZMod 4 × ZMod 4,
          (B.filter (fun a => refKey256 Γ zc a = D)).card ^ 2 : ℕ)) : ℝ) := by
    push_cast
    rfl
  have hcast : (((∑ D : Γ → ZMod 4 × ZMod 4,
        (B.filter (fun a => refKey256 Γ zc a = D)).card ^ 2 : ℕ)) : ℝ)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (B.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
    have h1 : (((∑ D : Γ → ZMod 4 × ZMod 4,
          (B.filter (fun a => refKey256 Γ zc a = D)).card ^ 2 : ℕ)) : ℝ)
        ≤ (((∑ C : Γ → ZMod 2 × ZMod 2,
          P40 (B.filter (fun a => classKey249 Γ zc a = C)) : ℕ)) : ℝ) := by
      exact_mod_cast hNat
    push_cast at h1 ⊢
    exact h1
  have hle : (∑ D : Γ → ZMod 4 × ZMod 4,
        ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (B.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
    rw [hR2]
    exact hcast
  exact le_trans hCauchy hle

/-! ## §5. Repair of Sub254 single-interval theorem for empty classes -/

/-- **Caveat made exact** (`single_interval254_hyp_false_of_empty256`):
Sub254's `hSI` hypothesis (density `≥3/4` for every class) is false
whenever some class `Tr_C` is empty, since its density is `0`. -/
theorem single_interval254_hyp_false_of_empty256 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} {Tr : Finset (ZMod p)}
    {C : Γ → ZMod 2 × ZMod 2}
    (hempty : Tr.filter (fun a => classKey249 Γ zc a = C) = ∅) :
    ¬ (∀ C : Γ → ZMod 2 × ZMod 2, ∃ π l r : ℕ, π ≤ 1 ∧ l ≤ r ∧
      (∀ a ∈ Tr.filter (fun a => classKey249 Γ zc a = C),
        (a - zc γ₁).val % 2 = π) ∧
      (∀ a ∈ Tr.filter (fun a => classKey249 Γ zc a = C),
        l ≤ ((a - zc γ₁).val - π) / 2 ∧ ((a - zc γ₁).val - π) / 2 ≤ r) ∧
      ((3 / 4 : ℝ) ≤ ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        / (((r + 1 - l : ℕ)) : ℝ))) := by
  intro h
  obtain ⟨π, l, r, -, -, -, -, hdense⟩ := h C
  rw [hempty] at hdense
  simp at hdense
  norm_num at hdense

/-- **Repaired single-interval regime**
(`summedIntMid_of_single_interval256`): same conclusion as Sub254
`summedIntMid_of_single_interval254`, but classes with `Tr_C = ∅` are
exempt from the density-`≥3/4` hypothesis (their per-class bound is
`0 ≤ 0`). -/
theorem summedIntMid_of_single_interval256 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ) {B Tr : Finset (ZMod p)}
    (hβle : ((Tr.card : ℝ) / (B.card : ℝ)) ≤ 1)
    (hSI : ∀ C : Γ → ZMod 2 × ZMod 2,
      Tr.filter (fun a => classKey249 Γ zc a = C) = ∅ ∨
      ∃ π l r : ℕ, π ≤ 1 ∧ l ≤ r ∧
      (∀ a ∈ Tr.filter (fun a => classKey249 Γ zc a = C),
        (a - zc γ₁).val % 2 = π) ∧
      (∀ a ∈ Tr.filter (fun a => classKey249 Γ zc a = C),
        l ≤ ((a - zc γ₁).val - π) / 2 ∧ ((a - zc γ₁).val - π) / 2 ≤ r) ∧
      ((3 / 4 : ℝ) ≤ ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        / (((r + 1 - l : ℕ)) : ℝ))) :
    SummedIntMid251 Γ zc γ₁ B Tr := by
  refine summedIntMid_of_classC254 (zc := zc) hpodd hγ₁ (c := 1 / 18)
    (by norm_num) ?_ ?_
  · intro C
    rcases hSI C with hempty | ⟨π, l, r, hπ, hlr, hpar, hmem, hdense⟩
    · have hcard : ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) = 0 := by
        rw [hempty]
        simp
      rw [hcard]
      simp
    · have hbound := intMid_ge_of_val_mem_Icc254 (zc γ₁)
        (Tr.filter (fun a => classKey249 Γ zc a = C)) π l r hπ hlr hpar hmem hdense
      rw [P40_class_eq_intMid251 hpodd hγ₁ Tr C]
      have e : (1 / 18 : ℝ)
          * ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2
          = ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2 / 18 := by
        ring
      rw [e]
      exact hbound
  · have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ Γ.card := one_le_pow₀ (by norm_num)
    have hge : (1 : ℝ) ≤ (1 / 18 : ℝ) * 256 * (2 : ℝ) ^ Γ.card := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 256 / 18 by norm_num)
        (show (0 : ℝ) ≤ (2 : ℝ) ^ Γ.card - 1 by linarith)]
    linarith [hβle, hge]

end Erdos787Analytic.Sub260CarryLP

#print axioms Erdos787Analytic.Sub260CarryLP.coarsen256_refKey256
#print axioms Erdos787Analytic.Sub260CarryLP.midpoint_class_of_refined256
#print axioms Erdos787Analytic.Sub260CarryLP.sum_rep40_refined256
#print axioms Erdos787Analytic.Sub260CarryLP.sum_rep40_refined_le256
#print axioms Erdos787Analytic.Sub260CarryLP.sum_sq_refined_le_sum_P40_class256
#print axioms Erdos787Analytic.Sub260CarryLP.card_sq_div_pow16_le_sum_P40_class256
#print axioms Erdos787Analytic.Sub260CarryLP.single_interval254_hyp_false_of_empty256
#print axioms Erdos787Analytic.Sub260CarryLP.summedIntMid_of_single_interval256
