import Erdos787Analytic.Sub260CarryLP

/-!
# Sub259 scratch: retention of refined pairs from `B` to `Tr ⊆ B` under Reach249

Scratch only: `C:\Temp\opencode\sub259_retention.lean`. Built against in-tree
oleans (Sub260CarryLP, Sub254SummedIntMid, Sub251SummedEquid, Sub249ReachDense);
no in-tree file edited. Verify with
`lake env lean C:\Temp\opencode\sub259_retention.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict (see `sub259_retention.md` for numerics/LP details)

1. **What `Tr` is under Reach249 (verbatim).** By induction on `Reach249`
   (`tr_eq_inter259`): `Tr = T0 ∩ B` at every reachable state. The base is
   `Tinit = T0 ∩ Binit`; `stepFilter`/`stepHalf` apply the *same* filter to
   `B` and to `Tr`. There is no extra `θ`-filtration defining `Tr` beyond the
   filters defining `B` itself: `Tr` is `B` intersected with the arbitrary
   initial set `T0` (`|T0|/p ≤ 1/2`). Per-class densities `|Tr_C|/|B_C|` are
   therefore **not** controlled by the global `β = |Tr|/|B|` beyond the
   inclusion bound `|Tr_C| ≥ |B_C| − (|B|−|Tr|)` (`card_class_tr_ge259`),
   and that bound is sharp: a class can be emptied entirely
   (`exists_subset_empty_class259`), so `|Tr_C| ≥ (β/2)|B_C|` is **false**
   under Reach249 alone. (Numerically the class-empty adversary at
   `β = 0.75`, `d = 1` still has retention ratio `≈ 0.75`, because the
   surviving classes are full.)

2. **Exact refined-pair identity (new).** For any `S ⊆ ZMod p` and odd prime
   `p`, `Σ_C P40(S_C) = Σ_D R_D(S)` where `R_D(S) = #{(a,b) ∈ S_D² :
   mid(a,b) ∈ S_{C(D)}}` (`sum_P40_class_eq_sum_retained259`). The point is
   the deterministic mod-4 flip: if `a,b,m` are in one mod-2 class `C` and
   `a+b = 2m`, then `refKey256 a = refKey256 b` (`refKey_eq_of_sameClass259`):
   `v_a+v_b = 2v_m` in `ℕ` and `v_m ≡ v_a (mod 2)` force `v_b ≡ v_a (mod 4)`;
   similarly `q_a+q_b = 2q_m` (from `p·q+s = k·v` and sval additivity) forces
   `q_b ≡ q_a (mod 4)`. Contrapositively, same-`C` pairs from *different*
   refined classes never have their midpoint in `S_C`. In particular at
   `B`-level `Σ_C P40(B_C) = Σ_D |B_D|²` (strengthening Sub260's `≤`),
   verified numerically exactly at `p = 10000019`.

3. **Fiber (union) retention bound, conditional on uniform per-class
   densities.** For reachable `B ⊇ Tr`, per refined class `D` with
   `C = C(D)`: `|Tr_D|² ≤ R_D(Tr) + |B_D|·(|B_C| − |Tr_C|)`
   (`sq_trRef_le_retained_add259`, via `rep40(S)(t) ≤ |S|`), hence summed
   (`sq_sum_trRef_le259`):
   `Σ_D|Tr_D|² ≤ Σ_C P40(Tr_C) + Σ_C (|B_C|−|Tr_C|)·|B_C|`.
   Under *uniform* density hypotheses `β'|B_D| ≤ |Tr_D|` (all `D`) and
   `β'|B_C| ≤ |Tr_C|` (all `C`), plus `Σ_C|B_C|² ≤ 4^d Σ_D|B_D|²`
   (`sum_sq_class_le259`, fiberwise Cauchy; fibers of `coarsen256` have
   exactly `4^d` elements), this gives (`retention_of_uniform259`)
   `(β'² − 4^d(1−β'))·Σ_D|B_D|² ≤ Σ_C P40(Tr_C)`, and with Sub260's
   `Σ_D|B_D|² ≥ |B|²/16^d`, the coefficient `β'² − 4^d(1−β')` against
   `|B|²/16^d`. The coefficient is positive iff `β'` exceeds
   `2√2−2 ≈ 0.828` at `d = 1` (threshold `→ 1` as `d` grows).
   **`summedIntMid_of_uniform259`**: if moreover
   `β³·2^d/256 ≤ β'² − 4^d(1−β')` (`β = |Tr|/|B|`), then
   `SummedIntMid251` holds, hence the dense weak form
   (`weak_dense_of_uniform259`, via Sub251). This closes the regime with
   uniform per-refined-class densities above the fiber threshold — but
   Reach249 + global `β > 1/2` does **not** give uniform densities
   (item 1), so the general remaining regime is *not* closed here.

4. **LP content (numerics, `sub259_retention.py`).** Pattern LPs over
   principal triples (`(D_a,D_b,D_m)`, signs; `D = (q mod 4, v mod 4)`):
   without the mod-4 rule the mono-mass optimum is `0` even with
   `P(D_a=D_b) ≥ 1/16` forced; with the mod-4 rule alone it is still `0`
   (explicit feasible point: `qb = qa+2`, `vb = va+2 (mod 4)`, `qm,vm`
   uniform lifts of the opposite parity — allowed with `ε = 0`, uniform
   marginals, `C_m ≠ C_a` always); with mod-4 **and** `P(D_a=D_b) ≥ 1/16`
   it becomes exactly `1/16` (resp. `1/8`): `D_a = D_b` forces `ε = 0`
   mod 4, hence `C_m = C_a`. The missing Tr-level input is therefore
   exactly a lower bound on the refined-pair frequency `P(D_a=D_b)`
   *among retained triples*, i.e. refined-pair retention itself
   (item 3's hypothesis), which per-character marginals cannot supply.

5. **Numerics** (`sub259_retention.py`, `d=1`, `p=10000019`, `ρ₀=1/84`,
   `|B|=37895`, `k∈{1,7,1429,3336}`): retention
   `ρ = Σ_C P40(Tr_C)/Σ_C P40(B_C)` over slab/ends/middle/val-window/
   even-first/class-concentrated/class-empty/refined-concentrated/
   s-mod-4/periodic/level-2γ/random adversaries at `β=0.75` lies in
   `[0.312, 0.750]` (minimum: θ-ends), versus required `ρ ≥ β³/128 =
   0.00330`: margin `≥ 94.8×` (`ratio256 ≥ 94.8`). At `β=0.51` (slab/ends):
   `ρ ≥ 0.130` vs required `0.00104` (margin `≥125×`). Hill-climbing
   (3000 random swaps, `p=1000003`, `β=0.75`, from ends) only reaches
   `ratio256 ≈ 92.8`. No adversary approaches retention failure, let alone
   a `SummedIntMid251` counterexample (`ratio256 < 1`). The cubic
   independence model `Σ_D|B_D|²β_D²(Wβ)_D` has minimum exactly `β³·Σ_D|B_D|²`
   (uniform `β_D`), i.e. predicted retention `β³`, confirming the
   heuristic scale while the LP/fiber arguments above show it is not
   derivable from marginals.

6. **Sval additivity for arbitrary principal triples in `B`** (§8,
   `abs_sval_le259`, `sval_add_of_mem_B259`, `theta_sign259`): for
   `a,b,m ∈ B` with `a+b = 2m` in `ZMod p` (any classes) and `γ ∈ Γ`,
   `s_γ(a)+s_γ(b) = 2s_γ(m)` in `ℤ` — the `p`-multiple is `< p` since
   `168|s_γ| ≤ p` on `B` (Jordan's inequality from `‖γ(a−zcγ)−1‖ ≤ 1/42`).
   Hence `θ_γ(m) = (θ_γ(a)+θ_γ(b))/2` and sign patterns `(+,+,-)`,
   `(-,-,+)` are impossible (§8 formalizes the sign rules used in §4's LP).

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open Erdos787Analytic.Sub249ReachDense
open Erdos787Analytic.Sub251SummEquid
open Erdos787Analytic.Sub254SummedIntMid
open Erdos787Analytic.Sub260CarryLP

namespace Erdos787Analytic.Sub273Retention

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-! ## §1. What `Tr` is: `Tr = T0 ∩ B` at every reachable state -/

/-- **`Tr = T0 ∩ B`** (`tr_eq_inter259`): induction on `Reach249`. The base
state is `Tinit = T0 ∩ Binit` by definition; each step filters `B` and `Tr`
by the same predicate. Hence there is no additional `θ`-filtration of `Tr`
beyond that of `B`: `Tr` is `B ∩ T0` for the arbitrary initial set `T0`. -/
theorem tr_eq_inter259 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    Tr = T0 ∩ B := by
  induction hR with
  | base z0 hBinit hTinit hdis hInv hα0 hTne => exact hTinit
  | stepFilter hR ψ z hψM hInv hdis hTne ih =>
      rename_i zcOld rcOld wcOld dvOld sgOld Hold Γold Bold Trold
      rw [ih]
      ext y
      simp only [Finset.mem_filter, Finset.mem_inter]
      tauto
  | stepHalf hR ψ z w sgn dv0 hψM h2ψM hw1 hdv0 hclose hInv hdis hTne ih =>
      rename_i zcOld rcOld wcOld dvOld sgOld Hold Γold Bold Trold
      rw [ih]
      ext y
      simp only [Finset.mem_filter, Finset.mem_inter]
      tauto

/-! ## §2. Per-class sizes: the sharp inclusion bound, and failure of uniformity -/

/-- **Per-class inclusion bound** (`card_class_tr_ge259`): for `Tr ⊆ B`,
`|B_C| ≤ |Tr_C| + (|B| − |Tr|)`, i.e. `|Tr_C| ≥ |B_C| − (1−β)|B|`. This is
the *only* per-class lower bound following from global density: the
complement `B ∖ Tr` can swallow a whole class. -/
theorem card_class_tr_ge259 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {B Tr : Finset (ZMod p)} (hTrB : Tr ⊆ B) (C : Γ → ZMod 2 × ZMod 2) :
    (B.filter (fun a => classKey249 Γ zc a = C)).card
      ≤ (Tr.filter (fun a => classKey249 Γ zc a = C)).card + (B.card - Tr.card) := by
  set BC := B.filter (fun a => classKey249 Γ zc a = C) with hBC
  set TC := Tr.filter (fun a => classKey249 Γ zc a = C) with hTC
  have hsub : TC ⊆ BC := by
    intro a ha
    rw [hTC, Finset.mem_filter] at ha
    rw [hBC, Finset.mem_filter]
    exact ⟨hTrB ha.1, ha.2⟩
  have hdecomp : BC.card = TC.card + (BC \ TC).card := by
    have h := Finset.card_sdiff_add_card_inter BC TC
    rw [Finset.inter_eq_right.mpr hsub] at h
    omega
  have hle : (BC \ TC).card ≤ B.card - Tr.card := by
    have h1 : (BC \ TC).card ≤ (B \ Tr).card := by
      apply Finset.card_le_card
      intro a ha
      rw [Finset.mem_sdiff] at ha ⊢
      refine ⟨(Finset.mem_filter.mp ha.1).1, fun haTr => ha.2 ?_⟩
      rw [hTC, Finset.mem_filter]
      exact ⟨haTr, (Finset.mem_filter.mp ha.1).2⟩
    have hcarddiff : (B \ Tr).card = B.card - Tr.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTrB]
    rwa [hcarddiff] at h1
  omega

/-- **Uniform per-class density fails in general**
(`exists_subset_empty_class259`): for any finset `B` and predicate `P` with
nonempty `B`-fiber of size `≤ |B|/2`, the subset `S = B ∖ B_P` has
`β_S ≥ 1/2`, empty `P`-fiber, and violates `|S_P| ≥ (β_S/2)|B_P|`. Applied
with `S = Tr`, `P = (classKey = C)` (realizable at `s = 0` by
`reach249_s0_of_subset251`), global `β > 1/2` under Reach249 does not imply
any per-class density bound. -/
theorem exists_subset_empty_class259 {α : Type*} [DecidableEq α]
    {B : Finset α} {P : α → Prop} [DecidablePred P]
    (hCne : (B.filter P).Nonempty) (hBne : B.Nonempty)
    (hCle : 2 * (B.filter P).card ≤ B.card) :
    ∃ S ⊆ B, S.filter P = ∅ ∧ (1 / 2 : ℝ) ≤ (S.card : ℝ) / (B.card : ℝ) ∧
      ¬ (((S.card : ℝ) / (B.card : ℝ)) / 2 * ((B.filter P).card : ℝ)
        ≤ ((S.filter P).card : ℝ)) := by
  refine ⟨B \ B.filter P, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    rintro ⟨⟨haB, hna⟩, haP⟩
    exact hna ⟨haB, haP⟩
  · have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
    have hcard : (B \ B.filter P).card = B.card - (B.filter P).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have h2 : (B.filter P).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [hcard]
    have hcast : (((B.card - (B.filter P).card : ℕ)) : ℝ)
        = (B.card : ℝ) - ((B.filter P).card : ℝ) := Nat.cast_sub h2
    rw [hcast, le_div_iff₀ hBpos]
    have hCleR : ((B.filter P).card : ℝ) ≤ (B.card : ℝ) / 2 := by
      have : (2 : ℝ) * ((B.filter P).card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast hCle
      linarith
    linarith
  · have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
    have hCpos : (0 : ℝ) < ((B.filter P).card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hCne
    have hcard : (B \ B.filter P).card = B.card - (B.filter P).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have h2 : (B.filter P).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hSfilter : (B \ B.filter P).filter P = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      rintro ⟨⟨haB, hna⟩, haP⟩
      exact hna ⟨haB, haP⟩
    rw [hSfilter]
    simp only [Finset.card_empty, Nat.cast_zero]
    have hSpos : (0 : ℝ) < (((B \ B.filter P).card : ℕ) : ℝ) := by
      rw [hcard, Nat.cast_sub h2]
      have hCleR : (2 : ℝ) * ((B.filter P).card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast hCle
      linarith
    exact not_le_of_gt (mul_pos (div_pos (div_pos hSpos hBpos) (by norm_num)) hCpos)

/-! ## §3. The mod-4 flip: same mod-2 class triple ⇒ same refined class -/

/-- **`q`-additivity for same-class triples** (`q_add_of_sameClass259`):
if `m+m = a+b`, `a,b` in one Sub249 class at `γ`, then
`q_a + q_b = 2 q_m` in `ℤ`. From `p·q + s = k·v` summed, val additivity
(`val_add_eq_two_mul249`), and sval additivity
(`sval_add_eq_two_mul249`). -/
theorem q_add_of_sameClass259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {γ : AddChar (ZMod p) ℂ} {z a b m : ZMod p}
    (hmm : m + m = a + b)
    (hvalpar : (a - z).val % 2 = (b - z).val % 2)
    (hqpar : q249 p (kappa249 γ) (a - z).val % 2
      = q249 p (kappa249 γ) (b - z).val % 2) :
    q249 p (kappa249 γ) (a - z).val + q249 p (kappa249 γ) (b - z).val
      = 2 * q249 p (kappa249 γ) (m - z).val := by
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  set k := kappa249 γ with hkdef
  set va := (a - z).val with hvadef
  set vb := (b - z).val with hvbdef
  set vm := (m - z).val with hvmdef
  have hval : va + vb = 2 * vm := val_add_eq_two_mul249 hpodd hmm hvalpar
  have hsval : sval249 p k va + sval249 p k vb = 2 * sval249 p k vm :=
    sval_add_eq_two_mul249 hpodd hppos hval hqpar
  have ea := p_mul_q249_add_sval249 (p := p) (k := k) (v := va) hppos
  have eb := p_mul_q249_add_sval249 (p := p) (k := k) (v := vb) hppos
  have em := p_mul_q249_add_sval249 (p := p) (k := k) (v := vm) hppos
  have hkval : ((k * va : ℕ) : ℤ) + ((k * vb : ℕ) : ℤ)
      = 2 * ((k * vm : ℕ) : ℤ) := by
    have hcast : ((va + vb : ℕ) : ℤ) = ((2 * vm : ℕ) : ℤ) := by exact_mod_cast hval
    push_cast at hcast ⊢
    linear_combination (k : ℤ) * hcast
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hppos.ne'
  have hmul : (p : ℤ) * (q249 p k va + q249 p k vb)
      = (p : ℤ) * (2 * q249 p k vm) := by
    linear_combination ea + eb - 2 * em + hkval - hsval
  exact mul_left_cancel₀ hpne hmul

/-- **Mod-4 flip lemma** (`refKey_eq_of_sameClass259`): if `a, b, m` lie in
one Sub249 mod-2 class `C` (same-class `a∼b` and `a∼m`) and `m+m = a+b`,
then `a` and `b` lie in one Sub260 refined (mod-4) class `D`. Per character:
`v_m ≡ v_a (mod 2)` and `v_a+v_b = 2v_m` force `v_b ≡ v_a (mod 4)`; likewise
for `q` via `q`-additivity. Contrapositive: a same-`C` pair from different
refined classes has its midpoint outside `C`. -/
theorem refKey_eq_of_sameClass259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {a b m : ZMod p} (hmm : m + m = a + b)
    (hSame_ab : SameClass249 Γ zc a b) (hSame_am : SameClass249 Γ zc a m) :
    refKey256 Γ zc a = refKey256 Γ zc b := by
  funext γ
  obtain ⟨γ, hγ⟩ := γ
  obtain ⟨hvab, hqab⟩ := hSame_ab γ hγ
  obtain ⟨hvam, hqam⟩ := hSame_am γ hγ
  set k := kappa249 γ with hkdef
  set va := (a - zc γ).val with hvadef
  set vb := (b - zc γ).val with hvbdef
  set vm := (m - zc γ).val with hvmdef
  have hval : va + vb = 2 * vm := val_add_eq_two_mul249 hpodd hmm hvab
  have hv4 : vb % 4 = va % 4 := by omega
  have hqsum : q249 p k va + q249 p k vb = 2 * q249 p k vm :=
    q_add_of_sameClass259 hpodd hmm hvab hqab
  have hq4 : q249 p k vb % 4 = q249 p k va % 4 := by omega
  apply Prod.ext
  · show ((q249 p k va : ℤ) : ZMod 4) = ((q249 p k vb : ℤ) : ZMod 4)
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).mpr hq4.symm
  · show ((va : ℕ) : ZMod 4) = ((vb : ℕ) : ZMod 4)
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv4.symm

/-! ## §4. Exact identity: `Σ_C P40(S_C) = Σ_D R_D(S)` -/

/-- **Per-midpoint refined identity** (`rep40_class_eq_sum_refined259`):
for `m ∈ S_C`, `rep40(S_C)(m+m) = Σ_{D ∈ fiber(C)} rep40(S_D)(m+m)`.
Pairs `(a,b) ∈ S_C²` with `a+b = 2m` have `D_a = D_b` by the mod-4 flip. -/
theorem rep40_class_eq_sum_refined259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {S : Finset (ZMod p)} (C : Γ → ZMod 2 × ZMod 2) {m : ZMod p}
    (hm : m ∈ S.filter (fun a => classKey249 Γ zc a = C)) :
    rep40 (S.filter (fun a => classKey249 Γ zc a = C)) (m + m)
      = ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
          rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m) := by
  classical
  set SC := S.filter (fun a => classKey249 Γ zc a = C) with hSC
  have hmC : classKey249 Γ zc m = C := (Finset.mem_filter.mp hm).2
  have hseteq : (SC ×ˢ SC).filter (fun q => q.1 + q.2 = m + m)
      = (Finset.univ.filter (fun D => coarsen256 D = C)).biUnion (fun D =>
          ((S.filter (fun a => refKey256 Γ zc a = D)) ×ˢ
            (S.filter (fun a => refKey256 Γ zc a = D))).filter
            (fun q => q.1 + q.2 = m + m)) := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨hqprod, hsum⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
      obtain ⟨haS, haC⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hbS, hbC⟩ := Finset.mem_filter.mp hq2
      have hSame_ab : SameClass249 Γ zc q.1 q.2 :=
        (classKey_eq_iff249 Γ zc q.1 q.2).mp (haC.trans hbC.symm)
      have hSame_am : SameClass249 Γ zc q.1 m :=
        (classKey_eq_iff249 Γ zc q.1 m).mp (haC.trans hmC.symm)
      have href : refKey256 Γ zc q.1 = refKey256 Γ zc q.2 :=
        refKey_eq_of_sameClass259 hpodd hsum.symm hSame_ab hSame_am
      refine Finset.mem_biUnion.mpr ⟨refKey256 Γ zc q.1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [coarsen256_refKey256]; exact haC⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_filter.mpr ⟨haS, rfl⟩,
          Finset.mem_filter.mpr ⟨hbS, href.symm⟩⟩, hsum⟩
    · intro q hq
      obtain ⟨D, hD, hqD⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqprod, hsum⟩ := Finset.mem_filter.mp hqD
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
      obtain ⟨haS, haD⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hbS, hbD⟩ := Finset.mem_filter.mp hq2
      have hDC : coarsen256 D = C := (Finset.mem_filter.mp hD).2
      have haC : classKey249 Γ zc q.1 = C := by
        rw [classKey_of_refKey256 haD, hDC]
      have hbC : classKey249 Γ zc q.2 = C := by
        rw [classKey_of_refKey256 hbD, hDC]
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_filter.mpr ⟨haS, haC⟩,
        Finset.mem_filter.mpr ⟨hbS, hbC⟩⟩, hsum⟩
  have hdisj : ((Finset.univ.filter (fun D => coarsen256 D = C)) :
      Set (Γ → ZMod 4 × ZMod 4)).Pairwise
      (Function.onFun Disjoint (fun D =>
        ((S.filter (fun a => refKey256 Γ zc a = D)) ×ˢ
          (S.filter (fun a => refKey256 Γ zc a = D))).filter
          (fun q => q.1 + q.2 = m + m))) := by
    intro D _ D' _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro q hqD hqD'
    obtain ⟨hq1, -⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqD).1
    obtain ⟨hq1', -⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqD').1
    have e1 : refKey256 Γ zc q.1 = D := (Finset.mem_filter.mp hq1).2
    have e2 : refKey256 Γ zc q.1 = D' := (Finset.mem_filter.mp hq1').2
    exact hne (e1.symm.trans e2)
  calc rep40 SC (m + m)
      = ((Finset.univ.filter (fun D => coarsen256 D = C)).biUnion (fun D =>
          ((S.filter (fun a => refKey256 Γ zc a = D)) ×ˢ
            (S.filter (fun a => refKey256 Γ zc a = D))).filter
            (fun q => q.1 + q.2 = m + m))).card := by
        unfold rep40
        rw [hseteq]
    _ = ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
          (((S.filter (fun a => refKey256 Γ zc a = D)) ×ˢ
            (S.filter (fun a => refKey256 Γ zc a = D))).filter
            (fun q => q.1 + q.2 = m + m)).card := Finset.card_biUnion hdisj
    _ = ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
          rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m) := rfl

/-- **Exact refined identity** (`sum_P40_class_eq_sum_retained259`): for any
`S ⊆ ZMod p`, `Σ_C P40(S_C) = Σ_D #{(a,b) ∈ S_D² : mid(a,b) ∈ S_{C(D)}}`.
In particular mono-class triples in `S` are exactly same-refined-class
pairs retained in `S` — cross-refined same-`C` pairs contribute `0`. -/
theorem sum_P40_class_eq_sum_retained259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    (S : Finset (ZMod p)) :
    (∑ C : Γ → ZMod 2 × ZMod 2,
        P40 (S.filter (fun a => classKey249 Γ zc a = C)))
      = ∑ D : Γ → ZMod 4 × ZMod 4,
          ∑ m ∈ S.filter (fun a => classKey249 Γ zc a = coarsen256 D),
            rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m) := by
  classical
  calc (∑ C : Γ → ZMod 2 × ZMod 2,
          P40 (S.filter (fun a => classKey249 Γ zc a = C)))
      = ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ m ∈ S.filter (fun a => classKey249 Γ zc a = C),
            rep40 (S.filter (fun a => classKey249 Γ zc a = C)) (m + m) := rfl
    _ = ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ m ∈ S.filter (fun a => classKey249 Γ zc a = C),
            ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
              rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m) :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun m hm =>
          rep40_class_eq_sum_refined259 hpodd C hm
    _ = ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ∑ m ∈ S.filter (fun a => classKey249 Γ zc a = C),
              rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m) :=
        Finset.sum_congr rfl fun C _ => Finset.sum_comm
    _ = ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ∑ m ∈ S.filter (fun a => classKey249 Γ zc a = coarsen256 D),
              rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m) :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D hD => by
          rw [(Finset.mem_filter.mp hD).2]
    _ = ∑ D : Γ → ZMod 4 × ZMod 4,
          ∑ m ∈ S.filter (fun a => classKey249 Γ zc a = coarsen256 D),
            rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m) :=
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.univ) (g := coarsen256)
          (f := fun D => ∑ m ∈ S.filter (fun a => classKey249 Γ zc a = coarsen256 D),
            rep40 (S.filter (fun a => refKey256 Γ zc a = D)) (m + m))
          (fun D _ => Finset.mem_univ _))

/-! ## §5. Fiber bound on retained refined pairs -/

/-- Refined fibers partition a mod-2 class: if `coarsen256 D = C` then
`B_D ⊆ B_C`, and `Σ_{D ∈ fiber(C)} |B_D| = |B_C|`. -/
theorem sum_card_ref_fiber259 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {B : Finset (ZMod p)} (C : Γ → ZMod 2 × ZMod 2) :
    (∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
        (B.filter (fun a => refKey256 Γ zc a = D)).card)
      = (B.filter (fun a => classKey249 Γ zc a = C)).card := by
  classical
  have hEq : ∀ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
      (B.filter (fun a => classKey249 Γ zc a = C)).filter
          (fun a => refKey256 Γ zc a = D)
        = B.filter (fun a => refKey256 Γ zc a = D) := by
    intro D hD
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨haB, -⟩, haD⟩
      exact ⟨haB, haD⟩
    · rintro ⟨haB, haD⟩
      refine ⟨⟨haB, ?_⟩, haD⟩
      rw [classKey_of_refKey256 haD]
      exact (Finset.mem_filter.mp hD).2
  have hmaps : ∀ a ∈ B.filter (fun a => classKey249 Γ zc a = C),
      refKey256 Γ zc a ∈ Finset.univ.filter (fun D => coarsen256 D = C) := by
    intro a ha
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by
      rw [coarsen256_refKey256]; exact (Finset.mem_filter.mp ha).2⟩
  calc (∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
          (B.filter (fun a => refKey256 Γ zc a = D)).card)
      = ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
          ((B.filter (fun a => classKey249 Γ zc a = C)).filter
            (fun a => refKey256 Γ zc a = D)).card :=
        Finset.sum_congr rfl fun D hD => by rw [hEq D hD]
    _ = ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
          ∑ a ∈ (B.filter (fun a => classKey249 Γ zc a = C)).filter
            (fun a => refKey256 Γ zc a = D), 1 := by simp
    _ = ∑ a ∈ B.filter (fun a => classKey249 Γ zc a = C), 1 :=
        Finset.sum_fiberwise_of_maps_to (s := B.filter (fun a => classKey249 Γ zc a = C))
          (t := Finset.univ.filter (fun D => coarsen256 D = C))
          (g := refKey256 Γ zc) (f := fun _ => (1 : ℕ)) hmaps
    _ = (B.filter (fun a => classKey249 Γ zc a = C)).card := by simp

/-- `rep40(S)(t) ≤ |S|`: for fixed midpoint sum `t`, the first coordinate
determines the pair. -/
theorem rep40_le_card259 {p : ℕ} {S : Finset (ZMod p)} (t : ZMod p) :
    rep40 S t ≤ S.card := by
  unfold rep40
  refine Finset.card_le_card_of_injOn (f := Prod.fst) ?_ ?_
  · intro q hq
    exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
  · intro q hq r hr hqr
    have hqsum : q.1 + q.2 = t := (Finset.mem_filter.mp hq).2
    have hrsum : r.1 + r.2 = t := (Finset.mem_filter.mp hr).2
    apply Prod.ext hqr
    have h : q.2 = r.2 := by
      have hsum : q.1 + q.2 = r.1 + r.2 := hqsum.trans hrsum.symm
      rw [hqr] at hsum
      exact add_left_cancel hsum
    exact h

/-- **Retained refined pairs at `B`-midpoints** (`sum_rep40_trRef_eq_sq259`):
for reachable `B ⊇ Tr`, `Σ_{m ∈ B_{C(D)}} rep40(Tr_D)(m+m) = |Tr_D|²`
(adapted from Sub260 `sum_rep40_refined256` with `Bc := Tr_D`). -/
theorem sum_rep40_trRef_eq_sq259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (D : Γ → ZMod 4 × ZMod 4) :
    (∑ m ∈ B.filter (fun a => classKey249 Γ zc a = coarsen256 D),
      rep40 (Tr.filter (fun a => refKey256 Γ zc a = D)) (m + m))
      = (Tr.filter (fun a => refKey256 Γ zc a = D)).card ^ 2 := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hTrB, -, -, -, -, -⟩ :=
    reach_characterization249 hR
  set Bc := Tr.filter (fun a => refKey256 Γ zc a = D) with hBcdef
  set Bt := B.filter (fun a => classKey249 Γ zc a = coarsen256 D) with hBtdef
  have hmid : ∀ a ∈ Bc, ∀ b ∈ Bc, ∃ m ∈ Bt, m + m = a + b := by
    intro a ha b hb
    have haB : a ∈ B := hTrB (Finset.mem_filter.mp ha).1
    have hbB : b ∈ B := hTrB (Finset.mem_filter.mp hb).1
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

/-- **B-level identity** (`sum_P40_B_eq_sum_sq_ref259`): under Reach249,
`Σ_C P40(B_C) = Σ_D |B_D|²` exactly (strengthening Sub260's `≤`):
cross-refined same-`C` pairs never contribute (§4 identity at `S = B`,
plus Sub260 `sum_rep40_refined256`). -/
theorem sum_P40_B_eq_sum_sq_ref259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    (∑ C : Γ → ZMod 2 × ZMod 2,
        P40 (B.filter (fun a => classKey249 Γ zc a = C)))
      = ∑ D : Γ → ZMod 4 × ZMod 4,
          (B.filter (fun a => refKey256 Γ zc a = D)).card ^ 2 := by
  rw [sum_P40_class_eq_sum_retained259 hpodd B]
  exact Finset.sum_congr rfl fun D _ => sum_rep40_refined256 hpodd hR D

/-- **Per-refined-class fiber bound** (`sq_trRef_le_retained_add259`):
`|Tr_D|² ≤ R_D(Tr) + (|B_{C(D)}| − |Tr_{C(D)}|)·|B_D|`, where
`R_D(Tr) = Σ_{m ∈ Tr_{C(D)}} rep40(Tr_D)(m+m)`. Bad pairs have midpoint in
`B_{C(D)} ∖ Tr_{C(D)}` (at most `|B_C|−|Tr_C|` midpoints, each contributing
`rep40(Tr_D) ≤ |Tr_D| ≤ |B_D|`). -/
theorem sq_trRef_le_retained_add259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (D : Γ → ZMod 4 × ZMod 4) :
    (Tr.filter (fun a => refKey256 Γ zc a = D)).card ^ 2
      ≤ (∑ m ∈ Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D),
          rep40 (Tr.filter (fun a => refKey256 Γ zc a = D)) (m + m))
        + ((B.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card
          - (Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card)
          * (B.filter (fun a => refKey256 Γ zc a = D)).card := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hTrB, -, -, -, -, -⟩ :=
    reach_characterization249 hR
  set TC := Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D) with hTC
  set BC := B.filter (fun a => classKey249 Γ zc a = coarsen256 D) with hBC
  set TD := Tr.filter (fun a => refKey256 Γ zc a = D) with hTD
  set BD := B.filter (fun a => refKey256 Γ zc a = D) with hBD
  have hTCsub : TC ⊆ BC := by
    intro a ha
    rw [hTC, Finset.mem_filter] at ha
    rw [hBC, Finset.mem_filter]
    exact ⟨hTrB ha.1, ha.2⟩
  have hTDsub : TD ⊆ BD := by
    intro a ha
    rw [hTD, Finset.mem_filter] at ha
    rw [hBD, Finset.mem_filter]
    exact ⟨hTrB ha.1, ha.2⟩
  have hsumB := sum_rep40_trRef_eq_sq259 hpodd hR D
  rw [← hBC, ← hTD] at hsumB
  have hsplit := Finset.sum_sdiff (s₁ := TC) (s₂ := BC) hTCsub
    (f := fun m => rep40 TD (m + m))
  have hbadle : (∑ m ∈ BC \ TC, rep40 TD (m + m)) ≤ (BC \ TC).card * BD.card := by
    calc (∑ m ∈ BC \ TC, rep40 TD (m + m))
        ≤ ∑ _m ∈ BC \ TC, TD.card :=
          Finset.sum_le_sum fun m _ => rep40_le_card259 _
      _ = (BC \ TC).card * TD.card := by
          rw [Finset.sum_const]; simp [smul_eq_mul]
      _ ≤ (BC \ TC).card * BD.card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hTDsub)
  have hcarddiff : (BC \ TC).card = BC.card - TC.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTCsub]
  rw [hcarddiff] at hbadle
  omega

/-- **Summed fiber bound** (`sq_sum_trRef_le259`): in `ℝ`,
`Σ_D |Tr_D|² ≤ Σ_C P40(Tr_C) + Σ_C (|B_C|−|Tr_C|)·|B_C|` under Reach249.
Combines the per-`D` fiber bound with §4's exact identity
`Σ_C P40(Tr_C) = Σ_D R_D(Tr)` and the fiber partition of `B_C`. -/
theorem sq_sum_trRef_le259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr) :
    (∑ D : Γ → ZMod 4 × ZMod 4,
        ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
      ≤ (∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
        + ∑ C : Γ → ZMod 2 × ZMod 2,
          (((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
            - ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
          * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hTrB, -, -, -, -, -⟩ :=
    reach_characterization249 hR
  have hfiber : (∑ D : Γ → ZMod 4 × ZMod 4,
        ((B.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card
          - (Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card)
        * (B.filter (fun a => refKey256 Γ zc a = D)).card)
      = ∑ C : Γ → ZMod 2 × ZMod 2,
          ((B.filter (fun a => classKey249 Γ zc a = C)).card
            - (Tr.filter (fun a => classKey249 Γ zc a = C)).card)
          * (B.filter (fun a => classKey249 Γ zc a = C)).card := by
    calc (∑ D : Γ → ZMod 4 × ZMod 4,
            ((B.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card
              - (Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card)
            * (B.filter (fun a => refKey256 Γ zc a = D)).card)
        = ∑ C : Γ → ZMod 2 × ZMod 2,
            ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
              ((B.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card
                - (Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card)
              * (B.filter (fun a => refKey256 Γ zc a = D)).card :=
          (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
            (t := Finset.univ) (g := coarsen256)
            (f := fun D =>
              ((B.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card
                - (Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card)
              * (B.filter (fun a => refKey256 Γ zc a = D)).card)
            (fun D _ => Finset.mem_univ _)).symm
      _ = ∑ C : Γ → ZMod 2 × ZMod 2,
            ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
              ((B.filter (fun a => classKey249 Γ zc a = C)).card
                - (Tr.filter (fun a => classKey249 Γ zc a = C)).card)
              * (B.filter (fun a => refKey256 Γ zc a = D)).card :=
          Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D hD => by
            rw [(Finset.mem_filter.mp hD).2]
      _ = ∑ C : Γ → ZMod 2 × ZMod 2,
            ((B.filter (fun a => classKey249 Γ zc a = C)).card
              - (Tr.filter (fun a => classKey249 Γ zc a = C)).card)
            * (∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
                (B.filter (fun a => refKey256 Γ zc a = D)).card) := by
          apply Finset.sum_congr rfl
          intro C _
          rw [Finset.mul_sum]
      _ = ∑ C : Γ → ZMod 2 × ZMod 2,
            ((B.filter (fun a => classKey249 Γ zc a = C)).card
              - (Tr.filter (fun a => classKey249 Γ zc a = C)).card)
            * (B.filter (fun a => classKey249 Γ zc a = C)).card := by
          apply Finset.sum_congr rfl
          intro C _
          rw [sum_card_ref_fiber259]
  have hNat : (∑ D : Γ → ZMod 4 × ZMod 4,
        (Tr.filter (fun a => refKey256 Γ zc a = D)).card ^ 2)
      ≤ (∑ C : Γ → ZMod 2 × ZMod 2,
          P40 (Tr.filter (fun a => classKey249 Γ zc a = C)))
        + ∑ C : Γ → ZMod 2 × ZMod 2,
          ((B.filter (fun a => classKey249 Γ zc a = C)).card
            - (Tr.filter (fun a => classKey249 Γ zc a = C)).card)
          * (B.filter (fun a => classKey249 Γ zc a = C)).card := by
    calc (∑ D : Γ → ZMod 4 × ZMod 4,
            (Tr.filter (fun a => refKey256 Γ zc a = D)).card ^ 2)
        ≤ ∑ D : Γ → ZMod 4 × ZMod 4,
            ((∑ m ∈ Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D),
                rep40 (Tr.filter (fun a => refKey256 Γ zc a = D)) (m + m))
            + ((B.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card
              - (Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card)
              * (B.filter (fun a => refKey256 Γ zc a = D)).card) :=
          Finset.sum_le_sum fun D _ => sq_trRef_le_retained_add259 hpodd hR D
      _ = (∑ D : Γ → ZMod 4 × ZMod 4,
              ∑ m ∈ Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D),
                rep40 (Tr.filter (fun a => refKey256 Γ zc a = D)) (m + m))
            + ∑ D : Γ → ZMod 4 × ZMod 4,
              ((B.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card
                - (Tr.filter (fun a => classKey249 Γ zc a = coarsen256 D)).card)
              * (B.filter (fun a => refKey256 Γ zc a = D)).card :=
          Finset.sum_add_distrib
      _ = (∑ C : Γ → ZMod 2 × ZMod 2,
            P40 (Tr.filter (fun a => classKey249 Γ zc a = C)))
          + ∑ C : Γ → ZMod 2 × ZMod 2,
            ((B.filter (fun a => classKey249 Γ zc a = C)).card
              - (Tr.filter (fun a => classKey249 Γ zc a = C)).card)
            * (B.filter (fun a => classKey249 Γ zc a = C)).card := by
          rw [← sum_P40_class_eq_sum_retained259 hpodd Tr, hfiber]
  have hR2 : (((∑ D : Γ → ZMod 4 × ZMod 4,
        (Tr.filter (fun a => refKey256 Γ zc a = D)).card ^ 2 : ℕ)) : ℝ)
      ≤ (((∑ C : Γ → ZMod 2 × ZMod 2,
            P40 (Tr.filter (fun a => classKey249 Γ zc a = C))
          + ∑ C : Γ → ZMod 2 × ZMod 2,
            ((B.filter (fun a => classKey249 Γ zc a = C)).card
              - (Tr.filter (fun a => classKey249 Γ zc a = C)).card)
            * (B.filter (fun a => classKey249 Γ zc a = C)).card : ℕ)) : ℝ) := by
    exact_mod_cast hNat
  push_cast at hR2
  have hdiff : ∀ C : Γ → ZMod 2 × ZMod 2,
      (((B.filter (fun a => classKey249 Γ zc a = C)).card
          - (Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℕ) : ℝ)
        = ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
          - ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) := by
    intro C
    apply Nat.cast_sub
    apply Finset.card_le_card
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hTrB ha.1, ha.2⟩
  simp only [hdiff] at hR2
  exact hR2

/-! ## §6. Coarsening fibers have `4^|Γ|` elements; class-square bound -/

/-- Each fiber of `ZMod.castHom (2∣4) : ZMod 4 → ZMod 2` has 2 elements
(`decide` over the finite types). -/
theorem card_castHom_fiber259 (y : ZMod 2) :
    (Finset.univ.filter (fun x : ZMod 4 =>
      ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) x = y)).card = 2 := by
  have h : ∀ y : ZMod 2,
      (Finset.univ.filter (fun x : ZMod 4 =>
        ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) x = y)).card = 2 := by
    decide
  exact h y

/-- **Fiber cardinality** (`card_coarsen_fiber259`):
`#{D : coarsen256 D = C} = 4^|Γ|` (2 choices per coordinate per character,
`2·2` per character). -/
theorem card_coarsen_fiber259 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (C : Γ → ZMod 2 × ZMod 2) :
    (Finset.univ.filter (fun D => coarsen256 D = C)).card = 4 ^ Γ.card := by
  classical
  have hpair : ∀ γ : Γ,
      (Finset.univ.filter (fun xy : ZMod 4 × ZMod 4 =>
        (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.1,
          ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.2) = C γ)).card = 4 := by
    intro γ
    have hset : (Finset.univ.filter (fun xy : ZMod 4 × ZMod 4 =>
          (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.1,
            ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.2) = C γ))
        = (Finset.univ.filter (fun x : ZMod 4 =>
            ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) x = (C γ).1))
          ×ˢ (Finset.univ.filter (fun y : ZMod 4 =>
            ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) y = (C γ).2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.ext_iff]
    rw [hset, Finset.card_product, card_castHom_fiber259, card_castHom_fiber259]
  have hset2 : (Finset.univ.filter (fun D => coarsen256 D = C))
      = Fintype.piFinset (fun γ : Γ => Finset.univ.filter
          (fun xy : ZMod 4 × ZMod 4 =>
            (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.1,
              ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.2) = C γ)) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h γ
      exact congrFun h γ
    · intro h
      funext γ
      exact h γ
  have hprod : (∏ γ : Γ, (Finset.univ.filter (fun xy : ZMod 4 × ZMod 4 =>
        (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.1,
          ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) xy.2) = C γ)).card)
      = ∏ _γ : Γ, 4 :=
    Finset.prod_congr rfl fun γ _ => hpair γ
  rw [hset2, Fintype.card_piFinset, hprod, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]

/-- **Class squares vs refined squares** (`sum_sq_class_le259`):
`Σ_C |B_C|² ≤ 4^|Γ| · Σ_D |B_D|²` (fiberwise Cauchy with fiber size `4^d`;
no class-balance assumption needed). -/
theorem sum_sq_class_le259 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {B : Finset (ZMod p)} :
    (∑ C : Γ → ZMod 2 × ZMod 2,
        ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2)
      ≤ (4 : ℝ) ^ Γ.card * ∑ D : Γ → ZMod 4 × ZMod 4,
          ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2 := by
  classical
  have hper : ∀ C : Γ → ZMod 2 × ZMod 2,
      ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2
        ≤ (4 : ℝ) ^ Γ.card * ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2 := by
    intro C
    have hcardR : ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        = ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) := by
      have hNat := sum_card_ref_fiber259 (Γ := Γ) (zc := zc) (B := B) C
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hNat
      push_cast at hcast
      exact hcast.symm
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun D => coarsen256 D = C))
      (fun _ : Γ → ZMod 4 × ZMod 4 => (1 : ℝ))
      (fun D => ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    simp only [Finset.sum_const, one_pow, nsmul_eq_mul, mul_one, one_mul] at hCS
    rw [card_coarsen_fiber259] at hCS
    push_cast at hCS
    rw [hcardR]
    exact hCS
  calc (∑ C : Γ → ZMod 2 × ZMod 2,
          ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          (4 : ℝ) ^ Γ.card * ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2 :=
        Finset.sum_le_sum fun C _ => hper C
    _ = (4 : ℝ) ^ Γ.card * ∑ C : Γ → ZMod 2 × ZMod 2,
          ∑ D ∈ Finset.univ.filter (fun D => coarsen256 D = C),
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ = (4 : ℝ) ^ Γ.card * ∑ D : Γ → ZMod 4 × ZMod 4,
          ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2 := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.univ) (g := coarsen256)
          (f := fun D => ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
          (fun D _ => Finset.mem_univ _)

/-! ## §7. Retention under uniform per-refined-class densities -/

/-- **Retention under uniform densities** (`retention_of_uniform259`):
if `β'·|B_D| ≤ |Tr_D|` for all refined `D` and `β'·|B_C| ≤ |Tr_C|` for all
`C` (`0 ≤ β' ≤ 1`), then
`(β'² − 4^d(1−β'))·Σ_D|B_D|² ≤ Σ_C P40(Tr_C)`.
The coefficient is positive iff `β'` is above the fiber threshold
(`β' > 2√2−2` at `d=1`). Note the uniform hypotheses are *not* implied by
Reach249 + global `β > 1/2` (§2): this is a conditional retention theorem. -/
theorem retention_of_uniform259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)
        ≤ ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hC : ∀ C : Γ → ZMod 2 × ZMod 2,
      β' * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        ≤ ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)) :
    (β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β'))
        * (∑ D : Γ → ZMod 4 × ZMod 4,
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
  have hsqD : β' ^ 2 * (∑ D : Γ → ZMod 4 × ZMod 4,
        ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
      ≤ ∑ D : Γ → ZMod 4 × ZMod 4,
          ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ => ?_
    have h2 := pow_le_pow_left₀
      (mul_nonneg hβ'0 (Nat.cast_nonneg _)) (hD D) 2
    rwa [mul_pow] at h2
  have hdiff : (∑ C : Γ → ZMod 2 × ZMod 2,
        (((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
          - ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
        * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
      ≤ (1 - β') * ∑ C : Γ → ZMod 2 × ZMod 2,
          ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun C _ => ?_
    have hle : ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
          - ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        ≤ (1 - β') * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) := by
      have h := hC C
      linarith
    calc (((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
            - ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
          * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        ≤ ((1 - β') * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
            * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      _ = (1 - β') * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2 := by
          ring
  have hmain := sq_sum_trRef_le259 hpodd hR
  have hclassle := sum_sq_class_le259 (Γ := Γ) (zc := zc) (B := B)
  have hstep : (1 - β') * (∑ C : Γ → ZMod 2 × ZMod 2,
        ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ^ 2)
      ≤ (1 - β') * ((4 : ℝ) ^ Γ.card * ∑ D : Γ → ZMod 4 × ZMod 4,
          ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hclassle (by linarith)
  have heq : (β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β'))
        * (∑ D : Γ → ZMod 4 × ZMod 4,
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
      = β' ^ 2 * (∑ D : Γ → ZMod 4 × ZMod 4,
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2)
        - (1 - β') * ((4 : ℝ) ^ Γ.card * ∑ D : Γ → ZMod 4 × ZMod 4,
            ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ^ 2) := by
    ring
  rw [heq]
  linarith [hsqD, hmain, hdiff, hstep]

/-- **Retention against `|B|²/16^d`** (`retention_of_uniform_ge259`):
under the uniform hypotheses and nonnegativity of the coefficient,
`coeff · |B|²/16^d ≤ Σ_C P40(Tr_C)` (Sub260 Cauchy
`Σ_D|B_D|² ≥ |B|²/16^d`). -/
theorem retention_of_uniform_ge259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)
        ≤ ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hC : ∀ C : Γ → ZMod 2 × ZMod 2,
      β' * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        ≤ ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
    (hcoeff : 0 ≤ β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β')) :
    (β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β'))
        * ((B.card : ℝ) ^ 2 / (16 : ℝ) ^ Γ.card)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
  have hret := retention_of_uniform259 hpodd hR hβ'0 hβ'1 hD hC
  have hCauchy := sum_sq_ref_ge256 Γ zc B
  refine le_trans ?_ hret
  exact mul_le_mul_of_nonneg_left hCauchy hcoeff

/-- Arithmetic identity for the crossover (`div_eq_aux259`):
`(1/256)·β·(βB)²/8^d = (β³2^d/256)·(B²/(2^d·8^d))`. -/
theorem div_eq_aux259 {β B : ℝ} {d : ℕ} :
    (1 / 256 : ℝ) * β * (β * B) ^ 2 / (8 : ℝ) ^ d
      = (β ^ 3 * (2 : ℝ) ^ d / 256) * (B ^ 2 / ((2 : ℝ) ^ d * (8 : ℝ) ^ d)) := by
  have h2 : ((2 : ℝ) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h8 : ((8 : ℝ) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- **`SummedIntMid251` under uniform densities + crossover**
(`summedIntMid_of_uniform259`): if the fiber coefficient dominates
`β³·2^d/256` (`β = |Tr|/|B|`), the summed bound holds. E.g. at `d=1`,
`β=0.75` it suffices that `β'² − 4(1−β') ≥ 0.0033`, i.e. `β' ≳ 0.829`. -/
theorem summedIntMid_of_uniform259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ)
    {β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)
        ≤ ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hC : ∀ C : Γ → ZMod 2 × ZMod 2,
      β' * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        ≤ ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
    (hcoeffβ : (((Tr.card : ℝ) / (B.card : ℝ)) ^ 3 * (2 : ℝ) ^ Γ.card / 256)
      ≤ β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β')) :
    SummedIntMid251 Γ zc γ₁ B Tr := by
  obtain ⟨-, -, -, -, -, -, -, -, hTrB, -, hTrNe, -, -, -⟩ :=
    reach_characterization249 hR
  have hBne : B.Nonempty := hTrNe.mono hTrB
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hcoeff : 0 ≤ β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β') := by
    refine le_trans ?_ hcoeffβ
    positivity
  have hret := retention_of_uniform_ge259 hpodd hR hβ'0 hβ'1 hD hC hcoeff
  have hEqR : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ))
      = ∑ C : Γ → ZMod 2 × ZMod 2,
          ((intMid251 (zc γ₁)
            (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) := by
    have h := summed_P40_eq_summed_intMid251 (zc := zc) hpodd hγ₁ Tr
    have hcast : (((∑ C : Γ → ZMod 2 × ZMod 2,
          P40 (Tr.filter (fun a => classKey249 Γ zc a = C))) : ℕ) : ℝ)
        = (((∑ C : Γ → ZMod 2 × ZMod 2,
            intMid251 (zc γ₁)
              (Tr.filter (fun a => classKey249 Γ zc a = C))) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    exact hcast
  set β : ℝ := (Tr.card : ℝ) / (B.card : ℝ) with hβdef
  have hβeq : (Tr.card : ℝ) = β * (B.card : ℝ) := by
    rw [hβdef, div_mul_cancel₀ _ hBposR.ne']
  have h16 : (16 : ℝ) ^ Γ.card = (2 : ℝ) ^ Γ.card * (8 : ℝ) ^ Γ.card := by
    rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]
  have h8ne : ((8 : ℝ) ^ Γ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2ne : ((2 : ℝ) ^ Γ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hkey : (β ^ 3 * (2 : ℝ) ^ Γ.card / 256) * ((B.card : ℝ) ^ 2 / (16 : ℝ) ^ Γ.card)
      ≤ ∑ C : Γ → ZMod 2 × ZMod 2,
          ((P40 (Tr.filter (fun a => classKey249 Γ zc a = C)) : ℕ) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hcoeffβ
      (div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))) hret
  unfold SummedIntMid251
  rw [← hEqR, ← hβdef]
  refine le_trans ?_ hkey
  rw [hβeq, h16]
  rw [div_eq_aux259]

/-- **Dense weak form under uniform densities + crossover**
(`weak_dense_of_uniform259`): Reach249 + `β > 1/2` + uniform `β'`-densities
per refined/mod-2 class + `β³·2^d/256 ≤ β'² − 4^d(1−β')` ⇒ genuine weak
form at the trace (via Sub251 `weak_dense_of_reach_summed251'`). -/
theorem weak_dense_of_uniform259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (hβdense : (1 / 2 : ℝ) < (Tr.card : ℝ) / (B.card : ℝ))
    {β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)
        ≤ ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hC : ∀ C : Γ → ZMod 2 × ZMod 2,
      β' * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ)
        ≤ ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
    (hcoeffβ : (((Tr.card : ℝ) / (B.card : ℝ)) ^ 3 * (2 : ℝ) ^ Γ.card / 256)
      ≤ β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β')) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) :=
  weak_dense_of_reach_summed251' hpodd hR hβdense
    (fun γ₁ hγ₁ => summedIntMid_of_uniform259 hpodd hR hγ₁ hβ'0 hβ'1 hD hC hcoeffβ)

/-! ## §8. Sval additivity for arbitrary principal triples in reachable `B`

For same-class triples this is Sub249 `theta_midpoint249` (second
component) and §3 above. For *arbitrary* principal triples `a,b,m ∈ B`
(no class assumption) the same additivity `s_a+s_b = 2s_m` holds because
`‖γ(a−zcγ)−1‖ ≤ 1/42` forces `|θγ(a)| ≤ 1/168`, so
`s_a+s_b−2s_m` is a multiple of `p` of absolute value `< p`, hence `0`.
Consequences: `θγ(m) = (θγ(a)+θγ(b))/2`, and the sign patterns
`(+,+,-)`, `(-,-,+)` are impossible. -/

/-- **Sval bound in reachable `B`** (`abs_sval_le259`):
`168·|sval_γ(a)| ≤ p` for `a ∈ B`, `γ ∈ Γ`. From
`2·sin(π|θ|) = ‖γ(a−zcγ)−1‖ ≤ 1/42` and Jordan's inequality
`Real.mul_le_sin`: `sin(π|θ|) ≥ 2|θ|`, so `|θ| ≤ 1/168`. -/
theorem abs_sval_le259 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ∈ Γ) {a : ZMod p} (ha : a ∈ B) :
    168 * |sval249 p (kappa249 γ) (a - zc γ).val| ≤ (p : ℤ) := by
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
  obtain ⟨hBohr, -, -, hRc, -, -, -, -, -, -, -, -, -, -⟩ :=
    reach_characterization249 hR
  have hnorm : ‖γ (a - zc γ) - 1‖ ≤ 1 / 42 :=
    le_trans (hBohr a ha γ hγ) (hRc γ hγ).1
  set θ : ℝ := theta249 p (kappa249 γ) (a - zc γ).val with hθdef
  have hθhalf : |θ| ≤ 1 / 2 := abs_theta249_le_half hppos
  have hsinle : Real.sin (Real.pi * |θ|) ≤ 1 / 84 := by
    have h1 : ‖γ (a - zc γ) - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
      rw [gamma_eq_exp_theta249, norm_exp_sub_one249,
        show (2 * Real.pi * θ) / 2 = Real.pi * θ by ring]
    rw [h1, abs_sin_pi_mul_abs249 hθhalf] at hnorm
    linarith
  have hjordan := Real.mul_le_sin (x := Real.pi * |θ|)
    (mul_nonneg Real.pi_pos.le (abs_nonneg θ))
    (by have h := mul_le_mul_of_nonneg_left hθhalf Real.pi_pos.le
        linarith [h])
  have hid : (2 : ℝ) / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by
    rw [div_mul_eq_mul_div, show (2 : ℝ) * (Real.pi * |θ|) = (2 * |θ|) * Real.pi by ring,
      mul_div_cancel_right₀ _ Real.pi_ne_zero]
  rw [hid] at hjordan
  have hθle : |θ| ≤ 1 / 168 := by linarith [hjordan, hsinle]
  have habsR : |(sval249 p (kappa249 γ) (a - zc γ).val : ℝ)| ≤ (p : ℝ) / 168 := by
    have hθabs : |θ| = |(sval249 p (kappa249 γ) (a - zc γ).val : ℝ)| / (p : ℝ) := by
      unfold theta249 at hθdef
      rw [hθdef, abs_div, abs_of_pos hpR]
    rw [hθabs] at hθle
    have := (div_le_iff₀ hpR).mp hθle
    linarith [this]
  have h2 : (((168 * |sval249 p (kappa249 γ) (a - zc γ).val| : ℤ)) : ℝ)
      ≤ (p : ℝ) := by
    push_cast
    linarith [habsR]
  exact_mod_cast h2

/-- **Sval additivity for arbitrary principal triples in `B`**
(`sval_add_of_mem_B259`): if `a,b,m ∈ B` and `m+m = a+b` in `ZMod p`, then
for every `γ ∈ Γ`, `s_γ(a) + s_γ(b) = 2·s_γ(m)` in `ℤ`, i.e.
`θ_γ(m) = (θ_γ(a)+θ_γ(b))/2`. No class assumption: the congruence
`va+vb ≡ 2vm (mod p)` gives `sa+sb−2sm = p·T`, and §`-bound`
`168|s| ≤ p` forces `|sa+sb−2sm| < p`, hence `T = 0`. -/
theorem sval_add_of_mem_B259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {a b m : ZMod p} (ha : a ∈ B) (hb : b ∈ B) (hm : m ∈ B)
    (hmm : m + m = a + b) {γ : AddChar (ZMod p) ℂ} (hγ : γ ∈ Γ) :
    sval249 p (kappa249 γ) (a - zc γ).val
      + sval249 p (kappa249 γ) (b - zc γ).val
      = 2 * sval249 p (kappa249 γ) (m - zc γ).val := by
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hpI : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hppos
  set k := kappa249 γ with hkdef
  set va := (a - zc γ).val with hvadef
  set vb := (b - zc γ).val with hvbdef
  set vm := (m - zc γ).val with hvmdef
  set sa := sval249 p k va with hsadef
  set sb := sval249 p k vb with hsbdef
  set sm := sval249 p k vm with hsmdef
  set qa := q249 p k va with hqadef
  set qb := q249 p k vb with hqbdef
  set qm := q249 p k vm with hqmdef
  have hva_lt : va < p := ZMod.val_lt _
  have hvb_lt : vb < p := ZMod.val_lt _
  have hvm_lt : vm < p := ZMod.val_lt _
  have hmodeq : va + vb ≡ 2 * vm [MOD p] := by
    have e1 : ((va : ℕ) : ZMod p) = a - zc γ := ZMod.natCast_zmod_val _
    have e2 : ((vb : ℕ) : ZMod p) = b - zc γ := ZMod.natCast_zmod_val _
    have e3 : ((vm : ℕ) : ZMod p) = m - zc γ := ZMod.natCast_zmod_val _
    have hsumZ : (a - zc γ) + (b - zc γ) = (m - zc γ) + (m - zc γ) := by
      linear_combination -hmm
    have hcast : (((va + vb : ℕ)) : ZMod p) = (((2 * vm : ℕ)) : ZMod p) := by
      calc (((va + vb : ℕ)) : ZMod p) = (a - zc γ) + (b - zc γ) := by
            push_cast
            rw [e1, e2]
        _ = (m - zc γ) + (m - zc γ) := hsumZ
        _ = (((2 * vm : ℕ)) : ZMod p) := by
            push_cast
            rw [e3]
            ring
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hmod : (va + vb) % p = (2 * vm) % p := hmodeq
  have hcases : va + vb = 2 * vm ∨ va + vb = 2 * vm + p ∨ 2 * vm = va + vb + p := by
    by_cases hS : va + vb < p
    · by_cases hV : 2 * vm < p
      · rw [Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hV] at hmod
        exact Or.inl hmod
      · have hmodV : (2 * vm) % p = 2 * vm - p := by
          rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2 * vm),
            Nat.mod_eq_of_lt (by omega : 2 * vm - p < p)]
        rw [Nat.mod_eq_of_lt hS, hmodV] at hmod
        exact Or.inr (Or.inr (by omega))
    · by_cases hV : 2 * vm < p
      · have hmodS : (va + vb) % p = va + vb - p := by
          rw [Nat.mod_eq_sub_mod (by omega : p ≤ va + vb),
            Nat.mod_eq_of_lt (by omega : va + vb - p < p)]
        rw [hmodS, Nat.mod_eq_of_lt hV] at hmod
        exact Or.inr (Or.inl (by omega))
      · have hmodS : (va + vb) % p = va + vb - p := by
          rw [Nat.mod_eq_sub_mod (by omega : p ≤ va + vb),
            Nat.mod_eq_of_lt (by omega : va + vb - p < p)]
        have hmodV : (2 * vm) % p = 2 * vm - p := by
          rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2 * vm),
            Nat.mod_eq_of_lt (by omega : 2 * vm - p < p)]
        rw [hmodS, hmodV] at hmod
        exact Or.inl (by omega)
  have ea := p_mul_q249_add_sval249 (p := p) (k := k) (v := va) hppos
  have eb := p_mul_q249_add_sval249 (p := p) (k := k) (v := vb) hppos
  have em := p_mul_q249_add_sval249 (p := p) (k := k) (v := vm) hppos
  obtain ⟨T, hT⟩ : ∃ T : ℤ, sa + sb - 2 * sm = (p : ℤ) * T := by
    rcases hcases with h | h | h
    · refine ⟨-(qa + qb - 2 * qm), ?_⟩
      have hkval : ((k * va : ℕ) : ℤ) + ((k * vb : ℕ) : ℤ)
          = 2 * ((k * vm : ℕ) : ℤ) := by
        have hcast : ((va + vb : ℕ) : ℤ) = ((2 * vm : ℕ) : ℤ) := by
          exact_mod_cast h
        push_cast at hcast ⊢
        linear_combination (k : ℤ) * hcast
      linear_combination ea + eb - 2 * em + hkval
    · refine ⟨(k : ℤ) - (qa + qb - 2 * qm), ?_⟩
      have hkval : ((k * va : ℕ) : ℤ) + ((k * vb : ℕ) : ℤ)
          = 2 * ((k * vm : ℕ) : ℤ) + (k : ℤ) * (p : ℤ) := by
        have hcast : ((va + vb : ℕ) : ℤ) = (((2 * vm + p : ℕ)) : ℤ) := by
          exact_mod_cast h
        push_cast at hcast ⊢
        linear_combination (k : ℤ) * hcast
      linear_combination ea + eb - 2 * em + hkval
    · refine ⟨-(k : ℤ) - (qa + qb - 2 * qm), ?_⟩
      have hkval : ((k * va : ℕ) : ℤ) + ((k * vb : ℕ) : ℤ)
          = 2 * ((k * vm : ℕ) : ℤ) - (k : ℤ) * (p : ℤ) := by
        have hcast : (((2 * vm : ℕ)) : ℤ) = ((va + vb + p : ℕ) : ℤ) := by
          exact_mod_cast h
        push_cast at hcast ⊢
        linear_combination (-(k : ℤ)) * hcast
      linear_combination ea + eb - 2 * em + hkval
  have hb1 : 168 * |sa| ≤ (p : ℤ) := abs_sval_le259 hR hγ ha
  have hb2 : 168 * |sb| ≤ (p : ℤ) := abs_sval_le259 hR hγ hb
  have hb3 : 168 * |sm| ≤ (p : ℤ) := abs_sval_le259 hR hγ hm
  have htri : |sa + sb - 2 * sm| ≤ |sa| + |sb| + 2 * |sm| := by
    have h1 : |sa + sb - 2 * sm| ≤ |sa + sb| + |2 * sm| := by
      have hh := abs_add_le (sa + sb) (-(2 * sm))
      simpa [sub_eq_add_neg] using hh
    have h2 : |2 * sm| = 2 * |sm| := by rw [abs_mul]; norm_num
    have h3 : |sa + sb| ≤ |sa| + |sb| := abs_add_le _ _
    linarith [h1, h2, h3]
  have hlt : |sa + sb - 2 * sm| < (p : ℤ) := by omega
  have hT0 : T = 0 := by
    by_contra hne
    have hT1 : 1 ≤ |T| := by
      have hpos : 0 < |T| := abs_pos.mpr hne
      omega
    have hge : (p : ℤ) ≤ (p : ℤ) * |T| :=
      le_mul_of_one_le_right hpI.le hT1
    have heq : |sa + sb - 2 * sm| = (p : ℤ) * |T| := by
      rw [hT, abs_mul, abs_of_nonneg hpI.le]
    omega
  rw [hT0] at hT
  simp at hT
  omega

/-- **Forbidden sign patterns** (`theta_sign259`): for a principal triple
in reachable `B`, per `γ ∈ Γ`: `s_a, s_b > 0 ⇒ s_m > 0` and
`s_a, s_b < 0 ⇒ s_m < 0` (the patterns `(+,+,-)`, `(-,-,+)` cannot occur);
immediate from `sval_add_of_mem_B259`. -/
theorem theta_sign259 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    {a b m : ZMod p} (ha : a ∈ B) (hb : b ∈ B) (hm : m ∈ B)
    (hmm : m + m = a + b) {γ : AddChar (ZMod p) ℂ} (hγ : γ ∈ Γ) :
    (0 < sval249 p (kappa249 γ) (a - zc γ).val
      → 0 < sval249 p (kappa249 γ) (b - zc γ).val
      → 0 < sval249 p (kappa249 γ) (m - zc γ).val)
    ∧ (sval249 p (kappa249 γ) (a - zc γ).val < 0
      → sval249 p (kappa249 γ) (b - zc γ).val < 0
      → sval249 p (kappa249 γ) (m - zc γ).val < 0) := by
  have h := sval_add_of_mem_B259 hpodd hR ha hb hm hmm hγ
  constructor <;> intro h1 h2 <;> omega

end Erdos787Analytic.Sub273Retention

#print axioms Erdos787Analytic.Sub273Retention.tr_eq_inter259
#print axioms Erdos787Analytic.Sub273Retention.card_class_tr_ge259
#print axioms Erdos787Analytic.Sub273Retention.exists_subset_empty_class259
#print axioms Erdos787Analytic.Sub273Retention.q_add_of_sameClass259
#print axioms Erdos787Analytic.Sub273Retention.refKey_eq_of_sameClass259
#print axioms Erdos787Analytic.Sub273Retention.rep40_class_eq_sum_refined259
#print axioms Erdos787Analytic.Sub273Retention.sum_P40_class_eq_sum_retained259
#print axioms Erdos787Analytic.Sub273Retention.sum_card_ref_fiber259
#print axioms Erdos787Analytic.Sub273Retention.rep40_le_card259
#print axioms Erdos787Analytic.Sub273Retention.sum_rep40_trRef_eq_sq259
#print axioms Erdos787Analytic.Sub273Retention.sum_P40_B_eq_sum_sq_ref259
#print axioms Erdos787Analytic.Sub273Retention.sq_trRef_le_retained_add259
#print axioms Erdos787Analytic.Sub273Retention.sq_sum_trRef_le259
#print axioms Erdos787Analytic.Sub273Retention.card_castHom_fiber259
#print axioms Erdos787Analytic.Sub273Retention.card_coarsen_fiber259
#print axioms Erdos787Analytic.Sub273Retention.sum_sq_class_le259
#print axioms Erdos787Analytic.Sub273Retention.retention_of_uniform259
#print axioms Erdos787Analytic.Sub273Retention.retention_of_uniform_ge259
#print axioms Erdos787Analytic.Sub273Retention.div_eq_aux259
#print axioms Erdos787Analytic.Sub273Retention.summedIntMid_of_uniform259
#print axioms Erdos787Analytic.Sub273Retention.weak_dense_of_uniform259
#print axioms Erdos787Analytic.Sub273Retention.abs_sval_le259
#print axioms Erdos787Analytic.Sub273Retention.sval_add_of_mem_B259
#print axioms Erdos787Analytic.Sub273Retention.theta_sign259
