import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub229KMExtract
import Erdos787Analytic.Sub196InitCases
import Erdos787Analytic.BernsteinChang
import Erdos787Analytic.BohrSets

/-!
# Sub241: Kelley--Meka formalization assessment skeleton (scratch only)

Scratch only: `C:\Temp\opencode\sub241_kmformal.lean` (+ report
`C:\Temp\opencode\sub241_kmreport.md`). No edits to `proofs/`,
`verify_all.py`, `README`. No `sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub241_kmformal.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What is stated / proved here

* `KMInput241 C`: **named hypothesis** (definition, not a theorem): the
  Kelley--Meka Thm 1.2/6.1 supersaturation bound (arXiv:2302.05537v6)
  in the downstream `M, T ⊆ [0,M]` form
  `|T|²·exp(-(C·(log(2M/|T|))¹²)) ≤ midRepInt T`, `C` symbolic existential
  (the paper gives no numeric constant; Sub229).  Proved:
  `KMInput241 C ↔ KMInput230 C` (`Iff.rfl`, same formula as Sub230).
* `kf0_241 C := ⌈((C·16000¹²+3)/363)¹³⌉₊ ⊔ 2` (explicit in `C`, adapted
  from Sub229's `kf0_229` with `1000·log kf + 3000` in place of
  `+2805`, coefficient `16000 = 13·1000 + 3000`) and `budget241`:
  for `kf ≥ kf0_241 C`, `0 ≤ L ≤ 1000·log kf + 3000` implies
  `C·L¹² + log 8 ≤ 363·kf`.  Proof is Sub229 `budget229`'s argument
  (`u = kf^(1/13)`, `log kf ≤ 13u`) with the constant adjusted.
* `hp1_km241`: **derived corollary proved from `KMInput241 C`**:
  `T ⊆ ZMod N`, `1/(544·(Dd kf)⁴) ≤ |T|/N`, `kf ≥ kf0_241 C`
  `⇒ |T|²/(8·exp(363·kf)) ≤ midRepSum44 T`.  Reuses Sub230's
  `density34_min230`-shape log bound (`log_two_mul_div_le230`),
  transfer `midRepInt_reps_le_midRepSum44`, and reps lemmas.
* `hp1_prod209_km241`: same at a produced tuple `T = X''.image f`
  (`ProducedTuple209`), replacing `InitFirstOrWeak196` by
  `KMInput241 C + kf ≥ kf0_241 C`.
* `hp1_prod209_of_km_or_init241`: disjunction bridge: the hp1
  conclusion at a produced tuple follows from
  `(KMInput241 C ∧ kf ≥ kf0_241 C) ∨ InitFirstOrWeak196`.
  The second disjunct is Sub209 `hP1prod209` (tree-proved modulo
  `InitFirstOrWeak196`, Sub196).  Hence **if Sub242 discharges
  `InitFirstOrWeak196`, `KMInput241` is unnecessary for hp1**
  (the `pair(S)` level-0 route: `pair(S) ≥ P40(S) = midRepSum44(S)`
  downstream, Sub214/Sub215 interface).

## Genuine KM sub-lemmas proved here (no `sorry`)

* **KM Prop 4.1 (weighted pigeonhole / first-moment method), §4.1**:
  `weighted_pigeonhole241` (part i) and
  `weighted_pigeonhole_ge241` (part iii).  This is the engine of the
  KM sifting lemma (Lemma 4.2/4.7/4.11): applied to the `s`-indexed
  family `A'(s) = A ∩ (A+s₁) ∩ …`, it produces the sifted subset.
* **KM sifting counting identities, `k = 2` case (§7)**:
  `count_sift241` (`#{s : a,b ∈ A'(s)} = R_A⁻(a-b)`),
  `sum_card_siftSet241` (`∑_s |A'(s)| = |A|²`),
  `sum_sq_siftSet241` (`∑_s |A'(s)|² = ∑_x R_A⁻(x)²`), and the weighted
  `sum_sift_weighted241`
  (`∑_s ∑_{a,b∈A'(s)} f(a-b) = ∑_x R_A⁻(x)²·f(x)`, KM Remark 4.3 for
  `k = 2`).  General `k ≥ 3` (tuple shifts) and the median selection
  combining these with Prop 4.1(iii) are *not* formalized here
  (see report §3 for the remaining gap).
* **KM Lemma C.4 / Chang bound in KM shape (§5 spectral step input)**:
  `chang_km241`: for nonempty `A ⊆ ZMod p` there is a dissociated
  `Δ ⊆ Spec_{1/2}(A)` spanning the `1/2`-large spectrum with
  `|Δ| ≤ 8·log(2/α)`, `α = |A|/p`.  Proved from tree Bernstein--Chang
  (`BernsteinChang.exists_dissociated_span_largeSpectrum_card_le`,
  `card_mul_sq_le_two_mul_log_of_dissociated`), which is the
  dissociated analogue (stronger than linear independence) of KM's
  finite-field Chang lemma C.4.

Everything else in KM §§4--8 is **not** proved here; see
`sub241_kmreport.md` for the lemma-by-lemma mapping to tree lemmas,
size estimates, and the feasibility verdict.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open scoped Pointwise

namespace Erdos787Analytic.Sub241KMFormal

/-! ## §1. KM input in `M, T` form -/

/-- **Kelley--Meka input (`KMInput241`), named hypothesis.**
For every `T ⊆ [0,M]` in `ℤ` with `T` nonempty,
`|T|²·exp(-(C·(log(2M/|T|))¹²)) ≤ #{(a,b,z)∈T³ : a+b=2z}`.
`C` is the symbolic existential constant hidden in KM Thm 1.2's
`2^{-O(d¹²)}` (no numeric value in arXiv:2302.05537v6; Sub229). -/
def KMInput241 (C : ℝ) : Prop :=
  ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
    (T.card : ℝ) ^ 2
      * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
    ≤ Erdos787Analytic.Sub230KMHp1.midRepInt T

/-- `KMInput241 C` is definitionally Sub230's `KMInput230 C`
(same `M, T` formula, same `midRepInt`). -/
theorem kmInput241_iff_230 (C : ℝ) :
    KMInput241 C ↔ Erdos787Analytic.Sub230KMHp1.KMInput230 C :=
  Iff.rfl

/-! ## §2. Explicit threshold and budget -/

/-- **Explicit `kf`-threshold in `C`** (adapted from Sub229
`kf0_229`: coefficient `16000 = 13·1000 + 3000` for the log bound
`L ≤ 1000·log kf + 3000` of Sub230 `log_two_mul_div_le230`). -/
noncomputable def kf0_241 (C : ℝ) : ℕ :=
  ⌈((C * (16000 : ℝ) ^ 12 + 3) / 363) ^ 13⌉₊ ⊔ 2

set_option maxHeartbeats 1600000 in
/-- **Budget (proved)**: at `kf ≥ kf0_241 C`, the KM loss fits the hp1
budget: `C·L¹² + log 8 ≤ 363·kf` whenever
`0 ≤ L ≤ 1000·log kf + 3000`.  Argument verbatim from Sub229
`budget229` (`u = kf^(1/13) ≥ 1`, `log kf ≤ 13u`,
`L ≤ 16000·u`, `363·M·u¹² ≤ 363·kf`) with `15805 ↦ 16000`. -/
theorem budget241 {C L : ℝ} {kf : ℕ} (hC0 : 0 ≤ C)
    (hkf : kf0_241 C ≤ kf)
    (hLnn : (0 : ℝ) ≤ L)
    (hL : L ≤ 1000 * Real.log (kf : ℝ) + 3000) :
    C * L ^ 12 + Real.log 8 ≤ 363 * (kf : ℝ) := by
  set M : ℝ := (C * (16000 : ℝ) ^ 12 + 3) / 363 with hMdef
  have hkfceil : ⌈M ^ 13⌉₊ ≤ kf := le_trans (le_max_left _ _) hkf
  have hk2 : 2 ≤ kf := le_trans (le_max_right _ _) hkf
  have hkpos : (0 : ℝ) < (kf : ℝ) := by
    have h2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    linarith
  have hM13le : M ^ 13 ≤ (kf : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hkfceil)
  have hMnn : (0 : ℝ) ≤ M := by
    have h1 : (0 : ℝ) ≤ C * (16000 : ℝ) ^ 12 :=
      mul_nonneg hC0 (by positivity)
    rw [hMdef]
    apply div_nonneg _ (by norm_num)
    linarith
  set u : ℝ := (kf : ℝ) ^ ((1 : ℝ) / 13) with hudef
  have hu13 : u ^ 13 = (kf : ℝ) := by
    rw [hudef]
    simpa using Real.rpow_inv_natCast_pow (x := (kf : ℝ)) (n := 13) hkpos.le (by norm_num)
  have hupos : (0 : ℝ) < u := by
    rw [hudef]; exact Real.rpow_pos_of_pos hkpos _
  have hu_ge1 : (1 : ℝ) ≤ u := by
    by_contra hlt
    have hlt : u < 1 := lt_of_not_ge hlt
    have h1 : u ^ 13 < (1 : ℝ) ^ 13 := pow_lt_pow_left₀ hlt hupos.le (by norm_num)
    rw [hu13, one_pow] at h1
    have h2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    linarith
  have hlogkf_le : Real.log (kf : ℝ) ≤ 13 * u := by
    have hlogu : Real.log u = (1 / 13) * Real.log (kf : ℝ) := by
      rw [hudef, Real.log_rpow hkpos]
    have h1 := Real.log_le_sub_one_of_pos hupos
    linarith [h1, hupos.le]
  have hMle_u : M ≤ u := by
    by_contra hlt
    have hlt : u < M := lt_of_not_ge hlt
    have h1 : u ^ 13 < M ^ 13 := pow_lt_pow_left₀ hlt hupos.le (by norm_num)
    rw [hu13] at h1
    linarith [h1, hM13le]
  have hLle : L ≤ 16000 * u := by
    have h3000 : (3000 : ℝ) ≤ 3000 * u := by
      have h := mul_le_mul_of_nonneg_left hu_ge1 (show (0 : ℝ) ≤ 3000 by norm_num)
      linarith [h]
    linarith [hL, hlogkf_le, h3000]
  have hpowL : L ^ 12 ≤ (16000 : ℝ) ^ 12 * u ^ 12 := by
    calc L ^ 12 ≤ (16000 * u) ^ 12 :=
          pow_le_pow_left₀ hLnn hLle 12
      _ = (16000 : ℝ) ^ 12 * u ^ 12 := mul_pow _ _ _
  have hlog8le : Real.log (8 : ℝ) ≤ 3 := by
    have e : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have h := Real.log_two_lt_d9
    linarith [e.le, h]
  have hu12nn : (0 : ℝ) ≤ u ^ 12 := pow_nonneg hupos.le 12
  have hu12ge1 : (1 : ℝ) ≤ u ^ 12 := one_le_pow₀ hu_ge1
  have h363M : (363 : ℝ) * M = C * (16000 : ℝ) ^ 12 + 3 := by
    rw [hMdef]; field_simp
  have hkey : C * ((16000 : ℝ) ^ 12 * u ^ 12) + 3 * u ^ 12 ≤ 363 * (kf : ℝ) := by
    have heq : (C * (16000 : ℝ) ^ 12 + 3) * u ^ 12
        = C * ((16000 : ℝ) ^ 12 * u ^ 12) + 3 * u ^ 12 := by ring
    have hstep : (C * (16000 : ℝ) ^ 12 + 3) * u ^ 12 ≤ 363 * (kf : ℝ) := by
      have h1 : (363 * M) * u ^ 12 ≤ (363 * u) * u ^ 12 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMle_u (by norm_num)) hu12nn
      rw [h363M] at h1
      have h2 : (363 * u) * u ^ 12 = 363 * (kf : ℝ) := by
        rw [← hu13]; ring
      linarith [h1, h2.le]
    rwa [heq] at hstep
  have hCmul : C * L ^ 12 ≤ C * ((16000 : ℝ) ^ 12 * u ^ 12) :=
    mul_le_mul_of_nonneg_left hpowL hC0
  have h3le : (3 : ℝ) ≤ 3 * u ^ 12 := by
    have h := mul_le_mul_of_nonneg_left hu12ge1 (show (0 : ℝ) ≤ 3 by norm_num)
    linarith [h]
  linarith [hCmul, hlog8le, hkey, h3le]

/-! ## §3. Derived hp1 corollary from `KMInput241` -/

/-- Density in Sub230's `34·Mdbl⁴` form from the `544·Dd⁴` form
(`Mdbl = 2·Dd` by `rfl`, `34·(2·Dd)⁴ = 544·Dd⁴`). -/
theorem density544_to_34 {kf N : ℕ} [NeZero N] {T : Finset (ZMod N)}
    (h : 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (T.card : ℝ) / (N : ℝ)) :
    (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (T.card : ℝ) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
  have heq : (34 : ℝ) * (Sub69MdblBound.Mdbl kf) ^ 4
      = 544 * (Sub69MdblBound.Dd kf) ^ 4 := by
    rw [hMdblEq]; ring
  have h' := (le_div_iff₀ hNposR).mp h
  rw [heq]
  exact h'

/-- Converse: `544·Dd⁴` density form from Sub230's `34·Mdbl⁴` form. -/
theorem density34_to_544 {kf N : ℕ} [NeZero N] {T : Finset (ZMod N)}
    (h : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (T.card : ℝ)) :
    1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (T.card : ℝ) / (N : ℝ) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
  have heq : (34 : ℝ) * (Sub69MdblBound.Mdbl kf) ^ 4
      = 544 * (Sub69MdblBound.Dd kf) ^ 4 := by
    rw [hMdblEq]; ring
  have h' := (le_div_iff₀ hNposR).mpr h
  rw [heq] at h'
  exact h'

/-- **`hp1_km241`** (derived corollary, proved from `KMInput241 C`):
for `T ⊆ ZMod N` with density `α ≥ 1/(544·(Dd kf)⁴)` and
`kf ≥ kf0_241 C` (explicit in `C`),
`|T|²/(8·exp(363·kf)) ≤ midRepSum44 T`.
No `InitFirstOrWeak196` here; `KMInput241 C` is the only
supersaturation input. -/
theorem hp1_km241 {C : ℝ} (hC : 0 < C) (hKM : KMInput241 C)
    {kf N : ℕ} [NeZero N] {T : Finset (ZMod N)}
    (hTne : T.Nonempty) (hkf2 : 2 ≤ kf)
    (hdensity : 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ (T.card : ℝ) / (N : ℝ))
    (hkfbig : kf0_241 C ≤ kf) :
    (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 T := by
  classical
  have hdens34 : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (T.card : ℝ) := density544_to_34 hdensity
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 (S := T) hkf2 hdens34
  have hbudget := budget241 hC.le hkfbig hℓnn hℓle
  -- KM at the representatives, `M = N` (Sub230 §2 transfer).
  set R : Finset ℤ := T.image (fun z => ((z.val : ℤ))) with hRdef
  have hRcard : R.card = T.card :=
    Erdos787Analytic.Sub230KMHp1.card_reps230 T
  have hRpos : 0 < R.card := by
    rw [hRcard]; exact Finset.card_pos.mpr hTne
  have hKMapp := hKM N R (Erdos787Analytic.Sub230KMHp1.reps_subset_Icc230 T) hRpos
  rw [hRcard] at hKMapp
  have hKMle : (T.card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ Sub44Propagation.midRepSum44 T :=
    le_trans hKMapp (Erdos787Analytic.Sub230KMHp1.midRepInt_reps_le_midRepSum44 T)
  -- Exponential comparison from `C·L¹² + log 8 ≤ 363·kf`.
  have hexpC_le : Real.exp (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)
      ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have h1 : Real.exp (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)
        ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [hbudget, Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)])
    have h2 : (0 : ℝ) < Real.exp (363 * (kf : ℝ)) := Real.exp_pos _
    linarith [h1, h2]
  have hdiv : (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ (T.card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _) hexpC_le
  exact le_trans hdiv hKMle

/-- **`hp1_prod209_km241`**: `hp1_km241` at a produced tuple
(`T = X''.image f`, `ProducedTuple209`), `2 ≤ kf` recovered from
`ThresholdData` (Sub215, as in Sub230), density at `N` from Sub230
`density34_min230`.  Replaces `InitFirstOrWeak196` by
`KMInput241 C + kf ≥ kf0_241 C`. -/
theorem hp1_prod209_km241 {C : ℝ} (hC : 0 < C) (hKM : KMInput241 C)
    {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hkfbig : kf0_241 C ≤ kf)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hk2 : 2 ≤ kf := (Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hSne : (X''.image f).Nonempty := by
    have hpos : (0 : ℝ) < ((X''.image f).card : ℝ) := by
      have hk1 : 1 ≤ kf := by omega
      have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
        Sub69MdblBound.one_le_Mdbl hk1
      have hpos' : (0 : ℝ)
          < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
        mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)))
          (by exact_mod_cast NeZero.pos N)
      linarith [hpos', hdens34]
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hdensity : 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ((X''.image f).card : ℝ) / (N : ℝ) := density34_to_544 hdens34
  exact hp1_km241 hC hKM hSne hk2 hdensity hkfbig

/-! ## §4. Sub242 dependency bridge: KM unnecessary if `InitFirstOrWeak196` -/

/-- **Disjunction bridge (proved)**: hp1 at a produced tuple from
`(KMInput241 C ∧ kf ≥ kf0_241 C) ∨ InitFirstOrWeak196`.
Left: §3. Right: Sub209 `hP1prod209` (tree-proved modulo
`InitFirstOrWeak196`, Sub196 `hp1_prime169_from_first_or_weak196`).
Hence discharging `InitFirstOrWeak196` (Sub242 route) makes
`KMInput241` unnecessary for the hp1 interface `hp1_prod209`. -/
theorem hp1_prod209_of_km_or_init241 {C : ℝ} (hC : 0 < C)
    {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hroute : (KMInput241 C ∧ kf0_241 C ≤ kf)
      ∨ Erdos787Analytic.Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  rcases hroute with ⟨hKM, hkf⟩ | hFW
  · exact hp1_prod209_km241 hC hKM hkf hprod
  · exact Sub209Hp1Prod.hP1prod209 hFW hprod

/-- **Sub242 route suffices (proved, conditional on the named input)**:
if `InitFirstOrWeak196` holds (the Sub242 target), then hp1 at every
produced tuple holds with **no KM input at all**.  This is
`hp1_prod209_of_km_or_init241` with the right disjunct. -/
theorem hp1_prod209_of_init241
    {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hFW : Erdos787Analytic.Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) :=
  Sub209Hp1Prod.hP1prod209 hFW hprod

/-! ## §5. Genuine KM sub-lemma 1: Prop 4.1 weighted pigeonhole (§4.1) -/

/-- **KM Proposition 4.1(i) (weighted pigeonhole / first-moment method)**,
Finset form.  For nonnegative `g, h` on a finset `s` with
`∑ h > 0`, some `j ∈ s` has `g j ≤ η·h j` where
`η = (∑ g)/(∑ h)`.  Proof: otherwise `η·h j < g j` for all `j`,
and summing contradicts `η·∑h = ∑g`.  (KM p. §4.1; the degenerate
`η = 0` case is included: then all `g j = 0`.) -/
theorem weighted_pigeonhole241 {ι : Type*} (s : Finset ι) (g h : ι → ℝ)
    (_hg : ∀ i ∈ s, 0 ≤ g i) (_hh : ∀ i ∈ s, 0 ≤ h i)
    (hsum : 0 < ∑ i ∈ s, h i) :
    ∃ j ∈ s, g j ≤ ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) * h j := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsne : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he] at hsum
    simp at hsum
  set η : ℝ := (∑ i ∈ s, g i) / (∑ i ∈ s, h i) with hηdef
  have hηh : η * (∑ i ∈ s, h i) = ∑ i ∈ s, g i := by
    rw [hηdef]
    field_simp
  have hlt : ∑ i ∈ s, η * h i < ∑ i ∈ s, g i :=
    Finset.sum_lt_sum_of_nonempty hsne (fun j hj => hcon j hj)
  rw [← Finset.mul_sum] at hlt
  linarith [hlt, hηh.le]

/-- **KM Proposition 4.1(iii) (weighted pigeonhole with a size threshold)**,
Finset form.  If `∑_{i : H ≤ h i} h i ≥ τ·∑ h` then some `j` has
`H ≤ h j` and `g j ≤ (η/τ)·h j` (for `τ > 0`; if `τ ≤ 0` the
conclusion is vacuous only when the restricted sum is positive --
here we assume `0 < τ` and `∑_{restricted} h > 0` from the bound).
Proof: apply (i) to the restricted finset; its ratio is
`≤ η/τ` since `∑_{restr} g ≤ ∑ g` and `∑_{restr} h ≥ τ·∑ h`. -/
theorem weighted_pigeonhole_ge241 {ι : Type*} (s : Finset ι) (g h : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 ≤ h i)
    (hsum : 0 < ∑ i ∈ s, h i) {H τ : ℝ} (hτ : 0 < τ)
    (hlarge : τ * (∑ i ∈ s, h i) ≤ ∑ i ∈ s.filter (fun i => H ≤ h i), h i) :
    ∃ j ∈ s, H ≤ h j
      ∧ g j ≤ (((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / τ) * h j := by
  classical
  set s' := s.filter (fun i => H ≤ h i) with hs'def
  have hsum' : 0 < ∑ i ∈ s', h i := lt_of_lt_of_le (mul_pos hτ hsum) hlarge
  have hg' : ∀ i ∈ s', 0 ≤ g i := fun i hi => hg i (Finset.mem_filter.mp hi).1
  have hh' : ∀ i ∈ s', 0 ≤ h i := fun i hi => hh i (Finset.mem_filter.mp hi).1
  obtain ⟨j, hj', hjle⟩ := weighted_pigeonhole241 s' g h hg' hh' hsum'
  have hjs : j ∈ s := (Finset.mem_filter.mp hj').1
  have hjH : H ≤ h j := (Finset.mem_filter.mp hj').2
  refine ⟨j, hjs, hjH, ?_⟩
  -- Ratio comparison: (∑_{s'} g)/(∑_{s'} h) ≤ η/τ.
  have hgle : (∑ i ∈ s', g i) ≤ ∑ i ∈ s, g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => hg i hi)
  have hratio : (∑ i ∈ s', g i) / (∑ i ∈ s', h i)
      ≤ ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / τ := by
    have h1 : (∑ i ∈ s', g i) / (∑ i ∈ s', h i)
        ≤ (∑ i ∈ s, g i) / (∑ i ∈ s', h i) := by
      rw [div_le_div_iff₀ hsum' hsum']
      exact mul_le_mul_of_nonneg_right hgle hsum'.le
    have h2 : (∑ i ∈ s, g i) / (∑ i ∈ s', h i)
        ≤ (∑ i ∈ s, g i) / (τ * (∑ i ∈ s, h i)) :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg hg) (mul_pos hτ hsum) hlarge
    have heq : (∑ i ∈ s, g i) / (τ * (∑ i ∈ s, h i))
        = ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / τ := by
      rw [div_div, mul_comm τ]
    exact le_trans h1 (le_trans h2 (le_of_eq heq))
  exact le_trans hjle (mul_le_mul_of_nonneg_right hratio (hh j hjs))

/-! ## §6. Genuine KM sub-lemma 2: Chang bound in KM shape (spectral step) -/

/-- **Chang bound in KM shape (KM Lemma C.4 analogue, dissociated form)**.
For nonempty `A ⊆ ZMod p` (`p` prime), there is a dissociated set
`Δ` of characters, each in the `1/2`-large spectrum of `A`, spanning
the whole `1/2`-large spectrum, with
`|Δ| ≤ 8·log(2/α)`, `α = |A|/p`.  This is tree Bernstein--Chang
(`exists_dissociated_span_largeSpectrum_card_le` +
`card_mul_sq_le_two_mul_log_of_dissociated`):
`|Δ|·(1/2)² ≤ 2·log(p/|A|)`, converted by `p/|A| ≤ 2/α`.
KM's Lemma C.4 counts *linearly independent* subsets of the large
spectrum in `𝔽_q^n` (`|L| ≤ 4d/ε²`); the tree version bounds
*dissociated* subsets in any finite abelian group, which is the
form used by Sanders' invariance lemma (KM Lemma C.3) and by the
tree `init160` (`|Γ₀| ≤ 8ℓ`). -/
theorem chang_km241 {p : ℕ} [Fact p.Prime] [NeZero p] {A : Finset (ZMod p)}
    (hA : A.Nonempty) :
    ∃ Δ : Finset (AddChar (ZMod p) ℂ),
      DissociatedSet Δ ∧
      (∀ γ ∈ Δ, (1 / 2 : ℝ)
        ≤ ‖fourierCoeff (densityOfSubset A) γ‖) ∧
      (∀ χ : AddChar (ZMod p) ℂ,
        (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset A) χ‖ →
        χ ∈ AddSubgroup.closure (↑Δ : Set (AddChar (ZMod p) ℂ))) ∧
      (Δ.card : ℝ)
        ≤ 8 * Real.log (2 / ((A.card : ℝ) / (p : ℝ))) := by
  classical
  obtain ⟨Δ, hΔsub, hΔdis, hspan, hcard⟩ :=
    exists_dissociated_span_largeSpectrum_card_le (A := A) hA
      (η := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨Δ, hΔdis, ?_, ?_, ?_⟩
  · intro γ hγ
    exact (Finset.mem_filter.mp (hΔsub hγ)).2
  · intro χ hχ
    exact hspan χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩)
  · have hpposR : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Fact.out : p.Prime).pos
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hA
    have hcard' : (Δ.card : ℝ) * (1 / 2 : ℝ) ^ 2
        ≤ 2 * Real.log ((Fintype.card (ZMod p) : ℝ) / (A.card : ℝ)) := hcard
    rw [ZMod.card p] at hcard'
    have hlogle : Real.log ((p : ℝ) / (A.card : ℝ))
        ≤ Real.log (2 / ((A.card : ℝ) / (p : ℝ))) := by
      refine Real.log_le_log (div_pos hpposR hAposR) ?_
      have heq : 2 / ((A.card : ℝ) / (p : ℝ)) = 2 * ((p : ℝ) / (A.card : ℝ)) := by
        field_simp
      rw [heq]
      have hnn : (0 : ℝ) ≤ (p : ℝ) / (A.card : ℝ) := div_nonneg hpposR.le hAposR.le
      linarith [hnn]
    have hq : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [hq] at hcard'
    linarith [hcard', hlogle]

/-! ## §7. Genuine KM sub-lemma 3 (attempt): `k = 2` sifting counting identities

KM Lemma 4.2 (counting form) sifts with
`A'(s) = A ∩ (A+s₁) ∩ … ∩ (A+s_{k-1})`, `s ∈ G^{k-1}`.
For `k = 2` there is a single shift `s`, and the two counting
identities behind the proof are

* `∑_s |A'(s)| = |A|²` (the `f ≡ 1` first-moment identity), and
* `∑_s |A'(s)|² = ∑_x R_A⁻(x)²` (KM Remark 4.3:
  `R_A⁻(x)^k = ∑_s R_{A'(s)}⁻(x)`, summed over `x`).

Both are proved below over a general finite abelian group, in
counting (ℕ) form, together with the weighted identity
`∑_s ∑_{a,b∈A'(s)} f(a-b) = ∑_x R⁻(x)²·f(x)`
(`sum_sift_weighted241`, §7 below).  Combined with §5 Prop 4.1(iii)
and the median bound `∑_{|A'(s)|≤M} |A'(s)|² ≤ M·|A|²` they give the
`k = 2` sifting selection (median form): some `s` has
`|A'(s)| ≥ (1/2)·(∑_x R⁻(x)²)/|A|²` and
`∑_{a,b∈A'(s)} f(a-b) / |A'(s)|² ≤ 2·(∑_x R⁻(x)²f(x))/(∑_x R⁻(x)²)`
for arbitrary `f ≥ 0` -- the median combination itself is *not*
formalized here (see report §3). -/

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- KM sifted set for `k = 2`: `A'(s) = A ∩ (A+s)`, written as a filter. -/
def siftSet241 (A : Finset G) (s : G) : Finset G :=
  A.filter (fun a => a - s ∈ A)

/-- Difference representation count `R_A⁻(x) = #{(a,b) ∈ A² : a - b = x}`. -/
def rMinus241 (A : Finset G) (x : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 - p.2 = x)).card

/-- `a ∈ A'(s) ↔ a ∈ A ∧ a - s ∈ A`. -/
theorem mem_siftSet241 {A : Finset G} {s a : G} :
    a ∈ siftSet241 A s ↔ a ∈ A ∧ a - s ∈ A := by
  simp [siftSet241]

/-- **KM sifting identity I (`f ≡ 1`)**: `∑_s |A'(s)| = |A|²`.
Proof: swap sums; for fixed `a`, `#{s : a - s ∈ A} = |A|` via `s ↦ a - s`. -/
theorem sum_card_siftSet241 (A : Finset G) :
    (∑ s : G, (siftSet241 A s).card) = A.card ^ 2 := by
  classical
  have h1 : ∀ s : G, (siftSet241 A s).card
      = ∑ a ∈ A, (if a - s ∈ A then 1 else 0) := by
    intro s
    rw [siftSet241, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
  have h2 : ∀ a ∈ A, (∑ s : G, (if a - s ∈ A then (1 : ℕ) else 0)) = A.card := by
    intro a _ha
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun s _ => a - s)
    · intro s hs
      exact (Finset.mem_filter.mp hs).2
    · intro s _ t _ hst
      have h := congrArg (fun y => a - y) hst
      simpa using h
    · intro b hb
      exact ⟨a - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
        by simp⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, pow_two]

/-- **KM sifting count**: for fixed `a b`, `#{s : a,b ∈ A'(s)} = R_A⁻(a-b)`
(bijection `s ↦ (a-s, b-s)`).  This is the inner count in both
sifting identities. -/
theorem count_sift241 (A : Finset G) (a b : G) :
    (∑ s : G, (if a - s ∈ A ∧ b - s ∈ A then (1 : ℕ) else 0))
      = rMinus241 A (a - b) := by
  classical
  rw [← Finset.card_filter]
  show (Finset.univ.filter (fun s => a - s ∈ A ∧ b - s ∈ A)).card
    = rMinus241 A (a - b)
  rw [rMinus241]
  apply Finset.card_bij (fun s _ => (a - s, b - s))
  · intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hs'.1, hs'.2⟩, ?_⟩
    have : (a - s) - (b - s) = a - b := by abel
    exact this
  · intro s _ t _ hst
    have h1 := congrArg Prod.fst hst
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

/-- **KM sifting identity II (`k = 2`, `f ≡ 1`)**:
`∑_s |A'(s)|² = ∑_x R_A⁻(x)²`.
Proof: `|A'(s)|² = #{(a,b) : a,b ∈ A'(s)}`; swapping sums, for fixed
`(a,b)` the number of valid `s` is `R_A⁻(a-b)` (bijection
`s ↦ (a-s, b-s)`), and grouping pairs by `x = a-b` gives `R_A⁻(x)²`. -/
theorem sum_sq_siftSet241 (A : Finset G) :
    (∑ s : G, (siftSet241 A s).card ^ 2)
      = ∑ x : G, (rMinus241 A x) ^ 2 := by
  classical
  -- Step 1: |A'(s)|^2 = ∑_{a,b ∈ A} [a-s ∈ A ∧ b-s ∈ A]
  have hsq : ∀ s : G, (siftSet241 A s).card ^ 2
      = ∑ a ∈ A, ∑ b ∈ A, (if a - s ∈ A ∧ b - s ∈ A then (1 : ℕ) else 0) := by
    intro s
    have h1s : (siftSet241 A s).card
        = ∑ a ∈ A, (if a - s ∈ A then (1 : ℕ) else 0) := by
      rw [siftSet241, Finset.card_filter]
    rw [pow_two, h1s, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a - s ∈ A <;> by_cases hb : b - s ∈ A <;> simp [ha, hb]
  -- Step 2: swap to a sum over a,b; inner s-count is R_A⁻(a-b).
  have hcount : ∀ a b : G,
      (∑ s : G, (if a - s ∈ A ∧ b - s ∈ A then (1 : ℕ) else 0))
        = rMinus241 A (a - b) := by
    intro a b
    rw [← Finset.card_filter]
    show (Finset.univ.filter (fun s => a - s ∈ A ∧ b - s ∈ A)).card
      = rMinus241 A (a - b)
    rw [rMinus241]
    apply Finset.card_bij (fun s _ => (a - s, b - s))
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hs'.1, hs'.2⟩, ?_⟩
      have : (a - s) - (b - s) = a - b := by abel
      exact this
    · intro s _ t _ hst
      have h1 := congrArg Prod.fst hst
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
  calc (∑ s : G, (siftSet241 A s).card ^ 2)
      = ∑ a ∈ A, ∑ b ∈ A, rMinus241 A (a - b) := by
        rw [Finset.sum_congr rfl (fun s _ => hsq s)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => hcount a b
    _ = ∑ x : G, (rMinus241 A x) ^ 2 := by
        -- Group pairs (a,b) ∈ A×A by x = a-b: each fibre has R(x) pairs.
        rw [← Finset.sum_product']
        calc (∑ p ∈ A ×ˢ A, rMinus241 A (p.1 - p.2))
            = ∑ x : G, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = x),
                rMinus241 A (p.1 - p.2) :=
              (Finset.sum_fiberwise_of_maps_to
                (g := fun p : G × G => p.1 - p.2)
                (s := A ×ˢ A) (t := Finset.univ)
                (fun p _ => Finset.mem_univ _)
                (fun p => rMinus241 A (p.1 - p.2))).symm
          _ = ∑ x : G, (rMinus241 A x) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hconst : ∀ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = x),
                  rMinus241 A (p.1 - p.2) = rMinus241 A x := by
                intro p hp
                rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, pow_two]
              have hfib : ((A ×ˢ A).filter (fun p => p.1 - p.2 = x)).card
                  = rMinus241 A x := rfl
              rw [hfib]

/-- **KM sifting identity, weighted (`k = 2`, general `f`)**:
`∑_s ∑_{a,b ∈ A'(s)} f(a-b) = ∑_x R_A⁻(x)²·f(x)`.
This is KM Remark 4.3 for `k = 2`
(`R_A⁻(x)^k = ∑_s R_{A'(s)}⁻(x)`, multiplied by `f(x)` and summed).
Proof: expand `A'(s)` as a filter, swap sums, inner `s`-count is
`count_sift241`, then group pairs by `x = a-b`. -/
theorem sum_sift_weighted241 (A : Finset G) (f : G → ℝ) :
    (∑ s : G, ∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
      = ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x := by
  classical
  have hsqf : ∀ s : G,
      (∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
        = ∑ a ∈ A, ∑ b ∈ A,
            (if a - s ∈ A ∧ b - s ∈ A then f (a - b) else 0) := by
    intro s
    simp only [siftSet241, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a - s ∈ A
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b - s ∈ A <;> simp [ha, hb]
    · simp [ha]
  calc (∑ s : G, ∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
      = ∑ a ∈ A, ∑ b ∈ A, ((rMinus241 A (a - b) : ℝ)) * f (a - b) := by
        rw [Finset.sum_congr rfl (fun s _ => hsqf s), Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hterm : ∀ s : G,
            (if a - s ∈ A ∧ b - s ∈ A then f (a - b) else (0 : ℝ))
              = (if a - s ∈ A ∧ b - s ∈ A then (1 : ℝ) else 0) * f (a - b) := by
          intro s
          by_cases hs : a - s ∈ A ∧ b - s ∈ A <;> simp [hs]
        rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.sum_mul]
        have hc := count_sift241 A a b
        have hcR : ((∑ s : G, (if a - s ∈ A ∧ b - s ∈ A then (1 : ℕ) else 0) : ℕ) : ℝ)
            = (rMinus241 A (a - b) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_sum] at hcR
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcR
        rw [hcR]
    _ = ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x := by
        rw [← Finset.sum_product']
        calc (∑ p ∈ A ×ˢ A, ((rMinus241 A (p.1 - p.2) : ℝ)) * f (p.1 - p.2))
            = ∑ x : G, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = x),
                ((rMinus241 A (p.1 - p.2) : ℝ)) * f (p.1 - p.2) :=
              (Finset.sum_fiberwise_of_maps_to
                (g := fun p : G × G => p.1 - p.2)
                (s := A ×ˢ A) (t := Finset.univ)
                (fun p _ => Finset.mem_univ _)
                (fun p => ((rMinus241 A (p.1 - p.2) : ℝ)) * f (p.1 - p.2))).symm
          _ = ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hconst : ∀ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = x),
                  ((rMinus241 A (p.1 - p.2) : ℝ)) * f (p.1 - p.2)
                    = ((rMinus241 A x : ℝ)) * f x := by
                intro p hp
                rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              have hfib : ((A ×ˢ A).filter (fun p => p.1 - p.2 = x)).card
                  = rMinus241 A x := rfl
              rw [hfib]
              ring

end Erdos787Analytic.Sub241KMFormal

#print axioms Erdos787Analytic.Sub241KMFormal.kmInput241_iff_230
#print axioms Erdos787Analytic.Sub241KMFormal.budget241
#print axioms Erdos787Analytic.Sub241KMFormal.hp1_km241
#print axioms Erdos787Analytic.Sub241KMFormal.hp1_prod209_km241
#print axioms Erdos787Analytic.Sub241KMFormal.hp1_prod209_of_km_or_init241
#print axioms Erdos787Analytic.Sub241KMFormal.hp1_prod209_of_init241
#print axioms Erdos787Analytic.Sub241KMFormal.weighted_pigeonhole241
#print axioms Erdos787Analytic.Sub241KMFormal.weighted_pigeonhole_ge241
#print axioms Erdos787Analytic.Sub241KMFormal.chang_km241
#print axioms Erdos787Analytic.Sub241KMFormal.sum_card_siftSet241
#print axioms Erdos787Analytic.Sub241KMFormal.sum_sq_siftSet241
#print axioms Erdos787Analytic.Sub241KMFormal.count_sift241
#print axioms Erdos787Analytic.Sub241KMFormal.sum_sift_weighted241
