import Erdos787Analytic.Sub212HrepDown
import Erdos787Analytic.Sub214OffDiag
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub205Gdef
import Erdos787Analytic.Sub206RationalProj
import Erdos787Analytic.Sub200Close

/-!
# Sub233: assembly skeleton for the arbitrary-host bound (conditional)

Scratch only: `C:\Temp\opencode\sub233_assembly.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`; verify with
`lake env lean C:\Temp\opencode\sub233_assembly.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`. No `sorry`/`native_decide`.

## Remaining hypotheses (flagged; everything else is proved here)

1. `hKM : KMInput233 C230` with `0 < C230`: Kelley--Meka
   (arXiv:2302.05537 Thm 1.2) specialised to `T ⊆ [0,M] ⊆ ℤ`, copied
   verbatim from Sub230's `KMInput230` (sub230_kmhp1.lean:80-84; the
   Sub230 file on disk currently contains the definition and the
   integer-to-modular transfer, but not yet its `hp1_prod209_km`
   theorem, so the hp1 proof below is written out from the copied
   transfer). `C230` is symbolic.
2. `hFibre : WeightedFibreBound233`: at every produced tuple
   (the `CountingInputProd212` antecedents verbatim), the level bound
   `2·τ(r+1)·#good_r ≤ Σ_{y∈good_r} pairEnergy38(S,r,y)/|extSet38(S,r,y)|`
   for `S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`, at
   levels `1 ≤ r < kf` — verbatim Sub231's `AvgPairWeak231`
   (sub231_weakfibre.lean:127-133, landed during this session; the
   `AvgPair214` level shape of Sub214:547-553 restricted to the levels
   actually consumed). Level `r = 0` is free
   (`Sub214OffDiag.avgPair_level_zero214`, `Odd N` at produced tuples)
   and is supplied in `nearAmbient233`. Note the direction:
   `AvgPair214` (pair version) is *weaker* than `AvgRep212`
   (`midRep ≤ pair`), and is consumed directly through Sub214's
   `sum_goodExtensions_ge_of_avgPair_level214`, bypassing `AvgRep212`.
   Sub231 proves this weak form only modulo its own `KMInput231` /
   clique-mass inputs (its KM shape differs from Sub230's; harmonising
   the two KM inputs is flagged there, sub231:312).

Everything else — `hp1` at produced tuples modulo (1) and an eventual
budget, `nearAmbient233`, the positive-host bound, the `ℝ→ℤ` sign
transfer, and both minimiser conclusions — is proved.

## Density-floor reconciliation (checked verbatim)

* Sub209 (`Sub209Hp1Prod.lean:747-748`): at its internal prime modulus
  `P`, `1/(34·(Mdbl kf)^4) ≤ |T|/P` for the halved diffset subset `T`.
  Since `Mdbl kf = 2·Dd kf` (`rfl`), this floor is
  `1/(544·(Dd kf)^4)`; it is a statement about the prime modulus `P`,
  inside Sub209's proof only.
* Sub215 (`Sub215FourierPair.lean:990-991`,
  `density_of_produced215`): at the produced modulus `N`,
  `(1/(17·(Dd kf)^4))·N ≤ |S|`, i.e. `α_N = |S|/N ≥ 1/(17·(Dd kf)^4)`.
* The KM application below is at the direct modulus `N`
  (representatives in `[0,N]`, `M = N`), so it uses the Sub215 floor:
  `2/α_N ≤ 34·(Dd kf)^4`, hence
  `log(2/α_N) ≤ log 34 + 4·log(Dd kf) ≤ 1000·log kf + 3000`
  (via `log Dd ≤ log Mdbl ≤ 250·log kf + 700`,
  `Sub166AssemblyScale.log_Mdbl_le_166`). Either floor gives
  `log(2/α) = O(log kf)`; the budget used is
  `C230·(1000·log kf + 3000)^12 + 3 ≤ 363·kf`, proved eventually in
  `exists_kf0_km233` from `Real.tendsto_pow_log_div_mul_add_atTop`.
  (Sub230 header §"What is proved" records the same correction:
  the usable coefficient is `1000·log kf + 3000`, not `250·log kf`.)

## Constant chain

`nearAmbient233` at `c = 1/800` + `sub3_scaled_lower_bound_of_at_floor`
(Sub188's `final_interval_bound188` conclusion step) gives, for every
*positive* integer host `B`,
`(1/3200)·f(|B|) ≤ hostMaxOfHost200 B`, `f(t) = (log t)^{14/13}(log log t)^{-22/13}`.
An arbitrary real host `A` is reduced by Sub206
(`exists_int_host_transfer_uncond206`) to a positive integer host `B`
with `(n-1)/2 ≤ |B| ≤ n` and `hostMaxInt B ≤ hostMaxReal A`; and
`f(|B|) ≥ (1/4)·f(n)` for large `n` (`f_ratio233`: `log|B| ≥ (log n)/2`,
`log log|B| ≤ log log n`), so `(1/12800)·f(n) ≤ hostMaxReal A`, weakened
to the requested `(1/204800)·f(n)`. (This single-scale route gives
`1/3200` directly, stronger than the `1/51200`-scaled-transfer route of
Sub188/Sub195 whose final constant is also `1/204800`.) Integer hosts
go through their cast to `ℝ` (`hostMaxGen_image_eq`); the two
host-maximum bridges (`Sub206.hostMaxReal = Sub205.hostMaxReal`,
`Sub206.hostMaxInt = Sub200.hostMaxOfHost200`) are `rfl`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub233Assembly

set_option maxRecDepth 8192

/-! ## §1. KM input and integer-to-modular transfer (copied from Sub230) -/

/-- **Integer midpoint triple count** (Sub230 `midRepInt`, copied). -/
def midRepInt233 (T : Finset ℤ) : ℝ :=
  (((T ×ˢ T ×ˢ T).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card : ℝ)

/-- **Kelley--Meka input (`KMInput233`).** Verbatim Sub230 `KMInput230`
(sub230_kmhp1.lean:80-84): for every `T ⊆ [0,M]` in `ℤ` with `T`
nonempty, `|T|²·exp(-(C230·(log(2M/|T|))¹²)) ≤ #{a+b=2z}`. -/
def KMInput233 (C230 : ℝ) : Prop :=
  ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
    (T.card : ℝ) ^ 2
      * Real.exp (-(C230 * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
    ≤ midRepInt233 T

theorem midRepInt233_eq_sum (T : Finset ℤ) :
    midRepInt233 T
      = ∑ z ∈ T, (((T ×ˢ T).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
  classical
  unfold midRepInt233
  rw [← Nat.cast_sum]
  congr 1
  have hfiber : ∀ z ∈ T,
      (((T ×ˢ T ×ˢ T).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).filter
        (fun t => t.2.2 = z)).card
      = ((T ×ˢ T).filter (fun p => p.1 + p.2 = z + z)).card := by
    intro z _hz
    apply Finset.card_bij (fun t _ => (t.1, t.2.1))
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_filter] at ht
      rw [Finset.mem_filter] at ⊢
      obtain ⟨⟨htmem, htsum⟩, hz2⟩ := ht
      rw [Finset.mem_product, Finset.mem_product] at htmem
      rw [Finset.mem_product] at ⊢
      exact ⟨⟨htmem.1, htmem.2.1⟩, by rw [htsum, hz2]⟩
    · intro t ht u hu htu
      rw [Finset.mem_filter, Finset.mem_filter] at ht
      rw [Finset.mem_filter, Finset.mem_filter] at hu
      obtain ⟨⟨htmem, -⟩, htz⟩ := ht
      obtain ⟨⟨humem, -⟩, huz⟩ := hu
      rw [Finset.mem_product] at htmem humem
      simp only [Prod.mk.injEq] at htu
      exact Prod.ext htu.1 (Prod.ext htu.2 (htz.trans huz.symm))
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpmem, hpsum⟩ := hp
      rw [Finset.mem_product] at hpmem
      refine ⟨(p.1, p.2, z), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product]
      exact ⟨⟨⟨hpmem.1, hpmem.2, _hz⟩, hpsum⟩, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise (s :=
    (T ×ˢ T ×ˢ T).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)) (t := T)
    (f := fun t => t.2.2) ?_]
  · exact Finset.sum_congr rfl hfiber
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    have h2 := (Finset.mem_product.mp ht.1).2
    exact (Finset.mem_product.mp h2).2

theorem val_intCast_injective233 {N : ℕ} [NeZero N] :
    Function.Injective (fun z : ZMod N => ((z.val : ℤ))) := by
  intro x y h
  apply ZMod.val_injective N
  have h' : ((x.val : ℤ)) = ((y.val : ℤ)) := h
  exact_mod_cast h'

theorem card_reps233 {N : ℕ} [NeZero N] (T0 : Finset (ZMod N)) :
    (T0.image (fun z => ((z.val : ℤ)))).card = T0.card :=
  Finset.card_image_of_injective _ val_intCast_injective233

theorem reps_subset_Icc233 {N : ℕ} [NeZero N] (T0 : Finset (ZMod N)) :
    T0.image (fun z => ((z.val : ℤ))) ⊆ Finset.Icc (0 : ℤ) (N : ℤ) := by
  intro w hw
  obtain ⟨z, _hz, rfl⟩ := Finset.mem_image.mp hw
  rw [Finset.mem_Icc]
  have hlt : z.val < N := ZMod.val_lt z
  constructor
  · exact Int.natCast_nonneg _
  · exact_mod_cast hlt.le

/-- **Transfer** (Sub230 `midRepInt_reps_le_midRepSum44`, copied):
integer midpoint triples of the representatives inject into modular
midpoint triples. -/
theorem midRepInt233_reps_le_midRepSum44 {N : ℕ} [NeZero N] (T0 : Finset (ZMod N)) :
    midRepInt233 (T0.image (fun z => ((z.val : ℤ))))
      ≤ Sub44Propagation.midRepSum44 T0 := by
  classical
  set R : Finset ℤ := T0.image (fun z => ((z.val : ℤ))) with hRdef
  have hcast_mem : ∀ a ∈ R, ((a : ZMod N)) ∈ T0 := by
    intro a ha
    obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp ha
    have heq : ((a : ZMod N)) = x := by
      rw [← hax]
      push_cast
      exact ZMod.natCast_zmod_val x
    rw [heq]
    exact hx
  have hcast_inj : ∀ a ∈ R, ∀ b ∈ R, ((a : ZMod N)) = ((b : ZMod N)) → a = b := by
    intro a ha b hb hab
    obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, hby⟩ := Finset.mem_image.mp hb
    have hxy : x = y := by
      have h1 : ((a : ZMod N)) = x := by
        rw [← hax]; push_cast; exact ZMod.natCast_zmod_val x
      have h2 : ((b : ZMod N)) = y := by
        rw [← hby]; push_cast; exact ZMod.natCast_zmod_val y
      rw [h1, h2] at hab
      exact hab
    rw [← hax, ← hby, hxy]
  rw [midRepInt233_eq_sum R]
  unfold Sub44Propagation.midRepSum44
  have hsum : (∑ w ∈ R, (((R ×ˢ R).filter (fun p => p.1 + p.2 = w + w)).card : ℝ))
      = ∑ z ∈ T0, (((R ×ˢ R).filter
          (fun p => p.1 + p.2 = ((z.val : ℤ)) + ((z.val : ℤ)))).card : ℝ) := by
    rw [hRdef, Finset.sum_image]
    intro x _ y _ hxy
    exact val_intCast_injective233 hxy
  rw [hsum]
  apply Finset.sum_le_sum
  intro z hz
  have hcardle : ((R ×ˢ R).filter
        (fun p => p.1 + p.2 = ((z.val : ℤ)) + ((z.val : ℤ)))).card
      ≤ ((T0 ×ˢ T0).filter (fun p => p.1 + p.2 = z + z)).card := by
    apply Finset.card_le_card_of_injOn
      (f := fun p : ℤ × ℤ => (((p.1 : ZMod N)), ((p.2 : ZMod N))))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hpmem, hpsum⟩ := hp
      rw [Finset.mem_product] at hpmem
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hcast_mem p.1 hpmem.1, hcast_mem p.2 hpmem.2⟩, ?_⟩
      have hcastz : ((z.val : ZMod N)) = z :=
        ZMod.natCast_zmod_val z
      have h := congrArg (fun w : ℤ => ((w : ZMod N))) hpsum
      push_cast at h
      rwa [hcastz] at h
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      simp only [Prod.mk.injEq] at hpq
      have h1 : p.1 = q.1 := hcast_inj p.1 hp.1.1 q.1 hq.1.1 hpq.1
      have h2 : p.2 = q.2 := hcast_inj p.2 hp.1.2 q.2 hq.1.2 hpq.2
      exact Prod.ext h1 h2
  exact_mod_cast hcardle

/-! ## §2. `hp1` at produced tuples via KM, and the eventual budget -/

/-- **`hp1_prod209_km233`**: the `hp1_prod209` conclusion at a produced
tuple (`ProducedTuple209`, verbatim), from `KMInput233 C230` and the
budget `C230·(1000·log kf + 3000)^12 + 3 ≤ 363·kf`. No
`InitFirstOrWeak196`. Density is Sub215's at the direct modulus `N`
(`α_N ≥ 1/(17·(Dd kf)^4)`); see header. -/
theorem hp1_prod209_km233 {C230 : ℝ} {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hC : 0 < C230) (hKM : KMInput233 C230) (hk2 : 2 ≤ kf)
    (hbudget : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  classical
  set S : Finset (ZMod N) := X''.image f with hSdef
  have hk1 : 1 ≤ kf := by omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  -- Sub215 density at `N`: `(1/(17·Dd⁴))·N ≤ |S|`.
  have hdens : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ) := Sub215FourierPair.density_of_produced215 hprod
  have h17pos : (0 : ℝ) < 17 * (Sub69MdblBound.Dd kf) ^ 4 := by positivity
  have hSposR : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (one_div_pos.mpr h17pos) hNposR) hdens
  have hScard_le_N : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  -- `2N/|S| ≤ 34·Dd⁴`.
  have hNle : (N : ℝ) ≤ (S.card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
    have hdens' : (N : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (S.card : ℝ) := by
      rwa [one_div, inv_mul_eq_div] at hdens
    exact (div_le_iff₀ h17pos).mp hdens'
  have hαbound : 2 * (N : ℝ) / (S.card : ℝ)
      ≤ 34 * (Sub69MdblBound.Dd kf) ^ 4 := by
    rw [div_le_iff₀ hSposR]
    have h2 := mul_le_mul_of_nonneg_left hNle (show (0 : ℝ) ≤ 2 by norm_num)
    linarith [h2]
  -- `log(2/α_N) ≤ 1000·log kf + 3000`.
  have hDd_le_Mdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
    have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [heq]
    linarith [hDdpos.le]
  have hlogDd : Real.log (Sub69MdblBound.Dd kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    le_trans (Real.log_le_log hDdpos hDd_le_Mdbl)
      (Sub166AssemblyScale.log_Mdbl_le_166 kf hk2)
  have hlogα_le : Real.log (2 * (N : ℝ) / (S.card : ℝ))
      ≤ 1000 * Real.log (kf : ℝ) + 3000 := by
    have hstep1 : Real.log (2 * (N : ℝ) / (S.card : ℝ))
        ≤ Real.log (34 * (Sub69MdblBound.Dd kf) ^ 4) :=
      Real.log_le_log (by positivity) hαbound
    have hstep2 : Real.log (34 * (Sub69MdblBound.Dd kf) ^ 4)
        = Real.log 34 + 4 * Real.log (Sub69MdblBound.Dd kf) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'), Real.log_pow]
      push_cast
      ring
    have hlog34 : Real.log 34 ≤ 33 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 34 by norm_num)
      linarith
    linarith [hstep1, hstep2.le, hlogDd, hlog34]
  have hlogα_nn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hSposR]
    linarith [hScard_le_N, hNposR.le]
  -- KM at the representatives, `M = N`.
  set T : Finset ℤ := S.image (fun z => ((z.val : ℤ))) with hTdef
  have hTcard : T.card = S.card := card_reps233 S
  have hTpos : 0 < T.card := by
    rw [hTcard]
    exact_mod_cast hSposR
  have hKMapp := hKM N T (reps_subset_Icc233 S) hTpos
  rw [hTcard] at hKMapp
  have htrans : midRepInt233 T ≤ Sub44Propagation.midRepSum44 S :=
    midRepInt233_reps_le_midRepSum44 S
  -- Exponent budget.
  have hpowle : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12
      ≤ (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
    pow_le_pow_left₀ hlogα_nn hlogα_le 12
  have hCpow : C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12
      ≤ 363 * (kf : ℝ) - 3 :=
    le_trans (mul_le_mul_of_nonneg_left hpowle hC.le) (by linarith [hbudget])
  have hexp_ge : Real.exp (-(363 * (kf : ℝ) - 3))
      ≤ Real.exp (-(C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) :=
    Real.exp_le_exp.mpr (neg_le_neg hCpow)
  have hfactor : (1 : ℝ) / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Real.exp (-(C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    refine le_trans ?_ hexp_ge
    have heq : Real.exp (-(363 * (kf : ℝ) - 3))
        = Real.exp 3 / Real.exp (363 * (kf : ℝ)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [heq, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    have hE3 : (4 : ℝ) ≤ Real.exp 3 := by
      have h := Real.add_one_le_exp (3 : ℝ)
      linarith
    nlinarith [Real.exp_pos (363 * (kf : ℝ)), hE3]
  calc ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      = (S.card : ℝ) ^ 2 * ((1 : ℝ) / (8 * Real.exp (363 * (kf : ℝ)))) := by
        rw [div_eq_mul_one_div]
    _ ≤ (S.card : ℝ) ^ 2
          * Real.exp (-(C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) :=
        mul_le_mul_of_nonneg_left hfactor (pow_nonneg (Nat.cast_nonneg _) 2)
    _ ≤ midRepInt233 T := hKMapp
    _ ≤ Sub44Propagation.midRepSum44 S := htrans

/-- **Eventual KM budget.** For every `C230 > 0` there is `kf0` such
that for all `kf ≥ kf0`,
`C230·(1000·log kf + 3000)^12 + 3 ≤ 363·kf`. Proof:
`(log x)^12/x → 0` (`Real.tendsto_pow_log_div_mul_add_atTop`), and
`1000·log kf + 3000 ≤ 4000·log kf` for `log kf ≥ 1`. -/
theorem exists_kf0_km233 {C230 : ℝ} (hC : 0 < C230) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3 ≤ 363 * (kf : ℝ) := by
  set ε : ℝ := 363 / (2 * C230 * 4000 ^ 12) with hεdef
  have hε : (0 : ℝ) < ε := by
    rw [hεdef]
    positivity
  have hlim : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 12 / x)
      Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 12 one_ne_zero
  have hev := Filter.Tendsto.eventually_lt_const hε hlim
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max ⌈max X0 3⌉₊ 21, ?_⟩
  intro kf hkf
  have hkf21 : 21 ≤ kf := le_trans (Nat.le_max_right _ _) hkf
  have hkfceil : ⌈max X0 3⌉₊ ≤ kf := le_trans (Nat.le_max_left _ _) hkf
  have hkfX : X0 ≤ (kf : ℝ) := by
    have h1 : max X0 3 ≤ ((⌈max X0 3⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max X0 3⌉₊ : ℕ) : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkfceil
    linarith [le_max_left X0 3]
  have hkfR : (21 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf21
  have hkfposR : (0 : ℝ) < (kf : ℝ) := by linarith
  have hlogkf1 : (1 : ℝ) ≤ Real.log (kf : ℝ) := by
    have hexp1le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (kf : ℝ) :=
          Real.log_le_log (Real.exp_pos 1) (le_trans hexp1le (by linarith))
  have hsmall : (Real.log (kf : ℝ)) ^ 12 / (kf : ℝ) < ε := hX0 _ hkfX
  have hbase : 1000 * Real.log (kf : ℝ) + 3000 ≤ 4000 * Real.log (kf : ℝ) := by
    linarith [hlogkf1]
  have hbasenn : (0 : ℝ) ≤ 1000 * Real.log (kf : ℝ) + 3000 := by linarith
  have hpow : (1000 * Real.log (kf : ℝ) + 3000) ^ 12
      ≤ (4000 * Real.log (kf : ℝ)) ^ 12 :=
    pow_le_pow_left₀ hbasenn hbase 12
  have hmain : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12
      ≤ (363 / 2) * (kf : ℝ) := by
    calc C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12
        ≤ C230 * (4000 * Real.log (kf : ℝ)) ^ 12 :=
          mul_le_mul_of_nonneg_left hpow hC.le
      _ = (C230 * 4000 ^ 12 * (kf : ℝ))
            * ((Real.log (kf : ℝ)) ^ 12 / (kf : ℝ)) := by
          rw [mul_pow]
          field_simp
      _ ≤ (C230 * 4000 ^ 12 * (kf : ℝ)) * ε :=
          mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      _ = (363 / 2) * (kf : ℝ) := by
          rw [hεdef]
          field_simp
  have h3 : (3 : ℝ) ≤ (363 / 2) * (kf : ℝ) := by linarith
  linarith [hmain, h3]

/-! ## §3. Weighted fibre bound and counting input at produced tuples -/

/-- **Weighted fibre bound (`WeightedFibreBound233`), the Sub231 input.**
At every produced tuple (antecedents verbatim from
`CountingInputProd212`), the `AvgPair214` level bound at levels
`1 ≤ r < kf` for `S = X''.image f`, `τ₁ = tau1Canon S`,
`K = 8·exp(363·kf)` — verbatim Sub231 `AvgPairWeak231` shape. -/
def WeightedFibreBound233 : Prop :=
  ∀ (kf : ℕ) (X Y : Finset ℤ) (d : ℕ),
    Sub39FinalAssembly.ThresholdData kf X Y d →
    oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) →
    ∀ (Y0 Xp : Finset ℤ),
      Y0 ⊆ Y →
      (∀ y ∈ Y0, y + y ∉ Y) →
      Xp ⊆ Y0 ∩ X →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      (∀ a ∈ Xp, a + a ∉ Y) →
      Xp.Nonempty →
      oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
          * (Xp.card : ℝ) →
      ∀ (N : ℕ) [NeZero N] (X'' : Finset ℤ) (f : ℤ → ZMod N),
        X'' ⊆ Xp →
        ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        4 * (2 • Xp - 2 • Xp).card < N →
        N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 →
        ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) →
        Odd N →
        ∀ r : ℕ, 1 ≤ r → r < kf →
          (2 * Sub44Propagation.tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) (r + 1))
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
          ≤ ∑ y ∈ goodPrefixes (X''.image f)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r,
              ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)

/-- **Produced-tuple counting input, KM + pair-weighted form.**
`CountingInputProd212` with `AvgRep212` replaced by `AvgPair214`. -/
def CountingInputProd233 (kf : ℕ) : Prop :=
  ∀ (X Y : Finset ℤ) (d : ℕ),
    Sub39FinalAssembly.ThresholdData kf X Y d →
    oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) →
    ∀ (Y0 Xp : Finset ℤ),
      Y0 ⊆ Y →
      (∀ y ∈ Y0, y + y ∉ Y) →
      Xp ⊆ Y0 ∩ X →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      (∀ a ∈ Xp, a + a ∉ Y) →
      Xp.Nonempty →
      oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
          * (Xp.card : ℝ) →
      ∀ (N : ℕ) [NeZero N] (X'' : Finset ℤ) (f : ℤ → ZMod N),
        X'' ⊆ Xp →
        ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        4 * (2 • Xp - 2 • Xp).card < N →
        N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 →
        ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) →
        Odd N →
        (((X''.image f).card : ℝ) ^ 2
          / (8 * Real.exp (363 * (kf : ℝ)))
          ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
        ∀ r : ℕ, 1 ≤ r → r < kf →
          (2 * Sub44Propagation.tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) (r + 1))
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
          ≤ ∑ y ∈ goodPrefixes (X''.image f)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r,
              ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)

/-- The counting input from `hKM` (via `hp1_prod209_km233` at the
budget scale) and `hFibre`. -/
theorem countingInputProd233_of {C230 : ℝ} (hC : 0 < C230)
    (hKM : KMInput233 C230) (hFibre : WeightedFibreBound233) {kf : ℕ}
    (hbudget : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ)) :
    CountingInputProd233 kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
  haveI := instN
  have hk2 : 2 ≤ kf := (Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  refine ⟨hp1_prod209_km233 hC hKM hk2 hbudget hprod, ?_⟩
  exact hFibre kf X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble
    hXpdiag hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd

/-! ## §4. `nearAmbient233` (Sub212 proof, AvgPair214 consumption) -/

/-- **Near-ambient lemma from the KM+pair counting input.** Verbatim
`nearAmbient212` (Sub212HrepDown:720-861) with `CountingInputProd212`
replaced by `CountingInputProd233`, and the single consumption
`sum_goodExtensions_ge_of_avgRep212` replaced by Sub214's
`sum_goodExtensions_ge_of_avgPair_level214` applied to `hPairS r`. -/
theorem nearAmbient233 {A : Finset ℤ} {c Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hx : 640000 ≤ Real.log (A.card : ℝ))
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale (Real.log (A.card : ℝ))
      ∧ 1 ≤ Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * (((Nat.floor
        (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      * (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ)))))
    (hCountingProd233 : CountingInputProd233
      (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))) :
    False := by
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := hx61.2.2
  have hk2 : 2 ≤ kf := Nat.le_floor hx61.2.1
  have hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ) := hx61.1
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) := hkbig
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  obtain ⟨_t, i, Sfail, d, _htle, _htgt, _hi0, _hit, _hSsub, _hSfree, _hfail,
    _hDle, _hnearAmb, hdata, hthrX⟩ :=
    Sub203HostPrefix.exists_thresholdData203_host hApos hx hx61 hc0 hc
      hMboundReal hlt
  have hdata2 := hdata
  obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnearX, _hdiff, _hdle,
    _hrawX, _hkbigX⟩ := hdata2
  obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
    hthrXp⟩ := ssv87_of_thresholdData hdata hthrX
  have havoid : ∀ y ∈ Y0 ∩ Sub203HostPrefix.stageCandidate203
        (Sub203HostPrefix.hostZ203 kf A) i Sfail,
      y + y ∉ Sub203HostPrefix.hostZ203 kf A i :=
    fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
  obtain ⟨N, X'', f, hNodd, hNgt, hNle, hX''sub, hX''card, hf⟩ :=
    exists_odd_N_and_embedding hXpne
  have hNposNat : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  haveI : NeZero N := ⟨hNposNat.ne'⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
  have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hXpdouble
  have hNbound : (N : ℝ)
      ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
    have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNle
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hplun
      (show (0 : ℝ) ≤ 8 by norm_num)
    have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
        = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
    rw [heq] at h2
    linarith
  obtain ⟨hP1S, hPairS⟩ := hCountingProd233
    (Sub203HostPrefix.stageCandidate203 (Sub203HostPrefix.hostZ203 kf A) i Sfail)
    (Sub203HostPrefix.hostZ203 kf A i) d hdata hthrX Y0 Xp hY0Y hY0diag
    hXpsub hXpdouble hXpdiag hXpne hthrXp N X'' f hX''sub hX''card hf
    hNgt hNle hNbound hNodd
  obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
    hdensityDd, _Apkg, _τpkg, _hAeq, _hτeq, _hτposPkg, _hAgePkg,
    _hAlePkg, _hAeqsumPkg⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
      hX''sub hX''card hf
  have hDdLeMdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
    have h1 := Sub69MdblBound.one_le_Dd hk1
    have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [heq]
    linarith
  have hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) :=
    sub81_density_M_of_density_D (Sub69MdblBound.one_le_Dd hk1)
      hDdLeMdbl hdensityDd
  have hKpos166 : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hKge1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith
  have hτge : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
        / (2 * (8 * Real.exp (363 * (kf : ℝ))))
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
    le_trans ((div_le_div_iff_of_pos_right
        (mul_pos (by norm_num) hKpos166)).mpr hdensity)
      (Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hKpos166 hP1S)
  have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
    sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
      hX''card hf hthrXp
  have hthresh_raw := Sub166AssemblyScale.sigma44_collision166 (k := kf) (Nnat := N)
    (M := Sub69MdblBound.Mdbl kf) (K := 8 * Real.exp (363 * (kf : ℝ)))
    (δ := 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4))
    (τ₁ := Sub57FinalAssembly.tau1Canon (X''.image f))
    hk2 hMdbl1 hKge1 hlogMdbl le_rfl hτge hlogN hNposR
    (Sub166AssemblyScale.log_two_mul_eight_exp_le (t := (kf : ℝ)))
  have hthresh : (kf : ℝ) * (kf : ℝ) * (N : ℝ) ^ (kf - 1)
      < (∏ r ∈ Finset.range kf,
          Sub44Propagation.sigma44
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) N r)
        * (N : ℝ) ^ kf := by
    simpa [pow_two] using hthresh_raw
  classical
  have hτ1pos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hσnn : ∀ r : ℕ, r < kf →
      0 ≤ Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) N r :=
    fun r _ => Sub44Propagation.sigma44_nonneg hτ1pos.le hKpos166 r
  have hStepAvg : ∀ r : ℕ, r < kf →
      (Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) N r * (N : ℝ))
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ)))) r,
          (((Finset.univ.filter
            (fun (a : ZMod N) =>
              Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
              ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f)
                  (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ)))) (r + 1))).card : ℝ)) :=
    fun r hr => Sub214OffDiag.sum_goodExtensions_ge_of_avgPair_level214
      hSpos hKpos166 hτ1pos r (by
        rcases Nat.eq_zero_or_pos r with hr0 | hr1
        · subst hr0
          exact Sub214OffDiag.avgPair_level_zero214 hNodd hSpos
            (8 * Real.exp (363 * (kf : ℝ)))
        · exact hPairS r hr1 hr)
  obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
    Sub212HRepDown.exists_injective_midpoint_config_avg212
      (S := X''.image f)
      (τ := Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))))
      (σ := Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) N)
      (k := kf) hσnn hStepAvg hthresh
  refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
    (hX''sub.trans hXpsub) havoid hf hno haS haInj (fun i j hij => ?_)
  obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
  exact ⟨c0, hc0mem, hcEq⟩

/-! ## §5. Thresholds and the positive-host bound -/

/-- **Combined scale threshold.** There are `X0` and `kf0` such that
for all `x ≥ X0`: `640000 ≤ x`, the `hx61` triple holds
(`Sub200Close.hx61_eventually200`), `kf0 ≤ ⌊scale x⌋₊`
(`sub61_tendsto_scale`), and the KM budget holds at `kf = ⌊scale x⌋₊`
(`exists_kf0_km233`). -/
theorem exists_threshold233 {C230 : ℝ} (hC : 0 < C230) :
    ∃ X0 : ℝ, ∃ kf0 : ℕ, ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x) ∧
      C230 * (1000 * Real.log ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          + 3000) ^ 12 + 3
        ≤ 363 * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) := by
  obtain ⟨kf0, hkf0⟩ := exists_kf0_km233 hC
  obtain ⟨X61, hX61⟩ := Sub200Close.hx61_eventually200
  obtain ⟨Xsc, hXsc⟩ := Filter.eventually_atTop.mp
    (Erdos787Analytic.sub61_tendsto_scale.eventually_ge_atTop (kf0 : ℝ))
  refine ⟨max (max X61 Xsc) 640000, kf0, ?_⟩
  intro x hx
  have hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x) :=
    hX61 x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  have hsc : (kf0 : ℝ) ≤ oneThirteenthScale x :=
    hXsc x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have hkf0ge : kf0 ≤ Nat.floor (oneThirteenthScale x) := Nat.le_floor hsc
  exact ⟨le_trans (le_max_right _ _) hx, hx61, hkf0ge, hkf0 _ hkf0ge⟩

/-- **Positive-host bound (`1/3200` form).** For a positive integer
host `A` with `log|A| ≥ X0` (threshold from `exists_threshold233`),
`(1/3200)·f(|A|) ≤ hostMaxOfHost200 A`, by contrapositive of
`nearAmbient233` at `c = 1/800` and
`sub3_scaled_lower_bound_of_at_floor`. -/
theorem host_bound_pos233 {C230 : ℝ} (hC : 0 < C230)
    (hKM : KMInput233 C230) (hFibre : WeightedFibreBound233)
    {X0 : ℝ} {kf0 : ℕ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x) ∧
      C230 * (1000 * Real.log ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          + 3000) ^ 12 + 3
        ≤ 363 * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    (hlogA : X0 ≤ Real.log (A.card : ℝ)) :
    (1 / 3200 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  obtain ⟨hx640, hx61, _hkf0ge, hbudget⟩ :=
    hX0 (Real.log (A.card : ℝ)) hlogA
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hMbound : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A →
      (S.card : ℝ) ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) :=
    fun S hsub hfree => by
      exact_mod_cast Sub200Close.card_le_hostMaxOfHost200 hsub hfree
  have hfloor_le : (1 / 800 : ℝ)
        * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x))
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
    by_contra hlt
    push_neg at hlt
    exact nearAmbient233 (A := A)
      (c := 1 / 800) (Mr := ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ))
      hApos hx640 hx61 (by norm_num) (by norm_num) hMbound hlt
      (countingInputProd233_of hC hKM hFibre hbudget)
  have hxpos : (0 : ℝ) < x := by linarith
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx640
  have hmain := sub3_scaled_lower_bound_of_at_floor
    (c := (1 / 800 : ℝ)) (x := x)
    (M := ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) (C := (1 / 1024 : ℝ))
    (by norm_num) hxpos hy hx61.2.1 (by norm_num) (by norm_num) hfloor_le
  have heq : ((1 / 800 : ℝ) / 4) = 1 / 3200 := by norm_num
  rw [heq] at hmain
  exact hmain

/-! ## §6. Arbitrary hosts via Sub206, and the final theorems -/

/-- **Half-size loss for `f`.** If `m ≤ n`, `(n:ℝ)/3 ≤ m`, and
`4 ≤ log n`, then `(1/4)·f(n) ≤ f(m)`: `log m ≥ (log n)/2` (as
`log(n/3) ≥ log n - 2`) and `log log m ≤ log log n` (negative exponent
reverses). -/
theorem f_ratio233 {m n : ℕ} (hmpos : 0 < m) (hmn : m ≤ n)
    (hm3 : (n : ℝ) / 3 ≤ (m : ℝ)) (hlogn : 4 ≤ Real.log (n : ℝ)) :
    (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ (Real.log (m : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (m : ℝ))) ^ (-(22 / 13) : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have h1 : (0 : ℝ) < Real.log (n : ℝ) := by linarith
    by_contra hle
    push_neg at hle
    have hn0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hn0] at h1
    simp at h1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hlog3le : Real.log 3 ≤ 2 := by
    have h32 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h32
    rwa [Real.log_exp] at h
  have hlogm_ge : Real.log (n : ℝ) - 2 ≤ Real.log (m : ℝ) := by
    have h1 : Real.log ((n : ℝ) / 3) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hm3
    rw [Real.log_div hnR.ne' (by norm_num)] at h1
    linarith
  have hlogm_half : (Real.log (n : ℝ)) / 2 ≤ Real.log (m : ℝ) := by linarith
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log hmR
    exact_mod_cast hmn
  have hlogmpos : (0 : ℝ) < Real.log (m : ℝ) := by linarith
  have hloglogmpos : (0 : ℝ) < Real.log (Real.log (m : ℝ)) := by
    have h2 : (2 : ℝ) ≤ Real.log (m : ℝ) := by linarith
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    exact lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2)
  have hloglog_le : Real.log (Real.log (m : ℝ))
      ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlogmpos hlogm_le
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have h2 : Real.exp 4 ≤ (n : ℝ) := (Real.le_log_iff_exp_le hnR).mp hlogn
    have h := Real.one_le_exp (show (0 : ℝ) ≤ 4 by norm_num)
    linarith
  have hlogn_nn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hloglogn_nn : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    le_trans hloglogmpos.le hloglog_le
  have hpow1 : ((Real.log (n : ℝ)) / 2) ^ (14 / 13 : ℝ)
      ≤ (Real.log (m : ℝ)) ^ (14 / 13 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hlogm_half (by norm_num)
  have hfactor : (1 / 4 : ℝ) ≤ ((1 / 2 : ℝ)) ^ (14 / 13 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      (show (14 / 13 : ℝ) ≤ 2 by norm_num)
    rw [Real.rpow_two] at h
    norm_num at h ⊢
    linarith [h]
  have hpow2 : (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ (Real.log (Real.log (m : ℝ))) ^ (-(22 / 13) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hloglogmpos hloglog_le (by norm_num)
  have hprod : (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
      ≤ (Real.log (m : ℝ)) ^ (14 / 13 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right hfactor
      (Real.rpow_nonneg hlogn_nn _)) ?_
    have heq2 : ((1 / 2 : ℝ)) ^ (14 / 13 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
        = ((Real.log (n : ℝ)) / 2) ^ (14 / 13 : ℝ) := by
      rw [mul_comm, ← Real.mul_rpow hlogn_nn (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      congr 1
      ring
    rw [heq2]
    exact hpow1
  exact mul_le_mul hprod hpow2
    (Real.rpow_nonneg hloglogn_nn _)
    (Real.rpow_nonneg hlogmpos.le _)

/-- **Real-host bound.** For every real host `A` with
`log|A| ≥ X0 + 2`, `(1/204800)·f(|A|) ≤ hostMaxReal A` (Sub206
definition). Via Sub206's unconditional transfer to a positive
integer host `B`, `(n-1)/2 ≤ |B|`, and `host_bound_pos233` +
`f_ratio233`. -/
theorem host_bound_real233 {C230 : ℝ} (hC : 0 < C230)
    (hKM : KMInput233 C230) (hFibre : WeightedFibreBound233)
    {X0 : ℝ} {kf0 : ℕ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x) ∧
      C230 * (1000 * Real.log ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          + 3000) ^ 12 + 3
        ≤ 363 * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    {A : Finset ℝ} (hlogA : X0 + 2 ≤ Real.log (A.card : ℝ)) :
    (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub206RationalProj.hostMaxReal A : ℕ) : ℝ) := by
  have hX0640k : 640000 ≤ X0 := (hX0 X0 le_rfl).1
  obtain ⟨P, B, _hPpos, hBcard, hBpos, hBeq, hPle, hPcard, hPsize, hAle⟩ :=
    Sub206RationalProj.exists_int_host_transfer_uncond206 A
  -- `n ≥ 3`, hence `|B| ≥ 1`.
  have hnR : (0 : ℝ) < (A.card : ℝ) := by
    by_contra hle
    push_neg at hle
    have hn0 : (A.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hn0] at hlogA
    simp at hlogA
    linarith
  have hn3 : 3 ≤ A.card := by
    have h2 : (2 : ℝ) ≤ Real.log (A.card : ℝ) := by linarith
    have hexp2 : Real.exp 2 ≤ (A.card : ℝ) :=
      (Real.le_log_iff_exp_le hnR).mp h2
    have h3le : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h3R : (3 : ℝ) ≤ (A.card : ℝ) := le_trans h3le hexp2
    exact_mod_cast h3R
  have hmpos : 0 < B.card := by
    rw [hBcard]
    omega
  have hmn : B.card ≤ A.card := by
    rw [hBcard, hPcard]
    exact max_le (Finset.card_le_card (Sub206RationalProj.posPart206_subset A))
      (Finset.card_le_card (Sub206RationalProj.negPart206_subset A))
  have hm3 : (A.card : ℝ) / 3 ≤ (B.card : ℝ) := by
    have hAleR : (A.card : ℝ) ≤ 2 * (B.card : ℝ) + 1 := by
      have h := hAle
      rw [← hBcard] at h
      exact_mod_cast h
    have hm1R : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hmpos
    linarith
  have hlog3le : Real.log 3 ≤ 2 := by
    have h32 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h32
    rwa [Real.log_exp] at h
  have hlogm_ge : X0 ≤ Real.log (B.card : ℝ) := by
    have hmposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hmpos
    have h1 : Real.log ((A.card : ℝ) / 3) ≤ Real.log (B.card : ℝ) :=
      Real.log_le_log (by positivity) hm3
    rw [Real.log_div hnR.ne' (by norm_num)] at h1
    linarith
  have hposbound := host_bound_pos233 hC hKM hFibre hX0 hBpos hlogm_ge
  have hlogn4 : 4 ≤ Real.log (A.card : ℝ) := by linarith
  have hfratio := f_ratio233 hmpos hmn hm3 hlogn4
  have hFn_nonneg : (0 : ℝ) ≤ (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
      * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card by omega)
    have hlogpos : (0 : ℝ) < Real.log (A.card : ℝ) := by linarith
    have hloglogpos : (0 : ℝ) < Real.log (Real.log (A.card : ℝ)) :=
      Real.log_pos (by linarith)
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hA1) _)
      (Real.rpow_nonneg hloglogpos.le _)
  have hbridgeB : Sub200Close.hostMaxOfHost200 B
      = Sub206RationalProj.hostMaxInt B := rfl
  calc (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ (1 / 12800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) hFn_nonneg
    _ = (1 / 3200 : ℝ) * ((1 / 4 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)) := by ring
    _ ≤ (1 / 3200 : ℝ) * (Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hfratio
          (show (0 : ℝ) ≤ 1 / 3200 by norm_num)
        have e : (1 / 3200 : ℝ) * (Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ)
          = (1 / 3200 : ℝ) * ((Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ)) := by ring
        rw [e]
        exact h
    _ ≤ ((Sub200Close.hostMaxOfHost200 B : ℕ) : ℝ) := hposbound
    _ = ((Sub206RationalProj.hostMaxInt B : ℕ) : ℝ) := by rw [hbridgeB]
    _ = ((Sub206RationalProj.hostMaxReal P : ℕ) : ℝ) := by rw [hBeq]
    _ ≤ ((Sub206RationalProj.hostMaxReal A : ℕ) : ℝ) := by exact_mod_cast hPle

/-- **Integer-host bound.** For every integer host `A` (any sign) with
`log|A| ≥ X0 + 2`, `(1/204800)·f(|A|) ≤ hostMaxOfHost200 A`, via the
cast to `ℝ` and `host_bound_real233`. -/
theorem host_bound_int233 {C230 : ℝ} (hC : 0 < C230)
    (hKM : KMInput233 C230) (hFibre : WeightedFibreBound233)
    {X0 : ℝ} {kf0 : ℕ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x) ∧
      C230 * (1000 * Real.log ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          + 3000) ^ 12 + 3
        ≤ 363 * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    {A : Finset ℤ} (hlogA : X0 + 2 ≤ Real.log (A.card : ℝ)) :
    (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  classical
  set AR : Finset ℝ := A.image (fun z : ℤ => (z : ℝ)) with hARdef
  have hcardAR : AR.card = A.card :=
    Finset.card_image_of_injective _
      (fun a b h => by exact_mod_cast h)
  have hlogAR : X0 + 2 ≤ Real.log (AR.card : ℝ) := by
    rw [hcardAR]
    exact hlogA
  have hboundR := host_bound_real233 hC hKM hFibre hX0 hlogAR
  rw [hcardAR] at hboundR
  have hinj : Set.InjOn (fun z : ℤ => (z : ℝ)) (A : Set ℤ) :=
    Set.injOn_of_injective (fun a b h => by exact_mod_cast h)
  have hsum : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      a + b = c ↔ (a : ℝ) + (b : ℝ) = (c : ℝ) := by
    intro a _ b _ c _
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  have hbridge : Sub206RationalProj.hostMaxReal AR
      = Sub200Close.hostMaxOfHost200 A :=
    Sub206RationalProj.hostMaxGen_image_eq hinj hsum
  rw [hbridge] at hboundR
  exact hboundR

/-- `n ≥ ⌈exp t⌉₊` implies `t ≤ log n`. -/
theorem le_log_of_ge_ceil_exp233 {t : ℝ} {n : ℕ}
    (hn : ⌈Real.exp t⌉₊ ≤ n) : t ≤ Real.log (n : ℝ) := by
  have hnR : Real.exp t ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have h := Real.log_le_log (Real.exp_pos t) hnR
  rwa [Real.log_exp] at h

/-- **Main theorem (integer minimiser).**
`g787_lower_bound233 (hKM : KMInput233 C230) (hFibre : WeightedFibreBound233)`:
there is `N0` such that for all `n ≥ N0`,
`(1/204800)·(log n)^{14/13}·(log log n)^{-22/13} ≤ (g787 n : ℝ)`
(`g787` = Sub205's `Sub205Gdef.g787`). The threshold is
`⌈exp(X0+2)⌉₊` for `X0` from `exists_threshold233` (so `x = log n`
satisfies `640000 ≤ x`, the `hx61` triple, and `kf ≥ kf0` for the KM
budget). -/
theorem g787_lower_bound233 {C230 : ℝ} (hC : 0 < C230)
    (hKM : KMInput233 C230) (hFibre : WeightedFibreBound233) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨X0, kf0, hX0⟩ := exists_threshold233 hC
  refine ⟨⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_int233 hC hKM hFibre hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  rw [hAhost] at hbound
  exact hbound

/-- **Real minimiser form.** Same hypotheses:
`∃ c > 0, ∃ N0, ∀ n ≥ N0, c·(log n)^{14/13}·(log log n)^{-22/13}
≤ (g787Real n : ℝ)` with the explicit `c = 1/204800`
(`Sub205Gdef.g787Real`; bridge to Sub206's `hostMaxReal` is `rfl`). -/
theorem g787Real_lower_bound233 {C230 : ℝ} (hC : 0 < C230)
    (hKM : KMInput233 C230) (hFibre : WeightedFibreBound233) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨X0, kf0, hX0⟩ := exists_threshold233 hC
  refine ⟨1 / 204800, by norm_num, ⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787Real_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_real233 hC hKM hFibre hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  have hbridge : Sub206RationalProj.hostMaxReal A
      = Sub205Gdef.hostMaxReal A := rfl
  rw [hbridge, hAhost] at hbound
  exact hbound

end Erdos787Analytic.Sub233Assembly

#print axioms Erdos787Analytic.Sub233Assembly.hp1_prod209_km233
#print axioms Erdos787Analytic.Sub233Assembly.exists_kf0_km233
#print axioms Erdos787Analytic.Sub233Assembly.countingInputProd233_of
#print axioms Erdos787Analytic.Sub233Assembly.nearAmbient233
#print axioms Erdos787Analytic.Sub233Assembly.exists_threshold233
#print axioms Erdos787Analytic.Sub233Assembly.host_bound_pos233
#print axioms Erdos787Analytic.Sub233Assembly.f_ratio233
#print axioms Erdos787Analytic.Sub233Assembly.host_bound_real233
#print axioms Erdos787Analytic.Sub233Assembly.host_bound_int233
#print axioms Erdos787Analytic.Sub233Assembly.g787_lower_bound233
#print axioms Erdos787Analytic.Sub233Assembly.g787Real_lower_bound233
