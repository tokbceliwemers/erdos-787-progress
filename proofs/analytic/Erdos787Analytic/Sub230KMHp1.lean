import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub215FourierPair

/-!
# Sub230: hP1 for produced tuples via Kelley--Meka (conditional)

Scratch only: `C:\Temp\opencode\sub230_kmhp1.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub230_kmhp1.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What is proved, and what remains an assumption

* `KMInput230 C230` below is a *named hypothesis*, not a theorem:
  the Kelley--Meka bound (arXiv:2302.05537, Thm 1.2) specialised to
  `T ⊆ [0,M] ⊆ ℤ`, with the exponent constant left symbolic (`0 < C230`
  to be filled from the paper, cf. the Sub229 assessment). Nothing here
  claims `KMInput230` unconditionally.
* Conditional on `KMInput230 C230`, the integer-representative transfer
  (§2) and the density/log budget at the *direct* modulus `N` (§3:
  Sub215 `density_of_produced215`'s argument at modulus `N`,
  `α ≥ 1/(17(Dd kf)^4)` for `S = X''.image f ⊆ ZMod N`, weakened in
  `density34_min230` to the canonical floor
  `α ≥ 1/(34·(Mdbl kf)^4) = 1/(544·(Dd kf)^4)` — the `hαfloor` shape
  of Sub192/Sub209's prime lemma, here at `N`, and the form fed to
  the log budget) give `hp1_prod209_km`:
  `|S|²/(8·exp(363·kf)) ≤ midRepSum44 S`, with no
  `InitFirstOrWeak196` (Sub196) anywhere. Option (i) of the task
  (`T ⊆ ZMod N`, representatives in `[0,N)`, `M = N`) is used: its
  conclusion shape is exactly `hp1_prod209`'s. Option (ii) (Sub209's
  internal prime modulus `P` at the diffset scale, density
  `≥ 1/(256(Dd kf)^4)` there) is not needed; that density floor exists
  only inside Sub209's proof, whereas the `N`-density is available as
  a lemma (Sub215).
* Coefficient correction to the task's suggested budget: from the
  canonical floor `α ≥ 1/(34·(Mdbl kf)^4)` one gets
  `2/α ≤ 68·(Mdbl kf)^4`, hence
  `log(2/α) ≤ log 68 + 4·log(Mdbl kf)
  ≤ 5 + 4·(250·log kf + 700)` (`log_Mdbl_le_166` = Sub117
  `log_Mdbl_le_sharp`; `Mdbl = 2·Dd` by `rfl`). The fourth power
  multiplies the coefficient by 4, so the usable bound is
  `log(2/α) ≤ 1000·log kf + 3000`, **not** `250·log kf + O(1)`.
  The eventual hypothesis used here is therefore
  `C230·(1000·log kf + 3000)^12 + 3 ≤ 363·kf`, and
  `exists_kf0_km230` proves it holds for all large `kf` (any `C230>0`).

## Interface vs `Sub209Hp1Prod.hp1_prod209` (task step 4)

Used by the KM route: `hXpne`, `hhalf`, `hf` (only for
`|X''.image f| = |X''|`), `hNbound` (density, with halving), plus
`2 ≤ kf`, `0 < C230`, `KMInput230 C230`, and the numeric budget above.
Dropped (genuinely unused here): `InitFirstOrWeak196` (replaced by
`KMInput230`), `ThresholdData` (in Sub209 it only supplied
`hk88`/`hk2`; here `2 ≤ kf` and the explicit budget are assumed —
the verbatim wrapper below recovers `2 ≤ kf` from it via Sub215),
`hthrX`, `hY0Y`, `hY0diag`, `hXpsub`, `hdouble` (doubling was for the
prime-modulus Plünnecke density in Sub209; the `N`-density needs only
`hNbound`+halving), `hXpdiag`, `hthrXp`, `hXsub`, `hNgt`, `hNle`
(prime interval, Sub209 only), and even `hNodd` (the
integer-to-modular transfer needs no oddness). The verbatim wrapper
`hp1_prod209_km_verbatim` keeps every `hp1_prod209` hypothesis
except `InitFirstOrWeak196` and adds `KMInput230` + the budget.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open scoped Pointwise

namespace Erdos787Analytic.Sub230KMHp1

/-! ## §1. Integer midpoint count and the KM input hypothesis -/

/-- **Integer midpoint triple count** `midRepInt T = #{(a,b,z) ∈ T³ : a+b = 2z}`
(ordered `a,b`), as a real. `z+z` is `2z`. -/
def midRepInt (T : Finset ℤ) : ℝ :=
  (((T ×ˢ T ×ˢ T).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card : ℝ)

/-- **Kelley--Meka input (`KMInput230`), named hypothesis.**
For every `T ⊆ [0,M]` in `ℤ` with `T` nonempty,
`|T|²·exp(-(C230·(log(2M/|T|))¹²)) ≤ #{(a,b,z)∈T³ : a+b=2z}`.
`C230` is the (symbolic, `0 < C230`) Thm-1.2 exponent constant, to be
filled from arXiv:2302.05537 by Sub229; this file does not prove it. -/
def KMInput230 (C230 : ℝ) : Prop :=
  ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
    (T.card : ℝ) ^ 2
      * Real.exp (-(C230 * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
    ≤ midRepInt T

/-- Sum form of `midRepInt` (grouping triples by the midpoint `z`). -/
theorem midRepInt_eq_sum230 (T : Finset ℤ) :
    midRepInt T
      = ∑ z ∈ T, (((T ×ˢ T).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
  classical
  have hfiber : ∀ z ∈ T,
      (((T ×ˢ T ×ˢ T).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).filter
        (fun t => t.2.2 = z)).card
      = ((T ×ˢ T).filter (fun p => p.1 + p.2 = z + z)).card := by
    intro z _hz
    apply Finset.card_bij (fun t _ => (t.1, t.2.1))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
      obtain ⟨⟨⟨ht1, ht2, -⟩, htsum⟩, hz2⟩ := ht
      exact ⟨⟨ht1, ht2⟩, by rw [htsum, hz2]⟩
    · intro t ht u hu htu
      simp only [Finset.mem_filter, Finset.mem_product] at ht hu
      obtain ⟨⟨⟨-, -, -⟩, -⟩, htz⟩ := ht
      obtain ⟨⟨⟨-, -, -⟩, -⟩, huz⟩ := hu
      simp only [Prod.mk.injEq] at htu
      exact Prod.ext htu.1 (Prod.ext htu.2 (htz.trans huz.symm))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hpmem1, hpmem2⟩, hpsum⟩ := hp
      refine ⟨(p.1, p.2, z), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hpmem1, hpmem2, _hz⟩, hpsum⟩, trivial⟩
  have hnat : ((T ×ˢ T ×ˢ T).filter
        (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card
      = ∑ z ∈ T, ((T ×ˢ T).filter (fun p => p.1 + p.2 = z + z)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s :=
      (T ×ˢ T ×ˢ T).filter (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)) (t := T)
      (f := fun t => t.2.2) ?_]
    · exact Finset.sum_congr rfl hfiber
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht
      exact ht.1.2.2
  unfold midRepInt
  rw [hnat, Nat.cast_sum]

/-! ## §2. Transfer: integer representatives inject into modular triples -/

/-- `z ↦ (z.val : ℤ)` is injective on `ZMod N` (`[NeZero N]`). -/
theorem val_intCast_injective230 {N : ℕ} [NeZero N] :
    Function.Injective (fun z : ZMod N => ((z.val : ℤ))) := by
  intro x y h
  apply ZMod.val_injective N
  have h' : ((x.val : ℤ)) = ((y.val : ℤ)) := h
  exact_mod_cast h'

/-- Cardinal of the representative set equals `|T0|`. -/
theorem card_reps230 {N : ℕ} [NeZero N] (T0 : Finset (ZMod N)) :
    (T0.image (fun z => ((z.val : ℤ)))).card = T0.card :=
  Finset.card_image_of_injective _ val_intCast_injective230

/-- Representatives lie in `[0, N]`. -/
theorem reps_subset_Icc230 {N : ℕ} [NeZero N] (T0 : Finset (ZMod N)) :
    T0.image (fun z => ((z.val : ℤ))) ⊆ Finset.Icc (0 : ℤ) (N : ℤ) := by
  intro w hw
  obtain ⟨z, _hz, rfl⟩ := Finset.mem_image.mp hw
  rw [Finset.mem_Icc]
  have hlt : z.val < N := ZMod.val_lt z
  constructor
  · exact Int.natCast_nonneg _
  · exact_mod_cast hlt.le

/-- **Transfer.** Integer midpoint triples of the representatives inject
into modular midpoint triples of `T0`: for `(a,b,z)` with
`a+b = 2z` in `ℤ` among the representatives, casting `a,b,z` to
`ZMod N` gives `a+b = 2z` there. Hence
`midRepInt (reps T0) ≤ midRepSum44 T0`
(`midRepSum44` unfolded per `Sub44Propagation`: `∑ z∈T0, rep44 T0 (z+z)`,
and `(P40 T0 : ℝ) = midRepSum44 T0` by
`Sub152FinalAssembly.P40_cast_eq_midRepSum44_152`). -/
theorem midRepInt_reps_le_midRepSum44 {N : ℕ} [NeZero N] (T0 : Finset (ZMod N)) :
    midRepInt (T0.image (fun z => ((z.val : ℤ))))
      ≤ Sub44Propagation.midRepSum44 T0 := by
  classical
  set R : Finset ℤ := T0.image (fun z => ((z.val : ℤ))) with hRdef
  -- Casting a representative back to `ZMod N` lands in `T0`.
  have hcast_mem : ∀ a ∈ R, ((a : ZMod N)) ∈ T0 := by
    intro a ha
    obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp ha
    have heq : ((a : ZMod N)) = x := by
      rw [← hax]
      push_cast
      exact ZMod.natCast_zmod_val x
    rw [heq]
    exact hx
  -- Casting is injective on representatives.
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
  rw [midRepInt_eq_sum230 R]
  unfold Sub44Propagation.midRepSum44
  -- Group the representative sum over `T0` via `z ↦ z.val`.
  have hsum : (∑ w ∈ R, (((R ×ˢ R).filter (fun p => p.1 + p.2 = w + w)).card : ℝ))
      = ∑ z ∈ T0, (((R ×ˢ R).filter
          (fun p => p.1 + p.2 = ((z.val : ℤ)) + ((z.val : ℤ)))).card : ℝ) := by
    rw [hRdef, Finset.sum_image]
    intro x _ y _ hxy
    exact val_intCast_injective230 hxy
  rw [hsum]
  apply Finset.sum_le_sum
  intro z hz
  -- Per-midpoint injection `(a,b) ↦ ((a:ZMod N),(b:ZMod N))`.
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
      have h := congrArg (fun w : ℤ => ((w : ZMod N))) hpsum
      push_cast at h
      rw [ZMod.natCast_zmod_val z] at h
      show ((p.1 : ZMod N)) + ((p.2 : ZMod N)) = z + z
      exact h
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      simp only [Prod.mk.injEq] at hpq
      have h1 : p.1 = q.1 := hcast_inj p.1 hp.1.1 q.1 hq.1.1 hpq.1
      have h2 : p.2 = q.2 := hcast_inj p.2 hp.1.2 q.2 hq.1.2 hpq.2
      exact Prod.ext h1 h2
  exact_mod_cast hcardle

/-! ## §3. Density at modulus `N` (Sub215 argument, minimal hyps) -/

/-- Density at a produced tuple, minimal hypotheses (the argument of
Sub215 `density_of_produced215`, using only `hNbound`, halving,
`|X''.image f| = |X''|`, `Xp` nonempty, `1 ≤ kf`):
`(1/(17(Dd kf)^4))·N ≤ |X''.image f|`. -/
theorem density_min230 {kf N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hkf2 : 2 ≤ kf) (hXpne : Xp.Nonempty)
    (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) := by
  classical
  have hk1 : 1 ≤ kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hX''posR : (0 : ℝ) < (X''.card : ℝ) := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    linarith [hhalf, hXpposR]
  have hX''ge1 : (1 : ℝ) ≤ (X''.card : ℝ) := by
    have hpos : 0 < X''.card := by exact_mod_cast hX''posR
    exact_mod_cast hpos
  have hDd4ge1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := one_le_pow₀ hDd1
  have hprod_ge1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) :=
          mul_le_mul hDd4ge1 hX''ge1 (by norm_num) (by linarith [hDd4ge1])
  have hXp_le : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by linarith [hhalf]
  have hNle : (N : ℝ) ≤ 17 * (Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) := by
    have hstep : (8 : ℝ) * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1
        ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (2 * (X''.card : ℝ)) + 1 := by
      have hmul := mul_le_mul_of_nonneg_left hXp_le
        (show (0 : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 by positivity)
      linarith [hmul]
    refine le_trans hNbound (le_trans hstep ?_)
    nlinarith [hprod_ge1]
  have hpos : (0 : ℝ) < 17 * (Sub69MdblBound.Dd kf) ^ 4 :=
    mul_pos (by norm_num) (pow_pos (by linarith [hDd1]) 4)
  calc (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      = (N : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
        rw [one_div, inv_mul_eq_div]
    _ ≤ (X''.card : ℝ) := (div_le_iff₀ hpos).mpr (by
        rw [mul_comm]
        exact hNle)
    _ = ((X''.image f).card : ℝ) := by rw [hScard]

/-- Canonical weaker floor actually used for the log budget:
`α ≥ 1/(34·(Mdbl kf)^4)` at modulus `N` (i.e. `1/(544·(Dd kf)^4)`,
since `Mdbl = 2·Dd`), weakened from `density_min230`'s
`1/(17·(Dd kf)^4)`. This is the `hαfloor` shape of
Sub192/Sub209's prime lemma, here at the direct modulus `N`. -/
theorem density34_min230 {kf N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hkf2 : 2 ≤ kf) (hXpne : Xp.Nonempty)
    (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) :
    (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) := by
  classical
  have hdens := density_min230 hkf2 hXpne hhalf hf hNbound
  have hk1 : 1 ≤ kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
  have hle34 : (1 : ℝ) / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
    rw [hMdblEq]
    apply one_div_le_one_div_of_le
      (show (0 : ℝ) < 17 * (Sub69MdblBound.Dd kf) ^ 4 by positivity)
    have heq : (34 : ℝ) * (2 * Sub69MdblBound.Dd kf) ^ 4
        = 544 * (Sub69MdblBound.Dd kf) ^ 4 := by ring
    rw [heq]
    have hnn : (0 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := by positivity
    linarith [hnn]
  calc (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hle34 (Nat.cast_nonneg _)
    _ ≤ ((X''.image f).card : ℝ) := hdens

/-! ## §4. Log budget and eventual numeric bound -/

/-- `0 ≤ log(2N/|S|) ≤ 1000·log kf + 3000` from the canonical floor
`α ≥ 1/(34·(Mdbl kf)^4)`: `2N/|S| ≤ 68·(Mdbl kf)^4`, so the log is
`≤ log 68 + 4·log(Mdbl kf) ≤ 5 + 4·(250·log kf + 700)`
(`Sub166AssemblyScale.log_Mdbl_le_166`, i.e. Sub117
`log_Mdbl_le_sharp`; the factor 4 is the fourth power). -/
theorem log_two_mul_div_le230 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hkf2 : 2 ≤ kf)
    (hdensity : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ)) :
    0 ≤ Real.log (2 * (N : ℝ) / (S.card : ℝ))
      ∧ Real.log (2 * (N : ℝ) / (S.card : ℝ))
        ≤ 1000 * Real.log (kf : ℝ) + 3000 := by
  classical
  have hk1 : 1 ≤ kf := by omega
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf := by linarith [hMdbl1]
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4))) hNposR
    linarith [hpos, hdensity]
  have hScardleN : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have h34pos : (0 : ℝ) < 34 * (Sub69MdblBound.Mdbl kf) ^ 4 :=
    mul_pos (by norm_num) (pow_pos hMdpos 4)
  have hNle : (N : ℝ) ≤ 34 * (Sub69MdblBound.Mdbl kf) ^ 4 * (S.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdensity h34pos.le
    have heq : (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
        * ((1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)) = (N : ℝ) := by
      field_simp
    rwa [heq] at hmul
  have h2Nle : 2 * (N : ℝ) ≤ (68 * (Sub69MdblBound.Mdbl kf) ^ 4) * (S.card : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hNle (show (0 : ℝ) ≤ 2 by norm_num)
    have heq : (68 * (Sub69MdblBound.Mdbl kf) ^ 4) * (S.card : ℝ)
        = 2 * (34 * (Sub69MdblBound.Mdbl kf) ^ 4 * (S.card : ℝ)) := by ring
    rw [heq]
    exact h2
  have hup : 2 * (N : ℝ) / (S.card : ℝ) ≤ 68 * (Sub69MdblBound.Mdbl kf) ^ 4 :=
    (div_le_iff₀ hSposR).mpr h2Nle
  have hlow : (1 : ℝ) ≤ 2 * (N : ℝ) / (S.card : ℝ) := by
    rw [one_le_div hSposR]
    linarith [hScardleN, hNposR]
  have hlog68 : Real.log (68 : ℝ) ≤ 5 := by
    have h := Real.log_le_log (show (0 : ℝ) < 68 by norm_num)
      (show (68 : ℝ) ≤ (2 : ℝ) ^ 7 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    Sub166AssemblyScale.log_Mdbl_le_166 kf hkf2
  have hlog68M : Real.log (68 * (Sub69MdblBound.Mdbl kf) ^ 4)
      = Real.log 68 + 4 * Real.log (Sub69MdblBound.Mdbl kf) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hMdpos.ne'), Real.log_pow]
    push_cast
    ring
  have hlogle : Real.log (2 * (N : ℝ) / (S.card : ℝ))
      ≤ Real.log 68 + 4 * Real.log (Sub69MdblBound.Mdbl kf) :=
    le_trans (Real.log_le_log (div_pos (mul_pos (by norm_num) hNposR) hSposR) hup)
      (le_of_eq hlog68M)
  constructor
  · exact Real.log_nonneg hlow
  · linarith [hlogle, hlog68, hlogMdbl]

/-- **Eventual numeric bound.** For every `C230 > 0` there is `kf0`
such that for all `kf ≥ kf0`:
`C230·(1000·log kf + 3000)¹² + 3 ≤ 363·kf`.
Proof: `(log x)¹²/x → 0` (`Real.tendsto_pow_log_div_mul_add_atTop`);
for `log x ≥ 3`, `1000·log x + 3000 ≤ 2000·log x`. -/
theorem exists_kf0_km230 {C230 : ℝ} (hC : 0 < C230) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3 ≤ 363 * (kf : ℝ) := by
  classical
  set ε : ℝ := 180 / (C230 * (2000 : ℝ) ^ 12) with hεdef
  have hKpos : (0 : ℝ) < C230 * (2000 : ℝ) ^ 12 :=
    mul_pos hC (pow_pos (by norm_num) _)
  have hεpos : 0 < ε := div_pos (by norm_num) hKpos
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 12 one_ne_zero
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ 12 / x < ε ∧ 3 ≤ Real.log x ∧ (1 : ℝ) ≤ x := by
    have hratio : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 12 / x < ε := by
      have h := hlim.eventually (Iio_mem_nhds hεpos)
      refine h.mono (fun x hx => ?_)
      simpa using hx
    have hlog3 : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop 3
    have hx1 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x :=
      Filter.eventually_ge_atTop 1
    filter_upwards [hratio, hlog3, hx1] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨kf0, hkf0ge⟩ := exists_nat_ge X0
  refine ⟨kf0, fun kf hkfge => ?_⟩
  have hkfgeR : X0 ≤ (kf : ℝ) := by
    calc X0 ≤ (kf0 : ℝ) := hkf0ge
      _ ≤ (kf : ℝ) := by exact_mod_cast hkfge
  obtain ⟨hratio, hlog3, hkf1R⟩ := hX0 (kf : ℝ) hkfgeR
  have hkposR : (0 : ℝ) < (kf : ℝ) := by linarith [hkf1R]
  have hLnn : (0 : ℝ) ≤ Real.log (kf : ℝ) := by linarith [hlog3]
  have hBnn : (0 : ℝ) ≤ 1000 * Real.log (kf : ℝ) + 3000 := by linarith [hLnn]
  have hBle : 1000 * Real.log (kf : ℝ) + 3000 ≤ 2000 * Real.log (kf : ℝ) := by
    linarith [hlog3]
  have hpowB : (1000 * Real.log (kf : ℝ) + 3000) ^ 12
      ≤ (2000 : ℝ) ^ 12 * (Real.log (kf : ℝ)) ^ 12 := by
    have h := pow_le_pow_left₀ hBnn hBle 12
    rwa [mul_pow] at h
  have hLlt : (Real.log (kf : ℝ)) ^ 12 < ε * (kf : ℝ) :=
    (div_lt_iff₀ hkposR).mp hratio
  have hClt : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 < 180 * (kf : ℝ) := by
    have h1 : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12
        ≤ (C230 * (2000 : ℝ) ^ 12) * (Real.log (kf : ℝ)) ^ 12 := by
      calc C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12
          ≤ C230 * ((2000 : ℝ) ^ 12 * (Real.log (kf : ℝ)) ^ 12) :=
            mul_le_mul_of_nonneg_left hpowB hC.le
        _ = (C230 * (2000 : ℝ) ^ 12) * (Real.log (kf : ℝ)) ^ 12 := by ring
    have h2 : (C230 * (2000 : ℝ) ^ 12) * (Real.log (kf : ℝ)) ^ 12
        < (C230 * (2000 : ℝ) ^ 12) * (ε * (kf : ℝ)) :=
      mul_lt_mul_of_pos_left hLlt hKpos
    have h3 : (C230 * (2000 : ℝ) ^ 12) * (ε * (kf : ℝ)) = 180 * (kf : ℝ) := by
      rw [hεdef]
      field_simp
    linarith [h1, h2, h3.le]
  linarith [hClt, hkf1R]

/-! ## §5. Main conditional theorem -/

/-- **`hp1_prod209_km`** (minimal interface): hP1 at a produced tuple
via Kelley--Meka, replacing `InitFirstOrWeak196`.
Hypotheses actually used: `2 ≤ kf`, the numeric budget `hkfBig`
(supplied eventually by `exists_kf0_km230`), `Xp` nonempty, halving,
Freiman iso (cardinal only), and the real `N` bound `hNbound`
(density). `KMInput230 C230` remains a hypothesis (Sub229 fills
`C230`); this is **not** unconditional. Conclusion:
`|X''.image f|²/(8·exp(363·kf)) ≤ midRepSum44 (X''.image f)`. -/
theorem hp1_prod209_km {C230 : ℝ} (hC230 : 0 < C230) (hKM : KMInput230 C230)
    {kf N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hkf2 : 2 ≤ kf)
    (hkfBig : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hXpne : Xp.Nonempty)
    (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  classical
  set S : Finset (ZMod N) := X''.image f with hSdef
  have hdens34 := density34_min230 hkf2 hXpne hhalf hf hNbound
  obtain ⟨hℓnn, hℓle⟩ := log_two_mul_div_le230 hkf2 hdens34
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by
    have hk1 : 1 ≤ kf := by omega
    have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
      Sub69MdblBound.one_le_Mdbl hk1
    have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf := by linarith [hMdbl1]
    have hpos : (0 : ℝ)
        < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    rw [hSdef]
    exact lt_of_lt_of_le hpos hdens34
  -- KM at the representatives, `M = N`.
  set R : Finset ℤ := S.image (fun z => ((z.val : ℤ))) with hRdef
  have hRcard : R.card = S.card := card_reps230 S
  have hRpos : 0 < R.card := by
    rw [hRcard]
    exact_mod_cast hSposR
  have hKMapp := hKM N R (reps_subset_Icc230 S) hRpos
  rw [hRcard] at hKMapp
  have hKMle : (S.card : ℝ) ^ 2
        * Real.exp (-(C230
            * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12))
      ≤ Sub44Propagation.midRepSum44 S :=
    le_trans hKMapp (midRepInt_reps_le_midRepSum44 S)
  -- Budget: `C230·ℓ¹² + 3 ≤ 363·kf`.
  have hℓpow : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12
      ≤ (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
    pow_le_pow_left₀ hℓnn hℓle 12
  have hCℓ : C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12 + 3
      ≤ 363 * (kf : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hℓpow hC230.le
    linarith [hmul, hkfBig]
  have hexpC_le : Real.exp (C230
        * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)
      ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have h1 : Real.exp (C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)
        ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [hCℓ])
    have h2 : (0 : ℝ) < Real.exp (363 * (kf : ℝ)) := Real.exp_pos _
    linarith [h1, h2]
  have hdiv : (S.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ (S.card : ℝ) ^ 2
        * Real.exp (-(C230
            * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _) hexpC_le
  exact le_trans hdiv hKMle

/-- **`hp1_prod209_km_verbatim`**: `hp1_prod209`'s hypotheses verbatim
minus `InitFirstOrWeak196`, plus `KMInput230 C230` and the budget
`hkfBig`; unused hyps are passed through ignored (`2 ≤ kf` is
recovered from `ThresholdData` via Sub215 `hk88_of_threshold215`). -/
theorem hp1_prod209_km_verbatim {C230 : ℝ} (hC230 : 0 < C230)
    (hKM : KMInput230 C230)
    {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hkfBig : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d)
    (_hthrX : oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ))
    (_hY0Y : Y0 ⊆ Y) (_hY0diag : ∀ y ∈ Y0, y + y ∉ Y)
    (_hXpsub : Xp ⊆ Y0 ∩ X)
    (_hdouble : ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (_hXpdiag : ∀ a ∈ Xp, a + a ∉ Y) (hXpne : Xp.Nonempty)
    (_hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ))
    (_hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (_hNgt : 4 * (2 • Xp - 2 • Xp).card < N)
    (_hNle : N ≤ 8 * (2 • Xp - 2 • Xp).card + 1)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1)
    (_hNodd : Odd N) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  have hk2 : 2 ≤ kf := (Sub215FourierPair.hk88_of_threshold215 hdata).2
  exact hp1_prod209_km hC230 hKM hk2 hkfBig hXpne hhalf hf hNbound

/-- **`hP1prod209_km`**: `hp1_prod209_km` from the packaged
`ProducedTuple209` (Sub209), plus `KMInput230` and the budget. -/
theorem hP1prod209_km {C230 : ℝ} (hC230 : 0 < C230) (hKM : KMInput230 C230)
    {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hkfBig : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hk2 : 2 ≤ kf := (Sub215FourierPair.hk88_of_threshold215 hdata).2
  exact hp1_prod209_km hC230 hKM hk2 hkfBig hXpne hhalf hf hNbound

end Erdos787Analytic.Sub230KMHp1

#print axioms Erdos787Analytic.Sub230KMHp1.midRepInt_eq_sum230
#print axioms Erdos787Analytic.Sub230KMHp1.card_reps230
#print axioms Erdos787Analytic.Sub230KMHp1.midRepInt_reps_le_midRepSum44
#print axioms Erdos787Analytic.Sub230KMHp1.density_min230
#print axioms Erdos787Analytic.Sub230KMHp1.density34_min230
#print axioms Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230
#print axioms Erdos787Analytic.Sub230KMHp1.exists_kf0_km230
#print axioms Erdos787Analytic.Sub230KMHp1.hp1_prod209_km
#print axioms Erdos787Analytic.Sub230KMHp1.hp1_prod209_km_verbatim
#print axioms Erdos787Analytic.Sub230KMHp1.hP1prod209_km
