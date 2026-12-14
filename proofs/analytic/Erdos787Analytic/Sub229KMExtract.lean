import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.TuranConflict

/-!
# Sub229: Kelley–Meka Theorem 1.2 extraction skeleton

Scratch only: `C:\Temp\opencode\sub229_km.lean`
(+ report `sub229_kmextract.md`). No edits to `proofs/`, `verify_all.py`,
`README`. No `sorry`/`native_decide`. No `lake build` used to produce this file.

## Paper statement (Kelley–Meka, arXiv:2302.05537v6, Thm 1.2, §1; restated Thm 6.1, §6)

> Suppose $A\subseteq[N]=\{1,\dots,N\}$ has density at least $2^{-d}$. Then the
> number of triples $(x,y,z)\in A^3$ with $x+y=2z$ is at least
> $2^{-O(d^{12})}N^{2}$.

The $O(d^{12})$ constant is existential in the paper (no numeric value is
given anywhere). The exact supersaturation form needed downstream, and taken
here as the single named hypothesis `KMInput229 C` (with symbolic placeholder
constant `C`), is the formal consequence derived in the report §1:
for $S\subseteq[0,M)$ (reps; $[0,M)\leftrightarrow[1,M]$ by translation,
which preserves $x+y=2z$), $\alpha=|S|/M$,
$\#(a+b=2z\text{ in }S^3)\ge|S|^2\exp(-C(\ln(2/\alpha))^{12})$.
Exponent $12$ and the $\log$ are exact; base conversion $\log_2\to\ln$ and
$M^2=|S|^2/\alpha^2\ge|S|^2$ only enlarge $C$. This reparameterization
(paper form $\to$ `KMInput229`) is mathematically proved in the report but
**not formalized here** — `KMInput229` is hypothesized directly. Flagged (U1/U2).

## What is proved here

* `triplesNat_repsNat_le_P40`: transfer. For $T\subseteq\mathbb Z_N$,
  integer-rep triples in `repsNat T = T.image ZMod.val` inject into modular
  triples counted by `P40 T` (cast preserves $a+b=2z$; injective since reps
  are $<N$ and `ZMod.val` of a cast rep is itself).
* `budget229`: explicit threshold
  `kf0_229 C := ⌈((C*15805^12+3)/363)^13⌉₊ ⊔ 2`; for `kf ≥ kf0_229 C`,
  `C*(log(2/α))^12 + log 8 ≤ 363*kf`, given the tree log bound
  `log(2/α) ≤ 1000*log kf + 2805` (derived in `km_feeds_hp1_229` from
  `Sub166AssemblyScale.log_Mdbl_le_166`: `log (Mdbl kf) ≤ 250*log kf + 700`).
* `km_feeds_hp1_229`: `KMInput229 C` + produced density floor
  `1/(17*(Dd kf)^4) ≤ |T|/N` + `kf ≥ kf0_229 C` ⇒
  `|T|^2/(8*exp(363*kf)) ≤ ((P40 T : ℕ) : ℝ)`.
* `km_feeds_hp1_prod229`: same at `T = X''.image f` from
  `Sub209Hp1Prod.ProducedTuple209`, with the density floor *derived* from
  `Sub51EmbeddingPackage.embedding_package_of_Nle_real` (tree-proved).
  This replaces Sub209's `hp1_prod209` hypothesis `InitFirstOrWeak196`
  by `KMInput229 C` + `kf ≥ kf0_229 C`. (`P40` form = Sub209's
  `midRepSum44` form via `Sub152FinalAssembly.P40_cast_eq_midRepSum44_152`.)

Unproved inputs (verbatim): (U1) `KMInput229 C` for the paper's hidden
constant `C` (no numeric value exists in arXiv:2302.05537); (U2) the
reparameterization paper-Thm1.2 $\to$ `KMInput229` (proved on paper in the
report, not in Lean). Everything else below is proved or cites a proved
tree lemma by name.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub209Hp1Prod
open scoped Pointwise

namespace Erdos787Analytic.Sub229Km

/-- Integer-rep triple count (ℕ form of KM's count):
`∑ z ∈ S, #{(a,b) ∈ S × S : a + b = z + z}` (ordered pairs). -/
def triplesNat (S : Finset ℕ) : ℕ :=
  ∑ z ∈ S, ((S ×ˢ S).filter (fun p => p.1 + p.2 = z + z)).card

/-- Representatives in `[0, N)`: image of `ZMod.val`. -/
def repsNat {N : ℕ} (T : Finset (ZMod N)) : Finset ℕ :=
  T.image ZMod.val

/-- **Unproved input (U1): `KMInput229 C`** — the exact supersaturation
inequality needed downstream, in ℕ-rep form. `C` is a placeholder for the
constant hidden in Kelley–Meka Thm 1.2's $2^{-O(d^{12})}$ (paper gives no
numeric value; report §1 derives this form from the printed form, with
$C$ enlarged by base conversion $\log_2\to\ln$ and $M^2\ge|S|^2$). -/
def KMInput229 (C : ℝ) : Prop :=
  ∀ {M : ℕ} (S : Finset ℕ), 0 < M → (∀ a ∈ S, a < M) → S.Nonempty →
    ((S.card : ℝ) ^ 2) *
        Real.exp (-(C * (Real.log (2 / ((S.card : ℝ) / (M : ℝ)))) ^ 12))
      ≤ (triplesNat S : ℝ)

/-- Explicit sufficient $k_f$-threshold for the KM budget, in terms of the
placeholder constant `C` (crude; sharp crossover is $\approx e^{136+O(\log C)}$,
report §4). -/
noncomputable def kf0_229 (C : ℝ) : ℕ :=
  ⌈((C * (15805 : ℝ) ^ 12 + 3) / 363) ^ 13⌉₊ ⊔ 2

/-- `ZMod.val` is injective (via `ZMod.natCast_zmod_val`). -/
theorem val_injOn229 {N : ℕ} [NeZero N] (T : Finset (ZMod N)) :
    Set.InjOn ZMod.val (↑T : Set (ZMod N)) := by
  intro a _ha b _hb hab
  calc a = ((a.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val a).symm
    _ = ((b.val : ℕ) : ZMod N) := by rw [hab]
    _ = b := ZMod.natCast_zmod_val b

/-- Cardinal of the rep set equals cardinal of `T`. -/
theorem card_repsNat229 {N : ℕ} [NeZero N] (T : Finset (ZMod N)) :
    (repsNat T).card = T.card :=
  Finset.card_image_of_injOn (val_injOn229 T)

/-- Every rep is `< N`. -/
theorem lt_of_mem_repsNat229 {N : ℕ} [NeZero N] {T : Finset (ZMod N)}
    {a : ℕ} (ha : a ∈ repsNat T) : a < N := by
  obtain ⟨y, _hy, hyv⟩ := Finset.mem_image.mp ha
  rw [← hyv]
  exact ZMod.val_lt y

/-- **Transfer lemma (proved)**: integer-rep triples inject into modular
triples: `triplesNat (repsNat T) ≤ P40 T`. -/
theorem triplesNat_repsNat_le_P40 {N : ℕ} [NeZero N] (T : Finset (ZMod N)) :
    triplesNat (repsNat T) ≤ P40 T := by
  have hinj : ∀ x ∈ T, ∀ y ∈ T, ZMod.val x = ZMod.val y → x = y :=
    fun x hx y hy h => val_injOn229 T (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h
  have hsum : (∑ z ∈ repsNat T,
        (((repsNat T) ×ˢ (repsNat T)).filter (fun p => p.1 + p.2 = z + z)).card)
      = ∑ z ∈ T,
        (((repsNat T) ×ˢ (repsNat T)).filter (fun p => p.1 + p.2 = z.val + z.val)).card :=
    Finset.sum_image hinj
  unfold triplesNat P40 rep40
  rw [hsum]
  apply Finset.sum_le_sum
  intro z _hz
  apply Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ => (((p.1 : ℕ) : ZMod N), ((p.2 : ℕ) : ZMod N)))
  · intro p hp
    have hpF : p ∈ ((repsNat T) ×ˢ (repsNat T)).filter
        (fun p => p.1 + p.2 = z.val + z.val) := Finset.mem_coe.mp hp
    rw [Finset.mem_filter] at hpF
    obtain ⟨hpp, hpeq⟩ := hpF
    rw [Finset.mem_product] at hpp
    obtain ⟨h1, h2⟩ := hpp
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp h1
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h2
    have e1 : (((p.1 : ℕ)) : ZMod N) = y := by
      rw [← hyv]; exact ZMod.natCast_zmod_val y
    have e2 : (((p.2 : ℕ)) : ZMod N) = w := by
      rw [← hwv]; exact ZMod.natCast_zmod_val w
    have hc : (((p.1 : ℕ)) : ZMod N) + (((p.2 : ℕ)) : ZMod N) = z + z := by
      have h2 := congrArg (fun n : ℕ => ((n : ℕ) : ZMod N)) hpeq
      push_cast at h2
      rwa [ZMod.natCast_zmod_val z] at h2
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hc⟩
    · show (((p.1 : ℕ)) : ZMod N) ∈ T; rw [e1]; exact hy
    · show (((p.2 : ℕ)) : ZMod N) ∈ T; rw [e2]; exact hw
  · intro p hp q hq heq
    have hpF : p ∈ ((repsNat T) ×ˢ (repsNat T)).filter
        (fun p => p.1 + p.2 = z.val + z.val) := Finset.mem_coe.mp hp
    have hqF : q ∈ ((repsNat T) ×ˢ (repsNat T)).filter
        (fun p => p.1 + p.2 = z.val + z.val) := Finset.mem_coe.mp hq
    rw [Finset.mem_filter, Finset.mem_product] at hpF hqF
    obtain ⟨⟨hp1, hp2⟩, _⟩ := hpF
    obtain ⟨⟨hq1, hq2⟩, _⟩ := hqF
    have c1 : (((p.1 : ℕ)) : ZMod N) = (((q.1 : ℕ)) : ZMod N) :=
      congrArg Prod.fst heq
    have c2 : (((p.2 : ℕ)) : ZMod N) = (((q.2 : ℕ)) : ZMod N) :=
      congrArg Prod.snd heq
    have v1 : p.1 = q.1 := by
      have hv := congrArg ZMod.val c1
      rwa [ZMod.val_natCast_of_lt (lt_of_mem_repsNat229 hp1),
        ZMod.val_natCast_of_lt (lt_of_mem_repsNat229 hq1)] at hv
    have v2 : p.2 = q.2 := by
      have hv := congrArg ZMod.val c2
      rwa [ZMod.val_natCast_of_lt (lt_of_mem_repsNat229 hp2),
        ZMod.val_natCast_of_lt (lt_of_mem_repsNat229 hq2)] at hv
    exact Prod.ext v1 v2

set_option maxHeartbeats 1600000 in
/-- **Budget (proved)**: at `kf ≥ kf0_229 C`, the KM loss fits the hp1 budget:
`C * (log(2/α))^12 + log 8 ≤ 363 * kf`, given
`log(2/α) ≤ 1000 * log kf + 2805` (from `log_Mdbl_le_sharp` at produced
parameters; derived in `km_feeds_hp1_229`). -/
theorem budget229 {C α : ℝ} {kf : ℕ} (hC0 : 0 ≤ C)
    (hkf : kf0_229 C ≤ kf)
    (hLnn : (0 : ℝ) ≤ Real.log (2 / α))
    (hL : Real.log (2 / α) ≤ 1000 * Real.log (kf : ℝ) + 2805) :
    C * (Real.log (2 / α)) ^ 12 + Real.log 8 ≤ 363 * (kf : ℝ) := by
  set M : ℝ := (C * (15805 : ℝ) ^ 12 + 3) / 363 with hMdef
  have hkfceil : ⌈M ^ 13⌉₊ ≤ kf := le_trans (le_max_left _ _) hkf
  have hk2 : 2 ≤ kf := le_trans (le_max_right _ _) hkf
  have hkpos : (0 : ℝ) < (kf : ℝ) := by
    have h2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    linarith
  have hM13le : M ^ 13 ≤ (kf : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hkfceil)
  have hMnn : (0 : ℝ) ≤ M := by
    have h1 : (0 : ℝ) ≤ C * (15805 : ℝ) ^ 12 :=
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
  have hlogu : Real.log u = (1 / 13) * Real.log (kf : ℝ) := by
    rw [hudef, Real.log_rpow hkpos]
  have hlogkf_le : Real.log (kf : ℝ) ≤ 13 * u := by
    have h1 := Real.log_le_sub_one_of_pos hupos
    linarith [h1, hupos.le]
  have hMle_u : M ≤ u := by
    by_contra hlt
    have hlt : u < M := lt_of_not_ge hlt
    have h1 : u ^ 13 < M ^ 13 := pow_lt_pow_left₀ hlt hupos.le (by norm_num)
    rw [hu13] at h1
    linarith [h1, hM13le]
  have hLle : Real.log (2 / α) ≤ 15805 * u := by
    have h2805 : (2805 : ℝ) ≤ 2805 * u := by
      have h := mul_le_mul_of_nonneg_left hu_ge1 (show (0 : ℝ) ≤ 2805 by norm_num)
      linarith [h]
    linarith [hL, hlogkf_le, h2805]
  have hpowL : (Real.log (2 / α)) ^ 12 ≤ (15805 : ℝ) ^ 12 * u ^ 12 := by
    calc (Real.log (2 / α)) ^ 12 ≤ (15805 * u) ^ 12 :=
          pow_le_pow_left₀ hLnn hLle 12
      _ = (15805 : ℝ) ^ 12 * u ^ 12 := mul_pow _ _ _
  have hlog8le : Real.log (8 : ℝ) ≤ 3 := by
    have e : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have h := Real.log_two_lt_d9
    linarith [e.le, h]
  have hu12nn : (0 : ℝ) ≤ u ^ 12 := pow_nonneg hupos.le 12
  have hu12ge1 : (1 : ℝ) ≤ u ^ 12 := one_le_pow₀ hu_ge1
  have h363M : (363 : ℝ) * M = C * (15805 : ℝ) ^ 12 + 3 := by
    rw [hMdef]; field_simp
  have hkey : C * ((15805 : ℝ) ^ 12 * u ^ 12) + 3 * u ^ 12 ≤ 363 * (kf : ℝ) := by
    have heq : (C * (15805 : ℝ) ^ 12 + 3) * u ^ 12
        = C * ((15805 : ℝ) ^ 12 * u ^ 12) + 3 * u ^ 12 := by ring
    have hstep : (C * (15805 : ℝ) ^ 12 + 3) * u ^ 12 ≤ 363 * (kf : ℝ) := by
      have h1 : (363 * M) * u ^ 12 ≤ (363 * u) * u ^ 12 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMle_u (by norm_num)) hu12nn
      rw [h363M] at h1
      have h2 : (363 * u) * u ^ 12 = 363 * (kf : ℝ) := by
        rw [← hu13]; ring
      linarith [h1, h2.le]
    rwa [heq] at hstep
  have hCmul : C * (Real.log (2 / α)) ^ 12 ≤ C * ((15805 : ℝ) ^ 12 * u ^ 12) :=
    mul_le_mul_of_nonneg_left hpowL hC0
  have h3le : (3 : ℝ) ≤ 3 * u ^ 12 := by
    have h := mul_le_mul_of_nonneg_left hu12ge1 (show (0 : ℝ) ≤ 3 by norm_num)
    linarith [h]
  linarith [hCmul, hlog8le, hkey, h3le]

/-- **`km_feeds_hp1_229`**: `KMInput229 C` (the single unproved input, U1)
+ produced density floor `1/(17*(Dd kf)^4) ≤ |T|/N`
+ `kf ≥ kf0_229 C` (explicit, in terms of `C`) ⇒ hp1 conclusion
`|T|^2 / (8 * exp (363 * kf)) ≤ P40 T` for `T ⊆ ZMod N`. -/
theorem km_feeds_hp1_229 {C : ℝ} (hC0 : 0 ≤ C) (hKM : KMInput229 C)
    {kf N : ℕ} [NeZero N] {T : Finset (ZMod N)} (hTne : T.Nonempty)
    (hdensity : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (T.card : ℝ) / (N : ℝ))
    (hkf : kf0_229 C ≤ kf) :
    (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hNpos : 0 < N := NeZero.pos N
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hk2 : 2 ≤ kf := le_trans (le_max_right _ _) hkf
  have hk1 : 1 ≤ kf := by omega
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (N : ℝ) := div_pos hTposR hNposR
  have hαle1 : ((T.card : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNposR]
    have h := Finset.card_le_univ T
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  -- log(2/α) bounds
  have h2αle : (2 : ℝ) / ((T.card : ℝ) / (N : ℝ)) ≤ 34 * (Sub69MdblBound.Dd kf) ^ 4 := by
    have hdenpos : (0 : ℝ) < 34 * (Sub69MdblBound.Dd kf) ^ 4 := by positivity
    have hmult : (34 * (Sub69MdblBound.Dd kf) ^ 4)
        * (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4))
        ≤ (34 * (Sub69MdblBound.Dd kf) ^ 4) * ((T.card : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hdensity (by positivity)
    have heq : (34 * (Sub69MdblBound.Dd kf) ^ 4)
        * (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) = 2 := by
      field_simp
      ring
    rw [div_le_iff₀ hαpos]
    linarith [hmult, heq.le]
  have hlog34 : Real.log (34 : ℝ) ≤ 5 := by
    have h := Real.log_le_log (show (0 : ℝ) < 34 by norm_num)
      (show (34 : ℝ) ≤ (2 : ℝ) ^ 6 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hlogDd_le : Real.log (Sub69MdblBound.Dd kf) ≤ 250 * Real.log (kf : ℝ) + 700 := by
    have hle : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
      have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
      rw [heq]; linarith [hDdpos.le]
    exact le_trans (Real.log_le_log hDdpos hle)
      (Sub166AssemblyScale.log_Mdbl_le_166 kf hk2)
  have hLle : Real.log (2 / ((T.card : ℝ) / (N : ℝ)))
      ≤ 1000 * Real.log (kf : ℝ) + 2805 := by
    have hstep : Real.log (2 / ((T.card : ℝ) / (N : ℝ)))
        ≤ Real.log 34 + 4 * Real.log (Sub69MdblBound.Dd kf) := by
      have h1 := Real.log_le_log (div_pos (by norm_num) hαpos) h2αle
      have h2 : Real.log (34 * (Sub69MdblBound.Dd kf) ^ 4)
          = Real.log 34 + 4 * Real.log (Sub69MdblBound.Dd kf) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'), Real.log_pow]
        push_cast; ring
      linarith [h1, h2.le]
    linarith [hstep, hlog34, hlogDd_le]
  have hLnn : (0 : ℝ) ≤ Real.log (2 / ((T.card : ℝ) / (N : ℝ))) := by
    apply Real.log_nonneg
    rw [one_le_div hαpos]; linarith [hαle1]
  have hbudget := budget229 hC0 hkf hLnn hLle
  -- KM at the rep set
  have hreps_card : (repsNat T).card = T.card := card_repsNat229 T
  have hreps_ne : (repsNat T).Nonempty :=
    Finset.card_pos.mp (by rw [hreps_card]; exact Finset.card_pos.mpr hTne)
  have hKMapp := hKM (repsNat T) hNpos (fun a ha => lt_of_mem_repsNat229 ha) hreps_ne
  rw [hreps_card] at hKMapp
  have htrip : (((triplesNat (repsNat T)) : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) := by
    exact_mod_cast triplesNat_repsNat_le_P40 T
  -- exponential comparison from the budget
  set L : ℝ := Real.log (2 / ((T.card : ℝ) / (N : ℝ))) with hLdef
  have hexpge : (8 : ℝ) ≤ Real.exp (-(C * L ^ 12)) * Real.exp (363 * (kf : ℝ)) := by
    have h1 : Real.log (8 : ℝ) ≤ 363 * (kf : ℝ) - C * L ^ 12 := by
      linarith [hbudget]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 8)] at h2
    have e : Real.exp (363 * (kf : ℝ) - C * L ^ 12)
        = Real.exp (-(C * L ^ 12)) * Real.exp (363 * (kf : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rwa [e] at h2
  have h64 : (64 : ℝ) * (T.card : ℝ) ^ 2
      ≤ ((T.card : ℝ) ^ 2 * Real.exp (-(C * L ^ 12)))
        * (8 * Real.exp (363 * (kf : ℝ))) := by
    calc (64 : ℝ) * (T.card : ℝ) ^ 2 = (8 * (T.card : ℝ) ^ 2) * 8 := by ring
      _ ≤ (8 * (T.card : ℝ) ^ 2)
            * (Real.exp (-(C * L ^ 12)) * Real.exp (363 * (kf : ℝ))) :=
          mul_le_mul_of_nonneg_left hexpge (by positivity)
      _ = ((T.card : ℝ) ^ 2 * Real.exp (-(C * L ^ 12)))
            * (8 * Real.exp (363 * (kf : ℝ))) := by ring
  have htarget : (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ (T.card : ℝ) ^ 2 * Real.exp (-(C * L ^ 12)) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)))]
    have hnn : (0 : ℝ) ≤ (T.card : ℝ) ^ 2 := sq_nonneg _
    linarith [h64, hnn]
  exact le_trans htarget (le_trans hKMapp htrip)

/-- **`km_feeds_hp1_prod229`**: `km_feeds_hp1_229` at a produced tuple
(`T = X''.image f`), replacing `InitFirstOrWeak196` in Sub209's
`hp1_prod209` by `KMInput229 C` + `kf ≥ kf0_229 C`. The density floor is
derived here from the produced-tuple components via the tree-proved
`Sub51EmbeddingPackage.embedding_package_of_Nle_real`. -/
theorem km_feeds_hp1_prod229 {C : ℝ} (hC0 : 0 ≤ C) (hKM : KMInput229 C)
    {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N] {f : ℤ → ZMod N}
    (hkf : kf0_229 C ≤ kf)
    (hprod : ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((P40 (X''.image f) : ℕ) : ℝ) := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, hdouble, _hXpdiag, hXpne,
    _hthrXp, hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  obtain ⟨hkpos, -, -, -, -, -, -, -, -, -, -⟩ := hdata
  have hk1 : 1 ≤ kf := hkpos
  obtain ⟨_hodd, _hcardpos, hTne, _hcardeq, _hxpos, _hdbl, hdensityDd, _hrest⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real hXpne
      (Sub69MdblBound.one_le_Dd hk1) hdouble hNodd hNbound hXsub hhalf hf
  have hNpos : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd; omega
  have hdensity : 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ((X''.image f).card : ℝ) / (N : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hNpos)).mpr hdensityDd
  exact km_feeds_hp1_229 hC0 hKM hTne hdensity hkf

end Erdos787Analytic.Sub229Km

#print axioms Erdos787Analytic.Sub229Km.triplesNat_repsNat_le_P40
#print axioms Erdos787Analytic.Sub229Km.budget229
#print axioms Erdos787Analytic.Sub229Km.km_feeds_hp1_229
#print axioms Erdos787Analytic.Sub229Km.km_feeds_hp1_prod229
